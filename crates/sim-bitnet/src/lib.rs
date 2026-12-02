//! Ternary 1.58-bit (`w in {-1, 0, +1}`) Neural Proposal Policy & Compressibility Critic (`sim-bitnet`).
//!
//! Implements the BitNet b1.58 architecture (Ma et al., 2024):
//! - **Packed 2-bit Ternary Weights** (4 weights per byte, ~16x smaller than FP32, fits in CPU L1 cache!)
//! - **8-bit AbsMax Activation Quantization + RMSNorm**
//! - **100% Multiplication-Free Ternary MatVec** (`i32` integer additions & subtractions only!)
//! - **Quantization-Aware Self-Play Training via Straight-Through Estimator (STE)**:
//!   maintains latent FP32 master weights during training, quantizes forward passes via
//!   AbsMean ternary projection `RoundClip(W / mean(|W|), -1, +1)`, and freezes into pure
//!   packed 2-bit ternary layers for microsecond inference inside `SimEngine`!

use sim_core::{Arena, Node, NodeId, OpKind, ProposalGuide, Rng, RuleSet};

pub const FEAT_DIM: usize = 40;

/// Extract a fast, allocation-light 40-dimensional structural feature vector
/// describing `(root, locus, temp)` for `BitNetGuide`.
pub fn extract_state_features(arena: &Arena, root: NodeId, locus: NodeId, temp: f64) -> [f32; FEAT_DIM] {
    let mut f = [0.0_f32; FEAT_DIM];

    // Traverse `locus` (bounded to 128 nodes for constant microsecond latency)
    let mut stack = vec![(locus, 0usize)];
    let mut visited = 0usize;
    let mut max_depth = 0usize;
    let mut rat_cnt = 0usize;
    let mut sym_cnt = 0usize;
    let mut add_cnt = 0usize;
    let mut mul_cnt = 0usize;
    let mut pow_cnt = 0usize;
    let mut trig_cnt = 0usize;
    let mut custom_buckets = [0usize; 16];

    while let Some((nid, d)) = stack.pop() {
        visited += 1;
        if d > max_depth {
            max_depth = d;
        }
        if visited > 128 {
            break;
        }
        match arena.get(nid) {
            Node::Rat(_) => rat_cnt += 1,
            Node::Sym(_) => sym_cnt += 1,
            Node::Add(xs) => {
                add_cnt += 1;
                if d < 10 {
                    for &c in xs.iter() {
                        stack.push((c, d + 1));
                    }
                }
            }
            Node::Mul(xs) => {
                mul_cnt += 1;
                if d < 10 {
                    for &c in xs.iter() {
                        stack.push((c, d + 1));
                    }
                }
            }
            Node::Op { op, args } => {
                match *op {
                    OpKind::Pow => pow_cnt += 1,
                    OpKind::Sin | OpKind::Cos | OpKind::Tan | OpKind::Arcsin | OpKind::Arccos | OpKind::Arctan => {
                        trig_cnt += 1
                    }
                    OpKind::Custom(idx) => {
                        custom_buckets[(idx as usize) % 16] += 1;
                    }
                    _ => {}
                }
                if d < 10 {
                    for &c in args.iter() {
                        stack.push((c, d + 1));
                    }
                }
            }
        }
    }

    let inv_v = 1.0 / (visited.max(1) as f32);
    f[0] = (visited as f32).ln_1p() * 0.25;
    f[1] = (max_depth as f32) * 0.1;
    f[2] = if locus == root { 1.0 } else { 0.0 };
    f[3] = (temp as f32).ln_1p() * 0.3;
    f[4] = (rat_cnt as f32) * inv_v;
    f[5] = (sym_cnt as f32) * inv_v;
    f[6] = (add_cnt as f32) * inv_v;
    f[7] = (mul_cnt as f32) * inv_v;
    f[8] = (pow_cnt as f32) * inv_v;
    f[9] = (trig_cnt as f32) * inv_v;

    // Immediate root-of-locus tag one-hot (12 slots, zero collisions across LeanOps!) + child head tags
    match arena.get(locus) {
        Node::Add(_) => f[10] = 1.0,
        Node::Mul(_) => f[11] = 1.0,
        Node::Op { op: OpKind::Pow, .. } => f[12] = 1.0,
        Node::Op { op: OpKind::Custom(idx), args } => {
            f[13 + ((*idx as usize) % 12)] = 1.0;
            if let Some(&c0) = args.first() {
                if let Node::Op { op: OpKind::Custom(c0_idx), .. } = arena.get(c0) {
                    f[25 + ((*c0_idx as usize) % 6)] = 1.0;
                }
            }
            if let Some(&c1) = args.get(1) {
                if let Node::Op { op: OpKind::Custom(c1_idx), .. } = arena.get(c1) {
                    f[31 + ((*c1_idx as usize) % 5)] = 0.8;
                }
                if args.len() >= 2 && args[0] == args[1] {
                    f[36] = 1.0;
                }
                if args.len() >= 3 && args[1] == args[2] {
                    f[37] = 1.0;
                }
            }
        }
        _ => {}
    }

    f[38] = (custom_buckets[3] as f32) * inv_v;
    f[39] = (custom_buckets[6] as f32) * inv_v;

    f
}

/// Packed 2-bit Ternary Linear Layer (`w in {-1, 0, +1}`).
/// Encoding per 2-bit slot: `0b00 => 0`, `0b01 => +1`, `0b10 => -1`.
#[derive(Clone, Debug)]
pub struct PackedBitLinear {
    pub in_dim: usize,
    pub out_dim: usize,
    /// `out_dim * ((in_dim + 3) / 4)` bytes!
    pub packed_weights: Vec<u8>,
    /// Per-layer AbsMean weight scale `\beta_W`.
    pub weight_scale: f32,
}

impl PackedBitLinear {
    pub fn from_float_weights(in_dim: usize, out_dim: usize, w: &[f32]) -> Self {
        assert_eq!(w.len(), out_dim * in_dim);
        let mean_abs = w.iter().map(|x| x.abs()).sum::<f32>() / (w.len().max(1) as f32);
        let scale = mean_abs.max(1e-5);
        let row_bytes = (in_dim + 3) / 4;
        let mut packed = vec![0u8; out_dim * row_bytes];

        for o in 0..out_dim {
            for i in 0..in_dim {
                let q = (w[o * in_dim + i] / scale).round().clamp(-1.0, 1.0) as i8;
                let code: u8 = match q {
                    1 => 0b01,
                    -1 => 0b10,
                    _ => 0b00,
                };
                let byte_idx = o * row_bytes + (i >> 2);
                let shift = (i & 3) * 2;
                packed[byte_idx] |= code << shift;
            }
        }

        Self {
            in_dim,
            out_dim,
            packed_weights: packed,
            weight_scale: scale,
        }
    }

    /// Memory size in bytes of the packed ternary matrix.
    pub fn packed_bytes(&self) -> usize {
        self.packed_weights.len()
    }

    /// Sparsity fraction (`w == 0`) of the ternary weights.
    pub fn zero_sparsity(&self) -> f64 {
        let row_bytes = (self.in_dim + 3) / 4;
        let mut zeros = 0usize;
        for o in 0..self.out_dim {
            for i in 0..self.in_dim {
                let b = self.packed_weights[o * row_bytes + (i >> 2)];
                let code = (b >> ((i & 3) * 2)) & 0b11;
                if code == 0 {
                    zeros += 1;
                }
            }
        }
        (zeros as f64) / ((self.in_dim * self.out_dim).max(1) as f64)
    }

    /// Pure BitNet b1.58 Forward Pass:
    /// 1. RMSNorm + 8-bit AbsMax quantization of input `x -> x_q in [-127, 127]`
    /// 2. Multiplication-free integer `i32` addition/subtraction across ternary weights `{-1, 0, +1}`!
    pub fn forward(&self, x: &[f32], out: &mut [f32]) {
        debug_assert_eq!(x.len(), self.in_dim);
        debug_assert_eq!(out.len(), self.out_dim);

        // Step 1: RMSNorm + AbsMax `int8` quantization
        let mean_sq = x.iter().map(|v| v * v).sum::<f32>() / (self.in_dim.max(1) as f32);
        let inv_rms = 1.0 / (mean_sq + 1e-6).sqrt();
        let mut max_abs = 1e-6_f32;
        let mut x_norm = [0.0_f32; 128]; // stack buffer up to dim 128
        for i in 0..self.in_dim {
            let xn = x[i] * inv_rms;
            x_norm[i] = xn;
            if xn.abs() > max_abs {
                max_abs = xn.abs();
            }
        }
        let gamma = 127.0 / max_abs;
        let mut x_q = [0i8; 128];
        for i in 0..self.in_dim {
            x_q[i] = (x_norm[i] * gamma).round().clamp(-127.0, 127.0) as i8;
        }

        // Step 2: 100% Multiplication-Free Ternary Accumulate (`i32` add/sub only!)
        let row_bytes = (self.in_dim + 3) / 4;
        let dequant = self.weight_scale / gamma;

        for o in 0..self.out_dim {
            let mut acc: i32 = 0;
            let row = &self.packed_weights[o * row_bytes..(o + 1) * row_bytes];
            let mut i = 0usize;
            for &byte in row {
                // Unroll 4 ternary weights packed in `byte`
                let c0 = byte & 0b11;
                if c0 == 0b01 {
                    acc += x_q[i] as i32;
                } else if c0 == 0b10 {
                    acc -= x_q[i] as i32;
                }
                if i + 1 < self.in_dim {
                    let c1 = (byte >> 2) & 0b11;
                    if c1 == 0b01 {
                        acc += x_q[i + 1] as i32;
                    } else if c1 == 0b10 {
                        acc -= x_q[i + 1] as i32;
                    }
                }
                if i + 2 < self.in_dim {
                    let c2 = (byte >> 4) & 0b11;
                    if c2 == 0b01 {
                        acc += x_q[i + 2] as i32;
                    } else if c2 == 0b10 {
                        acc -= x_q[i + 2] as i32;
                    }
                }
                if i + 3 < self.in_dim {
                    let c3 = (byte >> 6) & 0b11;
                    if c3 == 0b01 {
                        acc += x_q[i + 3] as i32;
                    } else if c3 == 0b10 {
                        acc -= x_q[i + 3] as i32;
                    }
                }
                i += 4;
            }
            out[o] = (acc as f32) * dequant;
        }
    }
}

/// Complete Ternary BitNet b1.58 Policy + Value Network (`FEAT_DIM -> H -> H -> (num_rules + 1)`).
#[derive(Clone, Debug)]
pub struct BitNetModel {
    pub hidden_dim: usize,
    pub num_rules: usize,
    pub l1: PackedBitLinear,
    pub l2: PackedBitLinear,
    pub head: PackedBitLinear,
    pub head_bias: Vec<f32>,
}

impl BitNetModel {
    /// Forward pass returning `(rule_logits, predicted_compressibility_value >= 0)`.
    pub fn evaluate(&self, feats: &[f32; FEAT_DIM]) -> (Vec<f32>, f32) {
        let h = self.hidden_dim;
        let mut h1 = vec![0.0_f32; h];
        let mut h2 = vec![0.0_f32; h];
        let mut out = vec![0.0_f32; self.num_rules + 1];

        self.l1.forward(feats, &mut h1);
        for v in &mut h1 {
            *v = v.max(0.0); // ReLU
        }
        self.l2.forward(&h1, &mut h2);
        for (i, v) in h2.iter_mut().enumerate() {
            *v = (*v + h1[i]).max(0.0); // Residual + ReLU
        }
        self.head.forward(&h2, &mut out);
        for (o, &b) in out.iter_mut().zip(self.head_bias.iter()) {
            *o += b;
        }

        let value = out[self.num_rules].max(0.0);
        out.truncate(self.num_rules);
        (out, value)
    }

    pub fn total_packed_bytes(&self) -> usize {
        self.l1.packed_bytes() + self.l2.packed_bytes() + self.head.packed_bytes()
    }

    pub fn total_parameters(&self) -> usize {
        self.l1.in_dim * self.l1.out_dim
            + self.l2.in_dim * self.l2.out_dim
            + self.head.in_dim * self.head.out_dim
            + self.head_bias.len()
    }

    pub fn avg_zero_sparsity(&self) -> f64 {
        (self.l1.zero_sparsity() + self.l2.zero_sparsity() + self.head.zero_sparsity()) / 3.0
    }

    /// Serialize compact `.bitnet` binary file.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut buf = Vec::new();
        buf.extend_from_slice(b"BNET158\0");
        buf.extend_from_slice(&(self.hidden_dim as u32).to_le_bytes());
        buf.extend_from_slice(&(self.num_rules as u32).to_le_bytes());
        for layer in [&self.l1, &self.l2, &self.head] {
            buf.extend_from_slice(&layer.weight_scale.to_le_bytes());
            buf.extend_from_slice(&(layer.packed_weights.len() as u32).to_le_bytes());
            buf.extend_from_slice(&layer.packed_weights);
        }
        for &b in &self.head_bias {
            buf.extend_from_slice(&b.to_le_bytes());
        }
        buf
    }
}

/// Self-Play Compression Trajectory sample `(features, winning_rule_idx, remaining_mdl_drop)`.
#[derive(Clone, Debug)]
pub struct TrainingSample {
    pub features: [f32; FEAT_DIM],
    pub target_rule: usize,
    pub mdl_drop: f32,
}

/// Quantization-Aware Trainer using Straight-Through Estimator (STE) on Ternary Weights!
pub struct BitNetTrainer {
    pub hidden_dim: usize,
    pub num_rules: usize,
    w1: Vec<f32>,
    w2: Vec<f32>,
    w3: Vec<f32>,
    b3: Vec<f32>,
}

impl BitNetTrainer {
    pub fn new(hidden_dim: usize, num_rules: usize, seed: u64) -> Self {
        assert!(hidden_dim <= 128, "hidden_dim <= 128 for stack int8 fast path");
        let mut rng = Rng::from_seed(seed);
        let init_mat = |rows: usize, cols: usize, rng: &mut Rng| -> Vec<f32> {
            let std = (2.0 / ((rows + cols) as f64)).sqrt() as f32;
            (0..rows * cols)
                .map(|_| ((rng.next_f64() * 2.0 - 1.0) as f32) * std * 1.5)
                .collect()
        };
        let out_dim = num_rules + 1;
        Self {
            hidden_dim,
            num_rules,
            w1: init_mat(hidden_dim, FEAT_DIM, &mut rng),
            w2: init_mat(hidden_dim, hidden_dim, &mut rng),
            w3: init_mat(out_dim, hidden_dim, &mut rng),
            b3: vec![0.0; out_dim],
        }
    }

    /// Run Quantization-Aware STE SGD/Momentum epochs over `samples` and return the frozen 2-bit `BitNetModel`!
    /// Returns `(frozen_model, initial_loss, final_loss)`.
    pub fn train(&mut self, samples: &[TrainingSample], epochs: usize, lr: f32) -> (BitNetModel, f32, f32) {
        if samples.is_empty() {
            return (self.freeze(), 0.0, 0.0);
        }
        let h = self.hidden_dim;
        let out_dim = self.num_rules + 1;
        let mut init_loss = 0.0_f32;
        let mut final_loss = 0.0_f32;

        // Quantize helper `w_q = scale * round_clip(w / scale, -1, 1)` for STE forward pass
        let ste_quant = |w: &[f32]| -> Vec<f32> {
            let mean_abs = (w.iter().map(|v| v.abs()).sum::<f32>() / (w.len() as f32)).max(1e-5);
            w.iter()
                .map(|&v| (v / mean_abs).round().clamp(-1.0, 1.0) * mean_abs)
                .collect()
        };

        for ep in 0..epochs {
            let cur_lr = lr * (1.0 - 0.65 * (ep as f32) / (epochs.max(1) as f32));
            let mut epoch_loss = 0.0_f32;

            for s in samples {
                let qw1 = ste_quant(&self.w1);
                let qw2 = ste_quant(&self.w2);
                let qw3 = ste_quant(&self.w3);

                // Forward pass using quantized ternary weights
                let norm_vec = |x: &[f32]| -> (Vec<f32>, f32) {
                    let ms = x.iter().map(|v| v * v).sum::<f32>() / (x.len() as f32);
                    let inv = 1.0 / (ms + 1e-6).sqrt();
                    (x.iter().map(|v| v * inv).collect(), inv)
                };

                let (x0_n, _) = norm_vec(&s.features);
                let mut z1 = vec![0.0_f32; h];
                for o in 0..h {
                    let mut acc = 0.0;
                    for i in 0..FEAT_DIM {
                        acc += qw1[o * FEAT_DIM + i] * x0_n[i];
                    }
                    z1[o] = acc;
                }
                let h1: Vec<f32> = z1.iter().map(|&v| v.max(0.0)).collect();

                let (h1_n, inv_r1) = norm_vec(&h1);
                let mut z2 = vec![0.0_f32; h];
                for o in 0..h {
                    let mut acc = 0.0;
                    for i in 0..h {
                        acc += qw2[o * h + i] * h1_n[i];
                    }
                    z2[o] = acc + h1[o];
                }
                let h2: Vec<f32> = z2.iter().map(|&v| v.max(0.0)).collect();

                let (h2_n, inv_r2) = norm_vec(&h2);
                let mut out = vec![0.0_f32; out_dim];
                for o in 0..out_dim {
                    let mut acc = self.b3[o];
                    for i in 0..h {
                        acc += qw3[o * h + i] * h2_n[i];
                    }
                    out[o] = acc;
                }

                // Cross-entropy policy loss on `out[0..num_rules]` + Huber/MSE value loss on `out[num_rules]`
                let logits = &out[..self.num_rules];
                let max_l = logits.iter().copied().fold(f32::NEG_INFINITY, f32::max);
                let exps: Vec<f32> = logits.iter().map(|&l| (l - max_l).exp()).collect();
                let sum_exp: f32 = exps.iter().sum::<f32>().max(1e-8);
                let probs: Vec<f32> = exps.iter().map(|&e| e / sum_exp).collect();

                let ce_loss = -(probs[s.target_rule].max(1e-8)).ln();
                let pred_val = out[self.num_rules].max(0.0);
                let target_val = (s.mdl_drop.max(0.0)).ln_1p();
                let diff_v = pred_val - target_val;
                let val_loss = 0.5 * diff_v * diff_v;
                epoch_loss += ce_loss + 0.25 * val_loss;

                // Backward pass via Straight-Through Estimator (`dL/dW = dL/dW_ternary`)
                let mut d_out = vec![0.0_f32; out_dim];
                for r in 0..self.num_rules {
                    d_out[r] = probs[r] - if r == s.target_rule { 1.0 } else { 0.0 };
                }
                d_out[self.num_rules] = if out[self.num_rules] > 0.0 {
                    0.25 * diff_v
                } else {
                    -0.05 * target_val
                };

                let mut dh2 = vec![0.0_f32; h];
                for o in 0..out_dim {
                    let go = d_out[o];
                    self.b3[o] -= cur_lr * go;
                    for i in 0..h {
                        dh2[i] += qw3[o * h + i] * go * inv_r2;
                        self.w3[o * h + i] = (self.w3[o * h + i] - cur_lr * go * h2_n[i]).clamp(-2.5, 2.5);
                    }
                }

                let mut dz2 = vec![0.0_f32; h];
                for i in 0..h {
                    if z2[i] > 0.0 {
                        dz2[i] = dh2[i];
                    }
                }

                let mut dh1 = dz2.clone(); // residual branch
                for o in 0..h {
                    let go = dz2[o];
                    if go == 0.0 {
                        continue;
                    }
                    for i in 0..h {
                        dh1[i] += qw2[o * h + i] * go * inv_r1;
                        self.w2[o * h + i] = (self.w2[o * h + i] - cur_lr * go * h1_n[i]).clamp(-2.5, 2.5);
                    }
                }

                for o in 0..h {
                    if z1[o] <= 0.0 {
                        continue;
                    }
                    let go = dh1[o];
                    for i in 0..FEAT_DIM {
                        self.w1[o * FEAT_DIM + i] =
                            (self.w1[o * FEAT_DIM + i] - cur_lr * go * x0_n[i]).clamp(-2.5, 2.5);
                    }
                }
            }

            let avg_loss = epoch_loss / (samples.len() as f32);
            if ep == 0 {
                init_loss = avg_loss;
            }
            final_loss = avg_loss;
        }

        (self.freeze(), init_loss, final_loss)
    }

    pub fn freeze(&self) -> BitNetModel {
        let out_dim = self.num_rules + 1;
        BitNetModel {
            hidden_dim: self.hidden_dim,
            num_rules: self.num_rules,
            l1: PackedBitLinear::from_float_weights(FEAT_DIM, self.hidden_dim, &self.w1),
            l2: PackedBitLinear::from_float_weights(self.hidden_dim, self.hidden_dim, &self.w2),
            head: PackedBitLinear::from_float_weights(self.hidden_dim, out_dim, &self.w3),
            head_bias: self.b3.clone(),
        }
    }
}

/// `ProposalGuide` adapter plugging `BitNetModel` directly into `SimEngine`!
pub struct BitNetGuide {
    pub model: BitNetModel,
    /// Exploration mix (`epsilon` uniform baseline so every rule retains strictly positive support for Metropolis-Hastings ergodicity!).
    pub epsilon: f64,
}

impl BitNetGuide {
    pub fn new(model: BitNetModel, epsilon: f64) -> Self {
        Self { model, epsilon }
    }
}

impl ProposalGuide for BitNetGuide {
    fn rule_weights(
        &self,
        arena: &Arena,
        root: NodeId,
        locus: NodeId,
        rules: &RuleSet,
        temp: f64,
    ) -> Vec<f64> {
        let n = rules.len();
        if n == 0 {
            return Vec::new();
        }
        let feats = extract_state_features(arena, root, locus, temp);
        let (logits, _) = self.model.evaluate(&feats);

        let inv_tau = 2.2_f32;
        let max_l = logits
            .iter()
            .take(n)
            .copied()
            .fold(f32::NEG_INFINITY, f32::max);

        let mut weights = Vec::with_capacity(n);
        let mut sum_p = 0.0_f64;
        for i in 0..n {
            let l = logits.get(i).copied().unwrap_or(0.0);
            let p = (((l - max_l) * inv_tau).exp()) as f64;
            weights.push(p);
            sum_p += p;
        }
        let uniform = 1.0 / (n as f64);
        let norm = sum_p.max(1e-12);
        for w in &mut weights {
            *w = (1.0 - self.epsilon) * (*w / norm) + self.epsilon * uniform;
        }
        weights
    }

    fn tunneling_potential(&self, arena: &Arena, root: NodeId) -> f64 {
        let feats = extract_state_features(arena, root, root, 1.0);
        let (_, val) = self.model.evaluate(&feats);
        (val.exp_m1().max(0.0) as f64).min(50.0)
    }
}
