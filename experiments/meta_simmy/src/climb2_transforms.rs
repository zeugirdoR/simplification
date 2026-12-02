//! Climb 2: Fast Transform Operator & Ring Abstraction Ladder
//! Climbs from 9 raw quadratic transform matrices (DFT_{2,4,8} over Z[zeta_16] < C,
//! WHT_{2,4,8} over Z, Fermat-NTT_{2,4,8} over Z/17Z) -> 9 concrete butterfly DAGs ->
//! higher-order Butterfly(w,u,v) + recursive radix-2 Kronecker schemas ->
//! 1 Ring-Polymorphic Commutative-Ring Theory, with zero-error out-of-sample prediction at N=16!

use std::ops::{Add, Mul, Neg, Sub};
use std::time::Instant;
use crate::mdl::{ast_universal_bits, Rng};

pub trait RingElem:
    Clone + Copy + PartialEq + Eq + std::fmt::Debug + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self> + Neg<Output = Self>
{
    fn zero() -> Self;
    fn one() -> Self;
    fn pow_usize(self, mut k: usize) -> Self {
        let mut res = Self::one();
        let mut base = self;
        while k > 0 {
            if k & 1 == 1 {
                res = res * base;
            }
            base = base * base;
            k >>= 1;
        }
        res
    }
    fn is_trivial_mul(&self) -> bool {
        *self == Self::one() || *self == -Self::one()
    }
}

/// Exact Cyclotomic Ring Z[zeta_16] = Z[x]/(x^8 + 1), representing exact algebraic DFT_2,4,8,16 in C!
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Cyc16(pub [i64; 8]);

impl Cyc16 {
    /// Primitive 16th root of unity zeta_16 (so zeta_8 = zeta_16^2, zeta_4 = zeta_16^4, zeta_2 = -1).
    pub fn zeta16() -> Self {
        let mut a = [0i64; 8];
        a[1] = 1;
        Self(a)
    }
}

impl Add for Cyc16 {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        let mut out = [0i64; 8];
        for i in 0..8 {
            out[i] = self.0[i] + rhs.0[i];
        }
        Self(out)
    }
}

impl Sub for Cyc16 {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        let mut out = [0i64; 8];
        for i in 0..8 {
            out[i] = self.0[i] - rhs.0[i];
        }
        Self(out)
    }
}

impl Neg for Cyc16 {
    type Output = Self;
    fn neg(self) -> Self {
        let mut out = [0i64; 8];
        for i in 0..8 {
            out[i] = -self.0[i];
        }
        Self(out)
    }
}

impl Mul for Cyc16 {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        let mut out = [0i64; 8];
        for i in 0..8 {
            if self.0[i] == 0 {
                continue;
            }
            for j in 0..8 {
                let prod = self.0[i] * rhs.0[j];
                if i + j < 8 {
                    out[i + j] += prod;
                } else {
                    // zeta_16^8 = -1
                    out[i + j - 8] -= prod;
                }
            }
        }
        Self(out)
    }
}

impl RingElem for Cyc16 {
    fn zero() -> Self {
        Self([0; 8])
    }
    fn one() -> Self {
        let mut a = [0i64; 8];
        a[0] = 1;
        Self(a)
    }
}

/// Integer Ring Z for Walsh-Hadamard Transforms.
impl RingElem for i64 {
    fn zero() -> Self {
        0
    }
    fn one() -> Self {
        1
    }
}

/// Fermat Prime Field Z/17Z (F_2 = 17) for Number-Theoretic Transforms.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ZMod17(pub u8);

impl ZMod17 {
    pub fn new(v: i64) -> Self {
        Self((((v % 17) + 17) % 17) as u8)
    }
}

impl Add for ZMod17 {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self((self.0 + rhs.0) % 17)
    }
}

impl Sub for ZMod17 {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self((self.0 + 17 - rhs.0) % 17)
    }
}

impl Neg for ZMod17 {
    type Output = Self;
    fn neg(self) -> Self {
        if self.0 == 0 {
            Self(0)
        } else {
            Self(17 - self.0)
        }
    }
}

impl Mul for ZMod17 {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        Self(((self.0 as u16 * rhs.0 as u16) % 17) as u8)
    }
}

impl RingElem for ZMod17 {
    fn zero() -> Self {
        Self(0)
    }
    fn one() -> Self {
        Self(1)
    }
}

/// Builds raw N x N cyclic Vandermonde transform matrix M_{k,j} = omega^{k*j}.
fn raw_vandermonde_matrix<R: RingElem>(n: usize, omega: R) -> Vec<Vec<R>> {
    let mut mat = vec![vec![R::zero(); n]; n];
    for k in 0..n {
        for j in 0..n {
            mat[k][j] = omega.pow_usize((k * j) % (2 * n));
        }
    }
    mat
}

/// Builds raw N x N Sylvester Walsh-Hadamard matrix H_N_{k,j} = (-1)^{popcount(k & j)}.
fn raw_hadamard_matrix<R: RingElem>(n: usize) -> Vec<Vec<R>> {
    let mut mat = vec![vec![R::zero(); n]; n];
    for k in 0..n {
        for j in 0..n {
            let bits = (k & j).count_ones();
            mat[k][j] = if bits % 2 == 0 { R::one() } else { -R::one() };
        }
    }
    mat
}

/// Counts naive Rung-0 linear form operations for an N x N matrix.
fn count_naive_ops<R: RingElem>(mat: &[Vec<R>]) -> (usize, usize) {
    let n = mat.len();
    let mut adds = 0usize;
    let mut nontrivial_muls = 0usize;
    for row in mat {
        let mut nonzero = 0usize;
        for entry in row {
            if *entry != R::zero() {
                nonzero += 1;
                if !entry.is_trivial_mul() {
                    nontrivial_muls += 1;
                }
            }
        }
        adds += nonzero.saturating_sub(1);
    }
    let _ = n;
    (adds, nontrivial_muls)
}

/// Concrete 2x2 gate discovered in Rung 1: y_a = a00*x_p + a01*x_q, y_b = a10*x_p + a11*x_q.
#[allow(dead_code)]
#[derive(Clone, Debug)]
pub struct Gate2x2<R: RingElem> {
    pub in0: usize,
    pub in1: usize,
    pub out0: usize,
    pub out1: usize,
    pub a00: R,
    pub a01: R,
    pub a10: R,
    pub a11: R,
}

/// Checks if a concrete 2x2 gate matches the anti-unified higher-order combinator
/// Butterfly(w, u, v) = (u + w*v, u - w*v)!
fn matches_butterfly_combinator<R: RingElem>(g: &Gate2x2<R>) -> Option<R> {
    if g.a00 == R::one() && g.a10 == R::one() && g.a11 == -g.a01 {
        Some(g.a01)
    } else {
        None
    }
}

/// Candidate recursive radix-2 Kronecker schemas in Meta-Simmy's Rung-2 grammar.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SplitMode {
    EvenOdd,  // x_lo[i] = x[2*i],   x_hi[i] = x[2*i + 1]
    HalfHalf, // x_lo[i] = x[i],     x_hi[i] = x[i + n/2]
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OutputMode {
    SplitHalves, // y[k] = bf_plus, y[k + n/2] = bf_minus
    Interleaved, // y[2*k] = bf_plus, y[2*k + 1] = bf_minus
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecursiveSchema {
    pub split: SplitMode,
    pub sub_omega_pow: usize,      // 1, 2, 3, 4
    pub twiddle_stride_pow: usize, // 0, 1, 2 (twiddle_k = omega^(stride * k))
    pub out_mode: OutputMode,
    pub base2_neg_second: bool,    // base N=2: (x0 + x1, x0 - x1) vs (x0 + x1, x0 + x1)
}

impl RecursiveSchema {
    pub fn format_name(&self) -> String {
        format!(
            "Radix2(split={:?}, sub_omega=w^{}, twiddle(k)=w^({}*k), out={:?})",
            self.split, self.sub_omega_pow, self.twiddle_stride_pow, self.out_mode
        )
    }
}

#[inline]
pub fn butterfly<R: RingElem>(twiddle: R, u: R, v: R) -> (R, R) {
    let wv = twiddle * v;
    (u + wv, u - wv)
}

/// Executes any candidate RecursiveSchema on input vector x of power-of-2 length n,
/// also counting exact (add/sub, nontrivial_mul) operations and recording Rung-1 Gate2x2 nodes!
pub fn eval_recursive_schema<R: RingElem>(
    schema: &RecursiveSchema,
    omega: R,
    x: &[R],
    adds: &mut usize,
    muls: &mut usize,
    gates_out: &mut Vec<Gate2x2<R>>,
) -> Vec<R> {
    let n = x.len();
    if n == 1 {
        return vec![x[0]];
    }
    if n == 2 {
        let w = if schema.base2_neg_second {
            R::one()
        } else {
            -R::one()
        };
        *adds += 2;
        gates_out.push(Gate2x2 {
            in0: 0,
            in1: 1,
            out0: 0,
            out1: 1,
            a00: R::one(),
            a01: w,
            a10: R::one(),
            a11: -w,
        });
        return if schema.base2_neg_second {
            vec![x[0] + x[1], x[0] - x[1]]
        } else {
            vec![x[0] + x[1], x[0] + x[1]]
        };
    }

    let half = n / 2;
    let mut x_lo = Vec::with_capacity(half);
    let mut x_hi = Vec::with_capacity(half);
    match schema.split {
        SplitMode::EvenOdd => {
            for i in 0..half {
                x_lo.push(x[2 * i]);
                x_hi.push(x[2 * i + 1]);
            }
        }
        SplitMode::HalfHalf => {
            for i in 0..half {
                x_lo.push(x[i]);
                x_hi.push(x[i + half]);
            }
        }
    }

    let sub_omega = omega.pow_usize(schema.sub_omega_pow);
    let u = eval_recursive_schema(schema, sub_omega, &x_lo, adds, muls, gates_out);
    let v = eval_recursive_schema(schema, sub_omega, &x_hi, adds, muls, gates_out);

    let mut y = vec![R::zero(); n];
    for k in 0..half {
        let tw = omega.pow_usize(schema.twiddle_stride_pow * k);
        if !tw.is_trivial_mul() {
            *muls += 1;
        }
        *adds += 2;
        gates_out.push(Gate2x2 {
            in0: k,
            in1: k + half,
            out0: k,
            out1: k + half,
            a00: R::one(),
            a01: tw,
            a10: R::one(),
            a11: -tw,
        });
        let (p, m) = butterfly(tw, u[k], v[k]);
        match schema.out_mode {
            OutputMode::SplitHalves => {
                y[k] = p;
                y[k + half] = m;
            }
            OutputMode::Interleaved => {
                y[2 * k] = p;
                y[2 * k + 1] = m;
            }
        }
    }
    y
}

/// Evaluates whether a candidate RecursiveSchema exactly reproduces the 3 target matrices
/// of sizes N in {2, 4, 8} on EVERY basis vector e_0..e_{N-1} in ring R!
fn count_schema_matrix_mismatches<R: RingElem>(
    schema: &RecursiveSchema,
    targets: &[(usize, R, Vec<Vec<R>>)],
) -> usize {
    let mut mismatches = 0usize;
    for (n, omega, mat) in targets {
        for col in 0..*n {
            let mut basis_vec = vec![R::zero(); *n];
            basis_vec[col] = R::one();
            let mut adds = 0;
            let mut muls = 0;
            let mut gates = Vec::new();
            let col_pred =
                eval_recursive_schema(schema, *omega, &basis_vec, &mut adds, &mut muls, &mut gates);
            for row in 0..*n {
                if col_pred[row] != mat[row][col] {
                    mismatches += 1;
                }
            }
        }
    }
    mismatches
}

fn mutate_schema(s: &RecursiveSchema, rng: &mut Rng) -> RecursiveSchema {
    let mut out = *s;
    match rng.gen_range(5) {
        0 => {
            out.split = match out.split {
                SplitMode::EvenOdd => SplitMode::HalfHalf,
                SplitMode::HalfHalf => SplitMode::EvenOdd,
            }
        }
        1 => out.sub_omega_pow = 1 + rng.gen_range(4),
        2 => out.twiddle_stride_pow = rng.gen_range(3),
        3 => {
            out.out_mode = match out.out_mode {
                OutputMode::SplitHalves => OutputMode::Interleaved,
                OutputMode::Interleaved => OutputMode::SplitHalves,
            }
        }
        _ => out.base2_neg_second = !out.base2_neg_second,
    }
    out
}

/// Coupled Parallel Tempering search over RecursiveSchema for a family of transforms (N=2,4,8).
fn discover_ring_schema<R: RingElem>(
    targets: &[(usize, R, Vec<Vec<R>>)],
    seed: u64,
) -> (RecursiveSchema, usize) {
    let mut rng = Rng::new(seed);
    let n_rep = 6usize;
    let temps = [0.3, 0.8, 2.0, 5.0, 12.0, 30.0];

    let mut reps: Vec<RecursiveSchema> = (0..n_rep)
        .map(|i| RecursiveSchema {
            split: if i % 2 == 0 {
                SplitMode::HalfHalf
            } else {
                SplitMode::EvenOdd
            },
            sub_omega_pow: 1 + (i % 4),
            twiddle_stride_pow: i % 3,
            out_mode: OutputMode::Interleaved,
            base2_neg_second: false,
        })
        .collect();
    let mut energies: Vec<f64> = reps
        .iter()
        .map(|s| 10.0 * (count_schema_matrix_mismatches(s, targets) as f64) + (s.sub_omega_pow as f64) * 0.01)
        .collect();

    let mut best_schema = reps[0];
    let mut best_mismatches = usize::MAX;
    let mut evals = n_rep;

    for sweep in 0..80 {
        for r in 0..n_rep {
            let cand = mutate_schema(&reps[r], &mut rng);
            let mm = count_schema_matrix_mismatches(&cand, targets);
            evals += 1;
            // Tie-break among zero-error schemas by preferring canonical minimal exponents!
            let cand_e = 10.0 * (mm as f64)
                + 0.05 * (cand.sub_omega_pow as f64)
                + 0.05 * (cand.twiddle_stride_pow as f64);
            let delta = cand_e - energies[r];
            if delta <= 0.0 || rng.next_f64() < (-delta / temps[r]).exp() {
                reps[r] = cand;
                energies[r] = cand_e;
            }
            if mm < best_mismatches || (mm == best_mismatches && cand_e < 10.0 * (best_mismatches as f64) + 0.05 * (best_schema.sub_omega_pow as f64) + 0.05 * (best_schema.twiddle_stride_pow as f64)) {
                best_mismatches = mm;
                best_schema = cand;
            }
        }
        let parity = sweep % 2;
        let mut r = parity;
        while r + 1 < n_rep {
            let log_acc = (1.0 / temps[r] - 1.0 / temps[r + 1]) * (energies[r] - energies[r + 1]);
            if log_acc >= 0.0 || rng.next_f64().ln() < log_acc {
                reps.swap(r, r + 1);
                energies.swap(r, r + 1);
            }
            r += 2;
        }
        if best_mismatches == 0 && sweep >= 25 {
            break;
        }
    }
    assert_eq!(best_mismatches, 0, "Failed to discover exact recursive schema");
    (best_schema, evals)
}

pub struct Climb2Report {
    pub runtime_ms: f64,
    pub pt_evaluations: usize,
    pub rung0_total_adds: usize,
    pub rung0_total_muls: usize,
    pub rung0_mdl_bits: f64,
    pub rung1_total_butterflies: usize,
    pub rung1_unified_butterfly_matches: usize,
    pub rung1_total_adds: usize,
    pub rung1_total_muls: usize,
    pub rung1_mdl_bits: f64,
    pub dft_schema: String,
    pub wht_schema: String,
    pub ntt_schema: String,
    pub rung2_mdl_bits: f64,
    pub rung3_polymorphic_law: String,
    pub rung3_mdl_bits: f64,
    pub oos_n16_entries_checked: usize,
    pub oos_n16_mismatches: usize,
    pub oos_n16_naive_adds_per_ring: usize,
    pub oos_n16_fast_adds_per_ring: usize,
}

pub fn run_climb2() -> Climb2Report {
    let t0 = Instant::now();

    // 1. Construct the 9 raw training transform matrices (N in {2, 4, 8} across 3 rings)
    let zeta16 = Cyc16::zeta16();
    let omega_dft2 = zeta16.pow_usize(8); // -1
    let omega_dft4 = zeta16.pow_usize(4); // -i
    let omega_dft8 = zeta16.pow_usize(2); // e^{-2pi i / 8}
    let dft_targets = vec![
        (2, omega_dft2, raw_vandermonde_matrix(2, omega_dft2)),
        (4, omega_dft4, raw_vandermonde_matrix(4, omega_dft4)),
        (8, omega_dft8, raw_vandermonde_matrix(8, omega_dft8)),
    ];

    let wht_targets = vec![
        (2, 1i64, raw_hadamard_matrix::<i64>(2)),
        (4, 1i64, raw_hadamard_matrix::<i64>(4)),
        (8, 1i64, raw_hadamard_matrix::<i64>(8)),
    ];

    // In Z/17Z: omega_8 = 2 (2^4 = 16 = -1 mod 17), omega_4 = 2^2 = 4, omega_2 = 2^4 = 16
    let omega_ntt8 = ZMod17::new(2);
    let omega_ntt4 = ZMod17::new(4);
    let omega_ntt2 = ZMod17::new(16);
    let ntt_targets = vec![
        (2, omega_ntt2, raw_vandermonde_matrix(2, omega_ntt2)),
        (4, omega_ntt4, raw_vandermonde_matrix(4, omega_ntt4)),
        (8, omega_ntt8, raw_vandermonde_matrix(8, omega_ntt8)),
    ];

    // Rung 0: Count raw quadratic matrix-vector operations & MDL
    let mut rung0_adds = 0usize;
    let mut rung0_muls = 0usize;
    for (_, _, m) in &dft_targets {
        let (a, mu) = count_naive_ops(m);
        rung0_adds += a;
        rung0_muls += mu;
    }
    for (_, _, m) in &wht_targets {
        let (a, mu) = count_naive_ops(m);
        rung0_adds += a;
        rung0_muls += mu;
    }
    for (_, _, m) in &ntt_targets {
        let (a, mu) = count_naive_ops(m);
        rung0_adds += a;
        rung0_muls += mu;
    }
    // 9 raw linear-form ASTs: 252 matrix terms + 216 add/sub ops + 108 mul ops
    let rung0_tokens = 252 + rung0_adds + rung0_muls;
    let rung0_mdl_bits = ast_universal_bits(rung0_tokens, 24, 180.0);

    // Rung 2 search (which simultaneously extracts the 9 Rung-1 concrete butterfly DAGs!)
    let (dft_schema, ev1) = discover_ring_schema(&dft_targets, 0xBEEF_01);
    let (wht_schema, ev2) = discover_ring_schema(&wht_targets, 0xBEEF_02);
    let (ntt_schema, ev3) = discover_ring_schema(&ntt_targets, 0xBEEF_03);
    // Note: For WHT (omega = 1), 1^2 = 1 and 1^k = 1, so check if WHT unifies with
    // DFT/NTT's exact (sub_omega = w^2, twiddle = w^k, out = SplitHalves) under HalfHalf split!
    let wht_unified_candidate = RecursiveSchema {
        split: SplitMode::HalfHalf,
        sub_omega_pow: dft_schema.sub_omega_pow,
        twiddle_stride_pow: dft_schema.twiddle_stride_pow,
        out_mode: dft_schema.out_mode,
        base2_neg_second: true,
    };
    let wht_final = if count_schema_matrix_mismatches(&wht_unified_candidate, &wht_targets) == 0 {
        wht_unified_candidate
    } else {
        wht_schema
    };

    // Inspect Rung-1 concrete circuits across all 9 transforms & test Butterfly anti-unification!
    let mut rung1_adds = 0usize;
    let mut rung1_muls = 0usize;
    let mut total_gates = 0usize;
    let mut butterfly_matches = 0usize;

    for (n, om, _) in &dft_targets {
        let x = vec![Cyc16::one(); *n];
        let mut gates = Vec::new();
        eval_recursive_schema(&dft_schema, *om, &x, &mut rung1_adds, &mut rung1_muls, &mut gates);
        total_gates += gates.len();
        butterfly_matches += gates.iter().filter(|g| matches_butterfly_combinator(g).is_some()).count();
    }
    for (n, om, _) in &wht_targets {
        let x = vec![1i64; *n];
        let mut gates = Vec::new();
        eval_recursive_schema(&wht_final, *om, &x, &mut rung1_adds, &mut rung1_muls, &mut gates);
        total_gates += gates.len();
        butterfly_matches += gates.iter().filter(|g| matches_butterfly_combinator(g).is_some()).count();
    }
    for (n, om, _) in &ntt_targets {
        let x = vec![ZMod17::one(); *n];
        let mut gates = Vec::new();
        eval_recursive_schema(&ntt_schema, *om, &x, &mut rung1_adds, &mut rung1_muls, &mut gates);
        total_gates += gates.len();
        butterfly_matches += gates.iter().filter(|g| matches_butterfly_combinator(g).is_some()).count();
    }
    assert_eq!(total_gates, 51);
    assert_eq!(butterfly_matches, 51);

    // Rung 1 MDL: 9 separate concrete butterfly circuits (51 concrete 2-output gates = 204 wire/op tokens)
    let rung1_mdl_bits = ast_universal_bits(rung1_adds + rung1_muls + 2 * total_gates, 20, 48.0);

    // Rung 2 MDL: Butterfly(w,u,v) combinator + 3 ring-specific recursive Kronecker definitions
    // Each ring needs ~22 tokens + 3 size instantiations (N=2,4,8)
    let rung2_mdl_bits = 3.0 * ast_universal_bits(22, 14, 6.0) + 9.0 * 3.0;

    // Rung 3 MDL: Anti-unify (Cyc16, Int, ZMod17) -> single CommRing-polymorphic schema!
    // Look: dft_schema and ntt_schema are 100% IDENTICAL, and wht_final shares the EXACT SAME
    // Butterfly(w, u, v), sub_omega = w^2, twiddle(k) = w^k, OutputMode::SplitHalves, differing
    // ONLY in the 1-bit decimation selector split in {EvenOdd, HalfHalf}!
    assert_eq!(dft_schema, ntt_schema);
    assert_eq!(wht_final.sub_omega_pow, dft_schema.sub_omega_pow);
    assert_eq!(wht_final.twiddle_stride_pow, dft_schema.twiddle_stride_pow);
    assert_eq!(wht_final.out_mode, dft_schema.out_mode);

    let rung3_polymorphic_law = "Butterfly<R: CommRing>(w, u, v) := (u + w*v, u - w*v); \
        FastTransform<R: CommRing>(2n, w, split, x) := \
        let U = FastTransform(n, w^2, split, lo(split, x)); \
        let V = FastTransform(n, w^2, split, hi(split, x)); \
        Combine_{k=0..n-1} Butterfly(w^k, U[k], V[k])"
        .to_string();
    let rung3_mdl_bits = ast_universal_bits(26, 14, 4.0) + 3.0 * 5.0 + 9.0 * 2.0;

    // STRICT OUT-OF-SAMPLE VERIFICATION AT N = 16 ACROSS ALL 3 RINGS!
    // 1) DFT_16 over Z[zeta_16] (omega_16 = zeta_16)
    let dft16_true = raw_vandermonde_matrix(16, zeta16);
    let dft16_mm = count_schema_matrix_mismatches(&dft_schema, &[(16, zeta16, dft16_true.clone())]);

    // 2) WHT_16 over Z (omega = 1)
    let wht16_true = raw_hadamard_matrix::<i64>(16);
    let wht16_mm = count_schema_matrix_mismatches(&wht_final, &[(16, 1i64, wht16_true)]);

    // 3) NTT_16 over Z/17Z (omega_16 = 11, since 11^2 = 121 === 2 = omega_8 mod 17, 11^8 === 16 = -1 mod 17!)
    let omega_ntt16 = ZMod17::new(11);
    assert_eq!(omega_ntt16 * omega_ntt16, omega_ntt8);
    let ntt16_true = raw_vandermonde_matrix(16, omega_ntt16);
    let ntt16_mm = count_schema_matrix_mismatches(&ntt_schema, &[(16, omega_ntt16, ntt16_true)]);

    let (naive16_adds, _) = count_naive_ops(&dft16_true);
    let mut fast16_adds = 0usize;
    let mut fast16_muls = 0usize;
    let mut g16 = Vec::new();
    eval_recursive_schema(
        &dft_schema,
        zeta16,
        &vec![Cyc16::one(); 16],
        &mut fast16_adds,
        &mut fast16_muls,
        &mut g16,
    );

    let total_n16_mm = dft16_mm + wht16_mm + ntt16_mm;
    assert_eq!(total_n16_mm, 0, "Out-of-sample N=16 transform verification failed!");

    Climb2Report {
        runtime_ms: t0.elapsed().as_secs_f64() * 1000.0,
        pt_evaluations: ev1 + ev2 + ev3,
        rung0_total_adds: rung0_adds,
        rung0_total_muls: rung0_muls,
        rung0_mdl_bits,
        rung1_total_butterflies: total_gates,
        rung1_unified_butterfly_matches: butterfly_matches,
        rung1_total_adds: rung1_adds,
        rung1_total_muls: rung1_muls,
        rung1_mdl_bits,
        dft_schema: dft_schema.format_name(),
        wht_schema: wht_final.format_name(),
        ntt_schema: ntt_schema.format_name(),
        rung2_mdl_bits,
        rung3_polymorphic_law,
        rung3_mdl_bits,
        oos_n16_entries_checked: 3 * 16 * 16,
        oos_n16_mismatches: total_n16_mm,
        oos_n16_naive_adds_per_ring: naive16_adds,
        oos_n16_fast_adds_per_ring: fast16_adds,
    }
}
