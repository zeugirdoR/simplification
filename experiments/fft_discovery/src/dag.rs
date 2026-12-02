//! Straight-line complex linear DAG representation, exact cyclotomic symbolic
//! verification over `Z[w_N]^N`, dead-code elimination, layer-depth analysis, and JSON export.

use std::collections::HashMap;
use crate::cyclotomic::{CycElem, CycRing, MAX_PHI_DEG};
use crate::json::JsonVal;

pub const COST_ADD: f64 = 1.0;
pub const COST_NEG_I: f64 = 0.2;
pub const COST_TWIDDLE_MUL: f64 = 5.0;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DagOp {
    /// `w[out] = w[lhs] + w[rhs]` (`1` complex add, cost `1.0`)
    Add { out: usize, lhs: usize, rhs: usize },
    /// `w[out] = w[lhs] - w[rhs]` (`1` complex sub, cost `1.0`)
    Sub { out: usize, lhs: usize, rhs: usize },
    /// `w[out] = -w[src]` (`0` complex adds, cost `0.0` trivial sign)
    Neg { out: usize, src: usize },
    /// `w[out] = (-i) * w[src]` where `-i = w_N^(N/4)` (`1` `(-i)` flip, cost `0.2`)
    MulNegI { out: usize, src: usize },
    /// `w[out] = w_N^exp * w[src]` (`1` nontrivial unit twiddle mul, cost `5.0`)
    MulTwiddle { out: usize, src: usize, exp: usize },
    /// `w[out] = (sum_{d=0}^{deg-1} coeffs[d] * w_N^d) * w[src]` (`1` nontrivial cyclotomic scalar mul, cost `5.0`)
    MulCyclotomic {
        out: usize,
        src: usize,
        coeffs: Vec<i64>,
    },
}

impl DagOp {
    #[inline]
    pub fn out_wire(&self) -> usize {
        match *self {
            DagOp::Add { out, .. }
            | DagOp::Sub { out, .. }
            | DagOp::Neg { out, .. }
            | DagOp::MulNegI { out, .. }
            | DagOp::MulTwiddle { out, .. }
            | DagOp::MulCyclotomic { out, .. } => out,
        }
    }
}

#[derive(Clone, Debug)]
pub struct DagMetrics {
    pub complex_adds: usize,
    pub neg_i_flips: usize,
    pub unit_twiddle_muls: usize,
    pub cyclotomic_scalar_muls: usize,
    pub nontrivial_muls: usize,
    pub total_non_pm1_muls: usize,
    pub mdl_cost: f64,
    pub dag_depth: usize,
    pub layer_counts: Vec<(usize, usize, usize, usize)>, // (layer, adds, flips, muls)
}

#[derive(Clone, Debug)]
pub struct DagProgram {
    pub num_inputs: usize,
    pub cyc_n: usize,
    pub ops: Vec<DagOp>,
    pub outputs: Vec<usize>,
}

impl DagProgram {
    /// Remove any unreachable operations and compact wire indices densely `[0 .. total_wires)`.
    pub fn prune_dead_ops(&mut self) {
        let mut def_map: HashMap<usize, usize> = HashMap::new();
        for (idx, op) in self.ops.iter().enumerate() {
            def_map.insert(op.out_wire(), idx);
        }
        let mut live_wires = std::collections::HashSet::new();
        let mut stack: Vec<usize> = Vec::new();
        for &out_w in &self.outputs {
            if live_wires.insert(out_w) {
                stack.push(out_w);
            }
        }
        while let Some(w) = stack.pop() {
            if let Some(&op_idx) = def_map.get(&w) {
                match &self.ops[op_idx] {
                    DagOp::Add { lhs, rhs, .. } | DagOp::Sub { lhs, rhs, .. } => {
                        if live_wires.insert(*lhs) {
                            stack.push(*lhs);
                        }
                        if live_wires.insert(*rhs) {
                            stack.push(*rhs);
                        }
                    }
                    DagOp::Neg { src, .. }
                    | DagOp::MulNegI { src, .. }
                    | DagOp::MulTwiddle { src, .. }
                    | DagOp::MulCyclotomic { src, .. } => {
                        if live_wires.insert(*src) {
                            stack.push(*src);
                        }
                    }
                }
            }
        }

        let mut remap: HashMap<usize, usize> = HashMap::new();
        for j in 0..self.num_inputs {
            remap.insert(j, j);
        }
        let mut next_id = self.num_inputs;
        let mut new_ops = Vec::new();
        for op in &self.ops {
            let ow = op.out_wire();
            if !live_wires.contains(&ow) {
                continue;
            }
            let new_out = next_id;
            next_id += 1;
            let mapped = match op {
                DagOp::Add { lhs, rhs, .. } => DagOp::Add {
                    out: new_out,
                    lhs: remap[lhs],
                    rhs: remap[rhs],
                },
                DagOp::Sub { lhs, rhs, .. } => DagOp::Sub {
                    out: new_out,
                    lhs: remap[lhs],
                    rhs: remap[rhs],
                },
                DagOp::Neg { src, .. } => DagOp::Neg {
                    out: new_out,
                    src: remap[src],
                },
                DagOp::MulNegI { src, .. } => DagOp::MulNegI {
                    out: new_out,
                    src: remap[src],
                },
                DagOp::MulTwiddle { src, exp, .. } => DagOp::MulTwiddle {
                    out: new_out,
                    src: remap[src],
                    exp: *exp,
                },
                DagOp::MulCyclotomic { src, coeffs, .. } => DagOp::MulCyclotomic {
                    out: new_out,
                    src: remap[src],
                    coeffs: coeffs.clone(),
                },
            };
            remap.insert(ow, new_out);
            new_ops.push(mapped);
        }
        self.ops = new_ops;
        for out_w in &mut self.outputs {
            *out_w = remap[out_w];
        }
    }

    pub fn metrics(&self) -> DagMetrics {
        let mut complex_adds = 0usize;
        let mut neg_i_flips = 0usize;
        let mut unit_twiddle_muls = 0usize;
        let mut cyclotomic_scalar_muls = 0usize;

        let max_wire = self
            .ops
            .iter()
            .map(|o| o.out_wire())
            .chain(self.outputs.iter().copied())
            .max()
            .unwrap_or(self.num_inputs.saturating_sub(1));
        let mut depth = vec![0usize; max_wire + 1];
        let mut max_d = 0usize;
        let mut op_layers: Vec<(usize, &DagOp)> = Vec::with_capacity(self.ops.len());

        for op in &self.ops {
            let d = match op {
                DagOp::Add { out, lhs, rhs } | DagOp::Sub { out, lhs, rhs } => {
                    complex_adds += 1;
                    let dl = depth[*lhs].max(depth[*rhs]) + 1;
                    depth[*out] = dl;
                    dl
                }
                DagOp::Neg { out, src } => {
                    let dl = depth[*src];
                    depth[*out] = dl;
                    dl
                }
                DagOp::MulNegI { out, src } => {
                    neg_i_flips += 1;
                    let dl = depth[*src] + 1;
                    depth[*out] = dl;
                    dl
                }
                DagOp::MulTwiddle { out, src, .. } => {
                    unit_twiddle_muls += 1;
                    let dl = depth[*src] + 1;
                    depth[*out] = dl;
                    dl
                }
                DagOp::MulCyclotomic { out, src, .. } => {
                    cyclotomic_scalar_muls += 1;
                    let dl = depth[*src] + 1;
                    depth[*out] = dl;
                    dl
                }
            };
            if d > max_d {
                max_d = d;
            }
            op_layers.push((d, op));
        }

        let mut layer_counts = Vec::new();
        for l in 1..=max_d {
            let mut la = 0usize;
            let mut lf = 0usize;
            let mut lm = 0usize;
            for &(dl, op) in &op_layers {
                if dl == l {
                    match op {
                        DagOp::Add { .. } | DagOp::Sub { .. } => la += 1,
                        DagOp::Neg { .. } => {}
                        DagOp::MulNegI { .. } => lf += 1,
                        DagOp::MulTwiddle { .. } | DagOp::MulCyclotomic { .. } => lm += 1,
                    }
                }
            }
            if la + lf + lm > 0 {
                layer_counts.push((l, la, lf, lm));
            }
        }

        let nontrivial_muls = unit_twiddle_muls + cyclotomic_scalar_muls;
        let total_non_pm1_muls = nontrivial_muls + neg_i_flips;
        let mdl_cost = COST_TWIDDLE_MUL * (nontrivial_muls as f64)
            + COST_ADD * (complex_adds as f64)
            + COST_NEG_I * (neg_i_flips as f64);

        DagMetrics {
            complex_adds,
            neg_i_flips,
            unit_twiddle_muls,
            cyclotomic_scalar_muls,
            nontrivial_muls,
            total_non_pm1_muls,
            mdl_cost,
            dag_depth: max_d,
            layer_counts,
        }
    }

    /// Symbolically execute the straight-line DAG over `Z[w_N]^num_inputs` and verify exact
    /// entry-by-entry algebraic equality against `target_matrix`.
    pub fn verify_exact(
        &self,
        ring: &CycRing,
        target_matrix: &[Vec<CycElem>],
    ) -> Result<(), String> {
        if ring.n != self.cyc_n {
            return Err(format!("ring.n={} != dag.cyc_n={}", ring.n, self.cyc_n));
        }
        let n_in = self.num_inputs;
        let mut env: HashMap<usize, Vec<CycElem>> = HashMap::new();
        for j in 0..n_in {
            let mut unit = vec![CycElem::ZERO; n_in];
            unit[j] = CycElem::from_int(1);
            env.insert(j, unit);
        }

        for (step_idx, op) in self.ops.iter().enumerate() {
            match op {
                DagOp::Add { out, lhs, rhs } => {
                    let a = env
                        .get(lhs)
                        .ok_or_else(|| format!("step {}: missing lhs w{}", step_idx, lhs))?;
                    let b = env
                        .get(rhs)
                        .ok_or_else(|| format!("step {}: missing rhs w{}", step_idx, rhs))?;
                    let v: Vec<CycElem> = (0..n_in).map(|j| a[j].add(b[j])).collect();
                    env.insert(*out, v);
                }
                DagOp::Sub { out, lhs, rhs } => {
                    let a = env
                        .get(lhs)
                        .ok_or_else(|| format!("step {}: missing lhs w{}", step_idx, lhs))?;
                    let b = env
                        .get(rhs)
                        .ok_or_else(|| format!("step {}: missing rhs w{}", step_idx, rhs))?;
                    let v: Vec<CycElem> = (0..n_in).map(|j| a[j].sub(b[j])).collect();
                    env.insert(*out, v);
                }
                DagOp::Neg { out, src } => {
                    let a = env
                        .get(src)
                        .ok_or_else(|| format!("step {}: missing src w{}", step_idx, src))?;
                    let v: Vec<CycElem> = (0..n_in).map(|j| a[j].neg()).collect();
                    env.insert(*out, v);
                }
                DagOp::MulNegI { out, src } => {
                    let ni = ring
                        .neg_i
                        .ok_or_else(|| format!("step {}: MulNegI invalid for N={}", step_idx, ring.n))?;
                    let a = env
                        .get(src)
                        .ok_or_else(|| format!("step {}: missing src w{}", step_idx, src))?;
                    let v: Vec<CycElem> = (0..n_in).map(|j| ring.mul(a[j], ni)).collect();
                    env.insert(*out, v);
                }
                DagOp::MulTwiddle { out, src, exp } => {
                    if *exp == 0
                        || (ring.n % 2 == 0 && *exp == ring.n / 2)
                        || (ring.n % 4 == 0 && (*exp == ring.n / 4 || *exp == 3 * ring.n / 4))
                    {
                        return Err(format!(
                            "step {}: trivial/imag exponent {} disguised as MulTwiddle",
                            step_idx, exp
                        ));
                    }
                    let tw = ring.pow_w(*exp);
                    let a = env
                        .get(src)
                        .ok_or_else(|| format!("step {}: missing src w{}", step_idx, src))?;
                    let v: Vec<CycElem> = (0..n_in).map(|j| ring.mul(a[j], tw)).collect();
                    env.insert(*out, v);
                }
                DagOp::MulCyclotomic { out, src, coeffs } => {
                    let mut c = [0i64; MAX_PHI_DEG];
                    for (d, &val) in coeffs.iter().enumerate().take(ring.deg) {
                        c[d] = val;
                    }
                    let ce = CycElem { coeffs: c };
                    if coeffs[1..ring.deg].iter().all(|&x| x == 0) {
                        return Err(format!(
                            "step {}: pure integer {:?} forbidden as MulCyclotomic",
                            step_idx, coeffs
                        ));
                    }
                    let a = env
                        .get(src)
                        .ok_or_else(|| format!("step {}: missing src w{}", step_idx, src))?;
                    let v: Vec<CycElem> = (0..n_in).map(|j| ring.mul(a[j], ce)).collect();
                    env.insert(*out, v);
                }
            }
        }

        if self.outputs.len() != target_matrix.len() {
            return Err(format!(
                "outputs len {} != target len {}",
                self.outputs.len(),
                target_matrix.len()
            ));
        }
        for (k, &out_w) in self.outputs.iter().enumerate() {
            let got = env
                .get(&out_w)
                .ok_or_else(|| format!("output Y_{} missing wire w{}", k, out_w))?;
            for j in 0..n_in {
                if got[j] != target_matrix[k][j] {
                    return Err(format!(
                        "algebraic mismatch at Y_{}, x_{}: got {}, expected {}",
                        k,
                        j,
                        ring.format_elem(got[j]),
                        ring.format_elem(target_matrix[k][j])
                    ));
                }
            }
        }
        Ok(())
    }

    pub fn format_wire_name(&self, w: usize) -> String {
        if w < self.num_inputs {
            format!("x{}", w)
        } else {
            format!("w{}", w)
        }
    }

    pub fn format_equations(&self, ring: &CycRing) -> Vec<String> {
        let mut lines = Vec::with_capacity(self.ops.len() + self.outputs.len());
        for op in &self.ops {
            let s = match op {
                DagOp::Add { out, lhs, rhs } => format!(
                    "{} = {} + {}",
                    self.format_wire_name(*out),
                    self.format_wire_name(*lhs),
                    self.format_wire_name(*rhs)
                ),
                DagOp::Sub { out, lhs, rhs } => format!(
                    "{} = {} - {}",
                    self.format_wire_name(*out),
                    self.format_wire_name(*lhs),
                    self.format_wire_name(*rhs)
                ),
                DagOp::Neg { out, src } => format!(
                    "{} = -{}",
                    self.format_wire_name(*out),
                    self.format_wire_name(*src)
                ),
                DagOp::MulNegI { out, src } => format!(
                    "{} = (-i) * {}",
                    self.format_wire_name(*out),
                    self.format_wire_name(*src)
                ),
                DagOp::MulTwiddle { out, src, exp } => format!(
                    "{} = w{}^{} * {}",
                    self.format_wire_name(*out),
                    self.cyc_n,
                    exp,
                    self.format_wire_name(*src)
                ),
                DagOp::MulCyclotomic { out, src, coeffs } => {
                    let mut c = [0i64; MAX_PHI_DEG];
                    for (d, &v) in coeffs.iter().enumerate().take(ring.deg) {
                        c[d] = v;
                    }
                    format!(
                        "{} = {} * {}",
                        self.format_wire_name(*out),
                        ring.format_elem(CycElem { coeffs: c }),
                        self.format_wire_name(*src)
                    )
                }
            };
            lines.push(s);
        }
        for (k, &w) in self.outputs.iter().enumerate() {
            lines.push(format!("Y{} = {}", k, self.format_wire_name(w)));
        }
        lines
    }

    pub fn to_json(&self, ring: &CycRing) -> JsonVal {
        let m = self.metrics();
        let ops_json: Vec<JsonVal> = self
            .ops
            .iter()
            .map(|op| match op {
                DagOp::Add { out, lhs, rhs } => JsonVal::obj(vec![
                    ("op", JsonVal::str("add")),
                    ("out", JsonVal::usize(*out)),
                    ("lhs", JsonVal::usize(*lhs)),
                    ("rhs", JsonVal::usize(*rhs)),
                ]),
                DagOp::Sub { out, lhs, rhs } => JsonVal::obj(vec![
                    ("op", JsonVal::str("sub")),
                    ("out", JsonVal::usize(*out)),
                    ("lhs", JsonVal::usize(*lhs)),
                    ("rhs", JsonVal::usize(*rhs)),
                ]),
                DagOp::Neg { out, src } => JsonVal::obj(vec![
                    ("op", JsonVal::str("neg")),
                    ("out", JsonVal::usize(*out)),
                    ("src", JsonVal::usize(*src)),
                ]),
                DagOp::MulNegI { out, src } => JsonVal::obj(vec![
                    ("op", JsonVal::str("mul_neg_i")),
                    ("out", JsonVal::usize(*out)),
                    ("src", JsonVal::usize(*src)),
                ]),
                DagOp::MulTwiddle { out, src, exp } => JsonVal::obj(vec![
                    ("op", JsonVal::str("mul_twiddle")),
                    ("out", JsonVal::usize(*out)),
                    ("src", JsonVal::usize(*src)),
                    ("exp", JsonVal::usize(*exp)),
                ]),
                DagOp::MulCyclotomic { out, src, coeffs } => JsonVal::obj(vec![
                    ("op", JsonVal::str("mul_cyclotomic")),
                    ("out", JsonVal::usize(*out)),
                    ("src", JsonVal::usize(*src)),
                    (
                        "coeffs",
                        JsonVal::arr(coeffs.iter().map(|&v| JsonVal::int(v)).collect()),
                    ),
                ]),
            })
            .collect();

        let layers_json: Vec<JsonVal> = m
            .layer_counts
            .iter()
            .map(|&(layer, adds, flips, muls)| {
                JsonVal::obj(vec![
                    ("layer", JsonVal::usize(layer)),
                    ("adds", JsonVal::usize(adds)),
                    ("neg_i_flips", JsonVal::usize(flips)),
                    ("nontrivial_muls", JsonVal::usize(muls)),
                ])
            })
            .collect();

        let eqs_json: Vec<JsonVal> = self
            .format_equations(ring)
            .into_iter()
            .map(|s| JsonVal::str(&s))
            .collect();

        JsonVal::obj_pretty(
            vec![
                ("num_inputs", JsonVal::usize(self.num_inputs)),
                ("cyc_n", JsonVal::usize(self.cyc_n)),
                ("complex_adds", JsonVal::usize(m.complex_adds)),
                ("neg_i_flips", JsonVal::usize(m.neg_i_flips)),
                ("unit_twiddle_muls", JsonVal::usize(m.unit_twiddle_muls)),
                (
                    "cyclotomic_scalar_muls",
                    JsonVal::usize(m.cyclotomic_scalar_muls),
                ),
                ("nontrivial_muls", JsonVal::usize(m.nontrivial_muls)),
                ("total_non_pm1_muls", JsonVal::usize(m.total_non_pm1_muls)),
                ("mdl_cost", JsonVal::float(m.mdl_cost)),
                ("dag_depth", JsonVal::usize(m.dag_depth)),
                ("layers", JsonVal::arr(layers_json)),
                (
                    "outputs",
                    JsonVal::arr(self.outputs.iter().map(|&w| JsonVal::usize(w)).collect()),
                ),
                ("ops", JsonVal::arr_pretty(ops_json, 8)),
                ("equations", JsonVal::arr_pretty(eqs_json, 8)),
            ],
            6,
        )
    }
}

/// Emit a scalar-multiplied wire `(sign_out, wire_id)` for `c * src_wire` into `ops`,
/// without cross-wire deduplication (used by Naive) or with optional cache maps.
pub fn lower_scalar_term(
    ring: &CycRing,
    c: CycElem,
    src_wire: usize,
    ops: &mut Vec<DagOp>,
    next_wire: &mut usize,
    mut neg_i_cache: Option<&mut HashMap<usize, usize>>,
    mut twiddle_cache: Option<&mut HashMap<(usize, CycElem), (i8, usize)>>,
) -> Vec<(i8, usize)> {
    if c.is_zero() {
        return Vec::new();
    }
    let (sgn, g, prim) = c.factor_content();
    // Pure integer case: `c = sgn * g`
    if prim.coeffs[1..ring.deg].iter().all(|&x| x == 0) && prim.coeffs[0] == 1 {
        return vec![(sgn, src_wire); g as usize];
    }

    // Check if `prim` is `+- (-i)` when `4 | N`
    if let Some(ni) = ring.neg_i {
        if prim == ni || prim == ni.neg() {
            let ni_sgn = if prim == ni { 1i8 } else { -1i8 };
            let total_sgn = sgn * ni_sgn;
            let flipped_w = if let Some(ref mut cache) = neg_i_cache {
                if let Some(&w) = cache.get(&src_wire) {
                    w
                } else {
                    let w = *next_wire;
                    *next_wire += 1;
                    ops.push(DagOp::MulNegI {
                        out: w,
                        src: src_wire,
                    });
                    cache.insert(src_wire, w);
                    w
                }
            } else {
                let w = *next_wire;
                *next_wire += 1;
                ops.push(DagOp::MulNegI {
                    out: w,
                    src: src_wire,
                });
                w
            };
            return vec![(total_sgn, flipped_w); g as usize];
        }
    }

    // Check if cached in twiddle_cache
    if let Some(ref mut tcache) = twiddle_cache {
        if let Some(&(csgn, cw)) = tcache.get(&(src_wire, prim)) {
            return vec![(sgn * csgn, cw); g as usize];
        }
    }

    // Check if `prim` is a pure unit root of unity `+- w_N^r`
    let mut unit_match: Option<(i8, usize)> = None;
    for r in 1..ring.n {
        if prim == ring.powers[r] {
            unit_match = Some((1, r));
            break;
        }
        if prim == ring.powers[r].neg() {
            unit_match = Some((-1, r));
            break;
        }
    }

    let (mul_sgn, mul_w) = if let Some((usgn, exp)) = unit_match {
        // Normalize `exp` into `[1 .. N/2)` if `N` is even (`w^(r + N/2) = -w^r`) so `-w_5^4` etc. stay valid `MulTwiddle`!
        let (norm_sgn, norm_exp) = if ring.n % 2 == 0 && exp > ring.n / 2 {
            (-usgn, exp - ring.n / 2)
        } else {
            (usgn, exp)
        };
        let w = *next_wire;
        *next_wire += 1;
        ops.push(DagOp::MulTwiddle {
            out: w,
            src: src_wire,
            exp: norm_exp,
        });
        (norm_sgn, w)
    } else {
        let w = *next_wire;
        *next_wire += 1;
        ops.push(DagOp::MulCyclotomic {
            out: w,
            src: src_wire,
            coeffs: prim.coeffs[0..ring.deg].to_vec(),
        });
        (1i8, w)
    };

    if let Some(ref mut tcache) = twiddle_cache {
        tcache.insert((src_wire, prim), (mul_sgn, mul_w));
    }

    vec![(sgn * mul_sgn, mul_w); g as usize]
}

/// Emit left-to-right binary `Add`/`Sub` (and at most one `Neg` if all signs are `-1`) for a non-empty list of `(sign, wire)`.
pub fn lower_signed_sum(
    terms: &[(i8, usize)],
    ops: &mut Vec<DagOp>,
    next_wire: &mut usize,
) -> usize {
    assert!(!terms.is_empty());
    // Prefer starting with a `+1` term if one exists so we never need a leading `Neg`!
    let mut ordered: Vec<(i8, usize)> = Vec::with_capacity(terms.len());
    if let Some(pos_idx) = terms.iter().position(|&(s, _)| s > 0) {
        ordered.push(terms[pos_idx]);
        for (idx, &t) in terms.iter().enumerate() {
            if idx != pos_idx {
                ordered.push(t);
            }
        }
    } else {
        ordered.extend_from_slice(terms);
    }

    let (first_s, first_w) = ordered[0];
    if ordered.len() == 1 {
        if first_s > 0 {
            return first_w;
        } else {
            let nw = *next_wire;
            *next_wire += 1;
            ops.push(DagOp::Neg {
                out: nw,
                src: first_w,
            });
            return nw;
        }
    }

    // If ALL terms are `-1`, compute `-(w0 + w1 + ...)`? No, `(-w0) - w1 - ...` still takes `len - 1` subs + 1 Neg (`0` cost),
    // or `-(w0 + w1 + ...)` takes `len - 1` adds + 1 Neg (`0` cost)! `-(w0 + w1 + ...)` is cleaner!
    if first_s < 0 {
        let mut acc = first_w;
        for &(_, w) in &ordered[1..] {
            let nw = *next_wire;
            *next_wire += 1;
            ops.push(DagOp::Add {
                out: nw,
                lhs: acc,
                rhs: w,
            });
            acc = nw;
        }
        let neg_out = *next_wire;
        *next_wire += 1;
        ops.push(DagOp::Neg {
            out: neg_out,
            src: acc,
        });
        return neg_out;
    }

    let mut acc = first_w;
    for &(s, w) in &ordered[1..] {
        let nw = *next_wire;
        *next_wire += 1;
        if s > 0 {
            ops.push(DagOp::Add {
                out: nw,
                lhs: acc,
                rhs: w,
            });
        } else {
            ops.push(DagOp::Sub {
                out: nw,
                lhs: acc,
                rhs: w,
            });
        }
        acc = nw;
    }
    acc
}
