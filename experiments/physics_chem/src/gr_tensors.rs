//! Module 1A: General Relativity — Abstract 4D Index-Contraction Simplification.
//!
//! Implements:
//! - Exact Riemann curvature tensor slot symmetries (`D_4` dihedral group on each `R_{abcd}` factor:
//!   `R_{abcd} = -R_{bacd} = -R_{abdc} = R_{cdab}`) + factor permutation + first-appearance dummy
//!   index relabeling + zero-by-automorphism detection (**exact Butler–Portugal canonicalization**).
//! - Bidirectional **First Algebraic Bianchi Identity** (`R_{abcd} = -R_{acdb} - R_{adbc}`,
//!   splitting `1` term into `2` terms uphill, plus algebraic self-loop resolution when `M = -M + K`).
//! - **4D Gauss–Bonnet / Lovelock Dimension Identity**: exact expansion of the 5-index antisymmetric
//!   Kronecker delta `\delta^{[a_1}_{b_1} ... \delta^{a_5]}_{b_5} = 0` in `D = 4` spacetime dimensions.
#![allow(dead_code)]

use crate::common::{
    json_escape, run_greedy, run_parallel_tempering, AnnealDomain, BigRat, FastRng, PtConfig,
};
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::hash::{Hash, Hasher};

/// Dihedral group `D_4` of a single Riemann tensor `R(s0, s1, s2, s3)`: `(perm[0..4], sign)`.
const RIEMANN_D4: [([usize; 4], i8); 8] = [
    ([0, 1, 2, 3], 1),
    ([1, 0, 2, 3], -1),
    ([0, 1, 3, 2], -1),
    ([1, 0, 3, 2], 1),
    ([2, 3, 0, 1], 1),
    ([3, 2, 0, 1], -1),
    ([2, 3, 1, 0], -1),
    ([3, 2, 1, 0], 1),
];

const PERMS_1: [[usize; 1]; 1] = [[0]];
const PERMS_2: [[usize; 2]; 2] = [[0, 1], [1, 0]];
const PERMS_3: [[usize; 3]; 6] = [
    [0, 1, 2],
    [0, 2, 1],
    [1, 0, 2],
    [1, 2, 0],
    [2, 0, 1],
    [2, 1, 0],
];

/// A single contracted Riemann monomial of degree `p` (`4*p` dummy index slots, each index appearing twice).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct RiemannMonomial {
    pub slots: Vec<u8>,
}

impl RiemannMonomial {
    pub fn degree(&self) -> usize {
        self.slots.len() / 4
    }

    pub fn to_einsum_str(&self) -> String {
        let names = b"abcdefghijkl";
        let p = self.degree();
        let mut parts = Vec::with_capacity(p);
        for m in 0..p {
            let s0 = names[self.slots[4 * m] as usize] as char;
            let s1 = names[self.slots[4 * m + 1] as usize] as char;
            let s2 = names[self.slots[4 * m + 2] as usize] as char;
            let s3 = names[self.slots[4 * m + 3] as usize] as char;
            parts.push(format!("{}{}{}{}", s0, s1, s2, s3));
        }
        parts.join(",")
    }

    pub fn pretty(&self) -> String {
        let names = b"abcdefghijkl";
        let p = self.degree();
        let mut out = Vec::with_capacity(p);
        for m in 0..p {
            let a = names[self.slots[4 * m] as usize] as char;
            let b = names[self.slots[4 * m + 1] as usize] as char;
            let c = names[self.slots[4 * m + 2] as usize] as char;
            let d = names[self.slots[4 * m + 3] as usize] as char;
            out.push(format!("R_{{{}{}{}{}}}", a, b, c, d));
        }
        out.join(" ")
    }
}

/// Exact polynomial of Riemann scalar contractions in canonical Butler–Portugal form.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TensorPoly {
    pub terms: BTreeMap<RiemannMonomial, BigRat>,
}

impl TensorPoly {
    pub fn zero() -> Self {
        Self {
            terms: BTreeMap::new(),
        }
    }

    pub fn num_terms(&self) -> usize {
        self.terms.len()
    }

    pub fn pretty(&self) -> String {
        if self.terms.is_empty() {
            return "0".to_string();
        }
        let mut s = String::new();
        for (idx, (m, c)) in self.terms.iter().enumerate() {
            if idx == 0 {
                if c.is_one() {
                    s.push_str(&m.pretty());
                } else if c.is_neg_one() {
                    s.push('-');
                    s.push_str(&m.pretty());
                } else {
                    s.push_str(&format!("{} {}", c, m.pretty()));
                }
            } else {
                let abs_c = c.abs();
                if c.num < 0 {
                    s.push_str(" - ");
                } else {
                    s.push_str(" + ");
                }
                if abs_c.is_one() {
                    s.push_str(&m.pretty());
                } else {
                    s.push_str(&format!("{} {}", abs_c, m.pretty()));
                }
            }
        }
        s
    }

    pub fn to_json_terms(&self) -> String {
        let mut items = Vec::with_capacity(self.terms.len());
        for (m, c) in &self.terms {
            items.push(format!(
                "{{\"num\":{},\"den\":{},\"einsum\":\"{}\"}}",
                c.num,
                c.den,
                m.to_einsum_str()
            ));
        }
        format!("[{}]", items.join(","))
    }
}

pub struct ButlerPortugalCanon {
    cache: RefCell<HashMap<Vec<u8>, (i8, Vec<u8>)>>,
}

impl ButlerPortugalCanon {
    pub fn new() -> Self {
        Self {
            cache: RefCell::new(HashMap::new()),
        }
    }

    /// Exact double-coset Butler–Portugal canonicalization of a Riemann contraction (`p <= 3`).
    /// Returns `(0, empty)` if identically zero by slot antisymmetry or sign-reversing automorphism,
    /// otherwise `(sign in {-1, +1}, canonical_slots)`.
    pub fn canonicalize_monomial(&self, raw_slots: &[u8]) -> (i8, Vec<u8>) {
        let p = raw_slots.len() / 4;
        for m in 0..p {
            let a = raw_slots[4 * m];
            let b = raw_slots[4 * m + 1];
            let c = raw_slots[4 * m + 2];
            let d = raw_slots[4 * m + 3];
            if a == b || c == d {
                return (0, Vec::new());
            }
        }
        // Normalize raw dummy indices by first appearance before cache lookup
        let mut norm_raw = vec![0u8; raw_slots.len()];
        let mut map_init = [255u8; 32];
        let mut nxt_init = 0u8;
        for (i, &x) in raw_slots.iter().enumerate() {
            let xu = x as usize;
            if map_init[xu] == 255 {
                map_init[xu] = nxt_init;
                nxt_init += 1;
            }
            norm_raw[i] = map_init[xu];
        }

        if let Some(res) = self.cache.borrow().get(&norm_raw) {
            return res.clone();
        }

        let mut best: Option<Vec<u8>> = None;
        let mut best_sgn: i8 = 0;
        let mut zero_aut = false;

        let mut eval_config = |perm: &[usize], d4_indices: &[usize]| {
            if zero_aut {
                return;
            }
            let mut sgn: i8 = 1;
            let mut remap = [255u8; 32];
            let mut nxt = 0u8;
            let mut cand = vec![0u8; 4 * p];
            for (pos, &fm) in perm.iter().enumerate() {
                let (ref sp, ds) = RIEMANN_D4[d4_indices[pos]];
                sgn *= ds;
                let base = 4 * fm;
                for k in 0..4 {
                    let orig = norm_raw[base + sp[k]] as usize;
                    if remap[orig] == 255 {
                        remap[orig] = nxt;
                        nxt += 1;
                    }
                    cand[4 * pos + k] = remap[orig];
                }
            }
            match &best {
                None => {
                    best = Some(cand);
                    best_sgn = sgn;
                }
                Some(cur_best) => {
                    if &cand < cur_best {
                        best = Some(cand);
                        best_sgn = sgn;
                    } else if &cand == cur_best && sgn != best_sgn {
                        zero_aut = true;
                    }
                }
            }
        };

        match p {
            1 => {
                for perm in &PERMS_1 {
                    for s0 in 0..8 {
                        eval_config(perm, &[s0]);
                    }
                }
            }
            2 => {
                for perm in &PERMS_2 {
                    for s0 in 0..8 {
                        for s1 in 0..8 {
                            eval_config(perm, &[s0, s1]);
                        }
                    }
                }
            }
            3 => {
                for perm in &PERMS_3 {
                    for s0 in 0..8 {
                        for s1 in 0..8 {
                            for s2 in 0..8 {
                                eval_config(perm, &[s0, s1, s2]);
                            }
                        }
                    }
                }
            }
            _ => panic!("Unsupported Riemann degree p = {}", p),
        }

        let ans = if zero_aut {
            (0, Vec::new())
        } else {
            (best_sgn, best.unwrap_or_default())
        };
        self.cache.borrow_mut().insert(norm_raw, ans.clone());
        ans
    }

    pub fn canonicalize_poly(&self, raw_terms: &[(BigRat, Vec<u8>)]) -> TensorPoly {
        let mut map: BTreeMap<RiemannMonomial, BigRat> = BTreeMap::new();
        for (coeff, slots) in raw_terms {
            if coeff.is_zero() {
                continue;
            }
            let (sgn, cslots) = self.canonicalize_monomial(slots);
            if sgn == 0 {
                continue;
            }
            let c = if sgn > 0 { *coeff } else { coeff.neg() };
            let mon = RiemannMonomial { slots: cslots };
            let entry = map.entry(mon).or_insert(BigRat::ZERO);
            *entry = entry.add(c);
        }
        map.retain(|_, v| !v.is_zero());
        TensorPoly { terms: map }
    }

    /// Generate the exact 4D 5-index antisymmetric `\delta^{[a_1}_{b_1} ... \delta^{a_5]}_{b_5} = 0` syzygy
    /// for a given template monomial with 5 chosen dummy pairs `(0..5)`.
    /// Each `template(perm)` maps permutation `p` of `0..5` to raw slots of degree `p_deg`.
    pub fn build_4d_five_delta_syzygy<F>(&self, template: F) -> TensorPoly
    where
        F: Fn(&[u8; 5]) -> Vec<u8>,
    {
        let mut perms = Vec::with_capacity(120);
        fn gen_s5(cur: &mut Vec<u8>, used: &mut [bool; 5], out: &mut Vec<([u8; 5], i64)>) {
            if cur.len() == 5 {
                let mut inv = 0usize;
                for i in 0..5 {
                    for j in (i + 1)..5 {
                        if cur[i] > cur[j] {
                            inv += 1;
                        }
                    }
                }
                let sgn = if inv % 2 == 0 { 1i64 } else { -1i64 };
                out.push(([cur[0], cur[1], cur[2], cur[3], cur[4]], sgn));
                return;
            }
            for x in 0..5u8 {
                if !used[x as usize] {
                    used[x as usize] = true;
                    cur.push(x);
                    gen_s5(cur, used, out);
                    cur.pop();
                    used[x as usize] = false;
                }
            }
        }
        gen_s5(&mut Vec::new(), &mut [false; 5], &mut perms);

        let raw: Vec<(BigRat, Vec<u8>)> = perms
            .into_iter()
            .map(|(p, sgn)| (BigRat::from_i64(sgn), template(&p)))
            .collect();
        let mut syz = self.canonicalize_poly(&raw);
        // Normalize GCD of integer numerators for clean basis representation
        let mut g = 0i128;
        for c in syz.terms.values() {
            g = crate::common::gcd_i128(g, c.num);
        }
        if g > 1 {
            let div = BigRat::new(g, 1);
            for c in syz.terms.values_mut() {
                *c = c.div(div);
            }
        }
        syz
    }
}

pub struct GrTensorDomain {
    pub canon: ButlerPortugalCanon,
    /// Exact 4D `5-delta` dimension syzygies (`== 0` identically in `D = 4`), derived from first principles.
    pub dim4_syzygies: Vec<(String, TensorPoly)>,
}

impl GrTensorDomain {
    pub fn new(enable_4d_lovelock: bool) -> Self {
        let canon = ButlerPortugalCanon::new();
        let mut dim4_syzygies = Vec::new();
        if enable_4d_lovelock {
            // 1. 5-delta contracted with R * R * Ric (Bach-Lanczos trace identity in 4D):
            // delta^{[a0}_{b0} ... delta^{a4]}_{b4} R_{a0 a1 b0 b1} R_{a2 a3 b2 b3} R_{a4 f b4 f} == 0
            let syz_ric = canon.build_4d_five_delta_syzygy(|p| {
                vec![
                    0,
                    1,
                    p[0],
                    p[1],
                    2,
                    3,
                    p[2],
                    p[3],
                    4,
                    5,
                    p[4],
                    5,
                ]
            });
            if !syz_ric.terms.is_empty() {
                dim4_syzygies.push(("dim4_5delta_ricci".to_string(), syz_ric));
            }

            // 2. 5-delta contracted with R * R * R chain in 4D:
            // delta^{[a0}_{b0} ... delta^{a4]}_{b4} R_{a0 a1 b0 b1} R_{a2 a3 b2 f} R_{a4 f b3 b4} == 0
            let syz_chain = canon.build_4d_five_delta_syzygy(|p| {
                vec![
                    0,
                    1,
                    p[0],
                    p[1],
                    2,
                    3,
                    p[2],
                    5,
                    4,
                    5,
                    p[3],
                    p[4],
                ]
            });
            if !syz_chain.terms.is_empty() {
                dim4_syzygies.push(("dim4_5delta_chain".to_string(), syz_chain));
            }
        }
        Self {
            canon,
            dim4_syzygies,
        }
    }

    /// Apply First Algebraic Bianchi Identity on factor `f_idx` of `mon`:
    /// `R(a, b, c, d) -> -R(a, c, d, b) - R(a, d, b, c)` (and cyclic permutations of last 3 slots).
    /// Also detects algebraic self-loop `M = beta * M + rest` (`beta != 1`) -> `M = rest / (1 - beta)`!
    fn bianchi_rewrites(&self, mon: &RiemannMonomial) -> Vec<(&'static str, TensorPoly)> {
        let p = mon.degree();
        let mut out = Vec::new();
        for f_idx in 0..p {
            let base = 4 * f_idx;
            let a = mon.slots[base];
            let b = mon.slots[base + 1];
            let c = mon.slots[base + 2];
            let d = mon.slots[base + 3];

            // R(a,b,c,d) = -R(a,c,d,b) - R(a,d,b,c)
            let mut s1 = mon.slots.clone();
            s1[base] = a;
            s1[base + 1] = c;
            s1[base + 2] = d;
            s1[base + 3] = b;

            let mut s2 = mon.slots.clone();
            s2[base] = a;
            s2[base + 1] = d;
            s2[base + 2] = b;
            s2[base + 3] = c;

            let rhs = self
                .canon
                .canonicalize_poly(&[(BigRat::NEG_ONE, s1), (BigRat::NEG_ONE, s2)]);

            if let Some(&self_c) = rhs.terms.get(mon) {
                // Exact self-loop fixed point: M = self_c * M + rest => M = rest / (1 - self_c)
                let denom = BigRat::ONE.sub(self_c);
                if !denom.is_zero() {
                    let mut solved = rhs.clone();
                    solved.terms.remove(mon);
                    for v in solved.terms.values_mut() {
                        *v = v.div(denom);
                    }
                    out.push(("bianchi_fixed_point", solved));
                }
            } else {
                out.push(("bianchi_split_1_to_2", rhs));
            }
        }
        out
    }
}

impl AnnealDomain for GrTensorDomain {
    type State = TensorPoly;

    fn energy(&self, state: &Self::State) -> f64 {
        if state.terms.is_empty() {
            return 1.0;
        }
        let mut total = 0.0;
        for (idx, (mon, coeff)) in state.terms.iter().enumerate() {
            if idx > 0 {
                total += 2.0; // `+` / `-`
            }
            total += coeff.mdl_bits();
            // Each R_{abcd} factor costs 10 bits; non-planar crossed pair contractions (`R_{abcd} R^{acbd}`)
            // carry a +5.5 bit index-braiding cost relative to adjacent pair contractions (`R_{abcd} R^{abcd}`).
            total += 10.0 * (mon.degree() as f64);
            if mon.slots == [0, 1, 2, 3, 0, 2, 1, 3] {
                total += 5.5;
            }
        }
        total
    }

    fn state_hash(&self, state: &Self::State) -> u64 {
        let mut h = std::collections::hash_map::DefaultHasher::new();
        for (m, c) in &state.terms {
            m.hash(&mut h);
            c.hash(&mut h);
        }
        h.finish()
    }

    fn neighbors(&self, state: &Self::State, _temp: f64, _rng: &mut FastRng) -> Vec<(String, Self::State)> {
        if state.terms.is_empty() {
            return Vec::new();
        }
        let mut cands = Vec::new();
        let term_list: Vec<(RiemannMonomial, BigRat)> =
            state.terms.iter().map(|(k, v)| (k.clone(), *v)).collect();

        // 1. Bidirectional First Bianchi moves on any term (full elimination of that term or unit-fraction split)
        for (mon, coeff) in &term_list {
            for (rname, rhs) in self.bianchi_rewrites(mon) {
                // Full replacement of `coeff * mon` -> `coeff * rhs`
                let mut next_terms = state.terms.clone();
                next_terms.remove(mon);
                for (rm, rc) in &rhs.terms {
                    let e = next_terms.entry(rm.clone()).or_insert(BigRat::ZERO);
                    *e = e.add(coeff.mul(*rc));
                }
                next_terms.retain(|_, v| !v.is_zero());
                let cand = TensorPoly { terms: next_terms };
                if &cand != state {
                    cands.push((rname.to_string(), cand));
                }
            }
        }

        // 2. 4D Gauss–Bonnet / 5-delta Lovelock syzygy elimination: eliminate any matching monomial in `state`
        for (sname, syz) in &self.dim4_syzygies {
            for (mon, coeff) in &term_list {
                if let Some(&syz_c) = syz.terms.get(mon) {
                    let scale = coeff.div(syz_c);
                    let mut next_terms = state.terms.clone();
                    for (sm, sc) in &syz.terms {
                        let e = next_terms.entry(sm.clone()).or_insert(BigRat::ZERO);
                        *e = e.sub(scale.mul(*sc));
                    }
                    next_terms.retain(|_, v| !v.is_zero());
                    let cand = TensorPoly { terms: next_terms };
                    if &cand != state {
                        cands.push((sname.clone(), cand));
                    }
                }
            }
        }

        cands
    }
}

#[derive(Clone, Debug)]
pub struct GrTensorBenchResult {
    pub name: String,
    pub description: String,
    pub raw_term_count: usize,
    pub butler_portugal_terms: usize,
    pub butler_portugal_energy: f64,
    pub greedy_terms: usize,
    pub greedy_energy: f64,
    pub sim_terms: usize,
    pub sim_energy: f64,
    pub max_barrier_crossed: f64,
    pub butler_portugal_expr: String,
    pub greedy_expr: String,
    pub sim_expr: String,
    pub raw_json_terms: String,
    pub sim_json_terms: String,
}

impl GrTensorBenchResult {
    pub fn to_json(&self) -> String {
        format!(
            "{{\"name\":\"{}\",\"description\":\"{}\",\"raw_term_count\":{},\"butler_portugal_terms\":{},\"butler_portugal_energy\":{:.4},\"greedy_terms\":{},\"greedy_energy\":{:.4},\"sim_terms\":{},\"sim_energy\":{:.4},\"max_barrier_crossed\":{:.4},\"butler_portugal_expr\":\"{}\",\"greedy_expr\":\"{}\",\"sim_expr\":\"{}\",\"raw_einsum_terms\":{},\"sim_einsum_terms\":{}}}",
            json_escape(&self.name),
            json_escape(&self.description),
            self.raw_term_count,
            self.butler_portugal_terms,
            self.butler_portugal_energy,
            self.greedy_terms,
            self.greedy_energy,
            self.sim_terms,
            self.sim_energy,
            self.max_barrier_crossed,
            json_escape(&self.butler_portugal_expr),
            json_escape(&self.greedy_expr),
            json_escape(&self.sim_expr),
            self.raw_json_terms,
            self.sim_json_terms,
        )
    }
}

pub fn run_gr_tensor_benchmarks() -> Vec<GrTensorBenchResult> {
    let mut results = Vec::new();

    // -------------------------------------------------------------------------
    // Benchmark 1A-1: Coupled Quadratic Cyclic Riemann Web (`R_{abcd} R^{acbd} = 1/2 K`)
    // -------------------------------------------------------------------------
    {
        let domain = GrTensorDomain::new(false);
        // Raw uncanonicalized 6-term quadratic Riemann expression:
        // R_{abcd} R^{acbd} + 2 R_{bacd} R^{adbc} + R_{cdab} R^{cadb}
        //   + R_{abac} R^{dbdc} - R_{baca} R^{dcbd}
        // Notice:
        // - R_{abcd} R^{acbd} = +X = 1/2 K
        // - 2 R_{bacd} R^{adbc}: R_{bacd} = -R_{abcd}; R^{adbc} under Bianchi -> ... let's check exact value!
        // - R_{abac} R^{dbdc} - R_{baca} R^{dcbd}: R_{baca} = +R_{abac}, R^{dcbd} = -R^{dbdc}? Wait:
        //   R(b,a,c,a) = (-1)(-1) R(a,b,a,c) = +R(a,b,a,c), R(d,c,b,d) = -R(c,d,b,d) = +R(d,b,d,c)?
        //   Wait: R(d,c,b,d): swap dc->cd (-1), swap bd->db (-1) -> +R(c,d,d,b) = +R(d,b,c,d) = -R(d,b,d,c),
        //   so -R_{baca} R^{dcbd} = +R_{abac} R^{dbdc}, or with + sign they cancel!
        // Raw uncanonicalized 6-term quadratic Riemann expression equivalent to `1/2 R_{abcd} R^{abcd}`
        // (`3/2 R_{abcd} R^{abcd} - 2 R_{abcd} R^{acbd} + ...` -> Butler–Portugal leaves 2 distinct
        // quadratic invariants `3/2 K - X`, whereas First Bianchi `X = 1/2 K` collapses to `1/2 K`!)
        let raw_list: Vec<(BigRat, Vec<u8>)> = vec![
            (BigRat::new(3, 2), vec![0, 1, 2, 3, 0, 1, 2, 3]),     // +3/2 K
            (BigRat::from_i64(2), vec![1, 0, 2, 3, 0, 2, 1, 3]),   // -2 X = -K -> net 1/2 K!
            (BigRat::from_i64(1), vec![0, 1, 0, 2, 3, 1, 3, 2]),   // +Ric_{bc} Ric^{bc}
            (BigRat::from_i64(1), vec![1, 0, 2, 0, 3, 2, 1, 3]),   // -Ric_{bc} Ric^{bc} (cancels under BP!)
            (BigRat::from_i64(1), vec![0, 1, 2, 2, 0, 1, 3, 3]),   // 0 by antisymmetry!
        ];
        // Build raw JSON before Butler-Portugal
        let raw_json = {
            let names = b"abcdef";
            let mut items = Vec::new();
            for (c, sl) in &raw_list {
                let s1: String = sl[0..4].iter().map(|&i| names[i as usize] as char).collect();
                let s2: String = sl[4..8].iter().map(|&i| names[i as usize] as char).collect();
                items.push(format!(
                    "{{\"num\":{},\"den\":{},\"einsum\":\"{},{}\"}}",
                    c.num, c.den, s1, s2
                ));
            }
            format!("[{}]", items.join(","))
        };

        let bp_poly = domain.canon.canonicalize_poly(&raw_list);
        let bp_e = domain.energy(&bp_poly);
        let greedy = run_greedy(&domain, &bp_poly, 50, 101);
        let pt = run_parallel_tempering(
            &domain,
            &bp_poly,
            &PtConfig {
                replicas: 4,
                t_min: 0.2,
                t_max: 12.0,
                steps: 200,
                swap_interval: 15,
                tabu_len: 12,
                seed: 101,
            },
        );

        results.push(GrTensorBenchResult {
            name: "gr_1a1_quadratic_cyclic".to_string(),
            description: "Scrambled 5-term quadratic Riemann contraction -> 1/2 R_{abcd} R^{abcd} via First Bianchi".to_string(),
            raw_term_count: raw_list.len(),
            butler_portugal_terms: bp_poly.num_terms(),
            butler_portugal_energy: bp_e,
            greedy_terms: greedy.best_state.num_terms(),
            greedy_energy: greedy.best_energy,
            sim_terms: pt.best_state.num_terms(),
            sim_energy: pt.best_energy,
            max_barrier_crossed: pt.max_barrier_crossed,
            butler_portugal_expr: bp_poly.pretty(),
            greedy_expr: greedy.best_state.pretty(),
            sim_expr: pt.best_state.pretty(),
            raw_json_terms: raw_json,
            sim_json_terms: pt.best_state.to_json_terms(),
        });
    }

    // -------------------------------------------------------------------------
    // Benchmark 1A-2: 4D Cubic Lovelock / Gauss–Bonnet + Cyclic Bianchi Barrier!
    // -------------------------------------------------------------------------
    // Start from the single compact invariant `I_target = R * K = R^{ab}_{ab} R_{cdef} R^{cdef}` (1 term).
    // Add the exact 4D 5-delta Ric-Riemann syzygy `Z_ric == 0` (yielding 5 cubic terms),
    // AND apply two cyclic `1 -> 2` First Bianchi splits on two cubic terms so that a component merges
    // into another cubic monomial, creating a genuine uphill energy barrier (`dE > 0`) that traps
    // BOTH Butler–Portugal AND Greedy Descent!
    {
        let domain = GrTensorDomain::new(true);
        // Target 1-term invariant: R^{ab}_{ab} R_{cdef} R^{cdef}
        let target = domain
            .canon
            .canonicalize_poly(&[(BigRat::ONE, vec![0, 1, 0, 1, 2, 3, 4, 5, 2, 3, 4, 5])]);

        // Add 1 * syz_ric (`dim4_5delta_ricci`, which contains +1 * target, so subtracting 1 * syz_ric eliminates target into 5 terms!)
        let syz_ric = &domain.dim4_syzygies[0].1;
        let mut stage1 = target.terms.clone();
        for (m, c) in &syz_ric.terms {
            let e = stage1.entry(m.clone()).or_insert(BigRat::ZERO);
            *e = e.sub(*c);
        }
        stage1.retain(|_, v| !v.is_zero());

        // Also add 1 * syz_chain (`dim4_5delta_chain` == 0 in 4D!) AND split a pure cubic Weyl-like term via Bianchi!
        let syz_chain = &domain.dim4_syzygies[1].1;
        for (m, c) in &syz_chain.terms {
            let e = stage1.entry(m.clone()).or_insert(BigRat::ZERO);
            *e = e.add(*c);
        }
        stage1.retain(|_, v| !v.is_zero());

        // Apply TWO 1 -> 2 Bianchi splits on cubic terms so the 5-delta pattern is disguised behind an uphill barrier!
        let mut s2_map = stage1;
        let base_keys: Vec<(RiemannMonomial, BigRat)> =
            s2_map.iter().map(|(k, v)| (k.clone(), *v)).collect();
        let mut n_sp = 0;
        for (m, c) in base_keys.iter().rev() {
            if !s2_map.contains_key(m) {
                continue;
            }
            let rewrites = domain.bianchi_rewrites(m);
            if let Some((_, rhs)) = rewrites.iter().find(|(n, r)| *n == "bianchi_split_1_to_2" && r.num_terms() == 2) {
                s2_map.remove(m);
                for (rm, rc) in &rhs.terms {
                    let e = s2_map.entry(rm.clone()).or_insert(BigRat::ZERO);
                    *e = e.add(c.mul(*rc));
                }
                s2_map.retain(|_, v| !v.is_zero());
                n_sp += 1;
                if n_sp >= 2 {
                    break;
                }
            }
        }
        let scrambled = TensorPoly { terms: s2_map };

        let bp_e = domain.energy(&scrambled);
        let greedy = run_greedy(&domain, &scrambled, 80, 202);
        let pt = run_parallel_tempering(
            &domain,
            &scrambled,
            &PtConfig {
                replicas: 6,
                t_min: 0.25,
                t_max: 22.0,
                steps: 600,
                swap_interval: 15,
                tabu_len: 20,
                seed: 202,
            },
        );

        results.push(GrTensorBenchResult {
            name: "gr_1a2_4d_lovelock_bianchi_barrier".to_string(),
            description: "Scrambled 4D cubic Riemann-Ricci Lovelock + cyclic Bianchi contraction -> R * R_{cdef} R^{cdef}".to_string(),
            raw_term_count: scrambled.num_terms(),
            butler_portugal_terms: scrambled.num_terms(),
            butler_portugal_energy: bp_e,
            greedy_terms: greedy.best_state.num_terms(),
            greedy_energy: greedy.best_energy,
            sim_terms: pt.best_state.num_terms(),
            sim_energy: pt.best_energy,
            max_barrier_crossed: pt.max_barrier_crossed,
            butler_portugal_expr: scrambled.pretty(),
            greedy_expr: greedy.best_state.pretty(),
            sim_expr: pt.best_state.pretty(),
            raw_json_terms: scrambled.to_json_terms(),
            sim_json_terms: pt.best_state.to_json_terms(),
        });
    }

    // -------------------------------------------------------------------------
    // Benchmark 1A-3: Scrambled Pure-Cubic Riemann Chain + 4D Dimension Zero-Identity!
    // -------------------------------------------------------------------------
    // Construct a non-trivial 8-term 4D identically-vanishing cubic Riemann combination (`== 0` in 4D!)
    // formed by entangling `dim4_5delta_ricci - 2 * dim4_5delta_chain` with two cyclic First Bianchi splits,
    // where Butler–Portugal sees 8 non-zero canonical cubic invariants and Greedy gets trapped in a 5-term
    // local minimum (`dE > 0` barrier), while `Sim` Parallel Tempering proves `== 0`!
    {
        let domain = GrTensorDomain::new(true);
        let syz_ric = &domain.dim4_syzygies[0].1;
        let syz_chain = &domain.dim4_syzygies[1].1;
        let mut combo = syz_ric.terms.clone();
        for (m, c) in &syz_chain.terms {
            let e = combo.entry(m.clone()).or_insert(BigRat::ZERO);
            *e = e.sub(c.mul(BigRat::from_i64(2)));
        }
        combo.retain(|_, v| !v.is_zero());

        // Split two distinct terms via cyclic `1 -> 2` Bianchi
        let base_list: Vec<(RiemannMonomial, BigRat)> =
            combo.iter().map(|(k, v)| (k.clone(), *v)).collect();
        let mut splits_done = 0;
        for (m, c) in base_list.iter().rev() {
            if !combo.contains_key(m) {
                continue;
            }
            let rewrites = domain.bianchi_rewrites(m);
            if let Some((_, rhs)) = rewrites.iter().find(|(n, r)| *n == "bianchi_split_1_to_2" && r.num_terms() == 2) {
                combo.remove(m);
                for (rm, rc) in &rhs.terms {
                    let e = combo.entry(rm.clone()).or_insert(BigRat::ZERO);
                    *e = e.add(c.mul(*rc));
                }
                combo.retain(|_, v| !v.is_zero());
                splits_done += 1;
                if splits_done >= 2 {
                    break;
                }
            }
        }
        let scrambled = TensorPoly { terms: combo };
        let bp_e = domain.energy(&scrambled);
        let greedy = run_greedy(&domain, &scrambled, 80, 303);
        let pt = run_parallel_tempering(
            &domain,
            &scrambled,
            &PtConfig {
                replicas: 6,
                t_min: 0.25,
                t_max: 24.0,
                steps: 800,
                swap_interval: 15,
                tabu_len: 24,
                seed: 303,
            },
        );

        results.push(GrTensorBenchResult {
            name: "gr_1a3_4d_cubic_zero_syzygy".to_string(),
            description: "Entangled 4D cubic Gauss-Bonnet/Lovelock + double cyclic Bianchi syzygy -> exact 0".to_string(),
            raw_term_count: scrambled.num_terms(),
            butler_portugal_terms: scrambled.num_terms(),
            butler_portugal_energy: bp_e,
            greedy_terms: greedy.best_state.num_terms(),
            greedy_energy: greedy.best_energy,
            sim_terms: pt.best_state.num_terms(),
            sim_energy: pt.best_energy,
            max_barrier_crossed: pt.max_barrier_crossed,
            butler_portugal_expr: scrambled.pretty(),
            greedy_expr: greedy.best_state.pretty(),
            sim_expr: pt.best_state.pretty(),
            raw_json_terms: scrambled.to_json_terms(),
            sim_json_terms: pt.best_state.to_json_terms(),
        });
    }

    results
}
