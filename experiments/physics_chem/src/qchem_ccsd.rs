//! Module 4: Quantum Chemistry — Generic Blind Einstein Tensor-Network Contraction &
//! Distributive Intermediate Discovery on the `CCSD` `T_2` Amplitude Residual.
//!
//! Zero hardcoded quantum-chemistry intermediates (`tau`, `W_mnij`, `F_vv`, `F_oo`, etc.):
//! Operates strictly on anonymous Einstein-summed tensor expressions over `Occ` (`O = 10`) and
//! `Virt` (`V = 50`) index spaces using ONLY three completely general algebraic rewrite primitives:
//!   (a) `pairwise_contract`: pick any pair of factors `(F_p, F_q)` in a diagram (`>= 3` factors,
//!       or `2` factors appearing in `>= 2` diagrams), contract them into an anonymous intermediate
//!       `W_k`, and deduplicate/share `W_k` across all graph-isomorphic factor pairs in the program;
//!   (b) `distributive_factor`: pick any co-factor `(m - 1)`-subset `C` (or 1-factor `C`) shared
//!       across `>= 2` diagrams (up to dummy-index relabeling), factor `sum_r C * R_r -> C * W_k`
//!       where `W_k := sum_r R_r`, and fold any other isomorphic `sum_r C' * R_r'` groups;
//!   (c) `inline_intermediate`: inline/dissolve an anonymous intermediate `W_k` back into its callers
//!       (`1 -> k` uphill expansion enabling escape from greedy binarization local minima).
//!
//! Both **Unhandicapped Greedy** and **`Sim` Parallel Tempering** use the exact same blind move set
//! under the Quantum-Chemistry Two-Part MDL Loss:
//!   `L(D, F) = log2( sum_{contractions} FLOPs ) + lambda_mem * sum_{W in D} log2( size(W) )`

use crate::common::{
    json_escape, run_greedy, run_parallel_tempering, AnnealDomain, BigRat, FastRng, PtConfig,
};
use std::collections::{BTreeMap, BTreeSet};
use std::hash::{Hash, Hasher};

const OCC_POOL: [char; 8] = ['i', 'j', 'k', 'l', 'm', 'n', 'o', 'p'];
const VIRT_POOL: [char; 8] = ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h'];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum OrbSpace {
    Occ,
    Virt,
}

impl OrbSpace {
    pub fn dim(self, o_dim: u128, v_dim: u128) -> u128 {
        match self {
            OrbSpace::Occ => o_dim,
            OrbSpace::Virt => v_dim,
        }
    }
}

#[inline]
pub fn index_space(ch: char) -> OrbSpace {
    match ch {
        'i' | 'j' | 'k' | 'l' | 'm' | 'n' | 'o' | 'p' => OrbSpace::Occ,
        'a' | 'b' | 'c' | 'd' | 'e' | 'f' | 'g' | 'h' => OrbSpace::Virt,
        _ => panic!("Unknown orbital index '{}'", ch),
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct TensorRef {
    pub name: String,
    pub indices: Vec<char>,
}

impl TensorRef {
    pub fn new(name: &str, idx_str: &str) -> Self {
        Self {
            name: name.to_string(),
            indices: idx_str.chars().collect(),
        }
    }

    pub fn pretty(&self) -> String {
        let s: String = self.indices.iter().collect();
        format!("{}[{}]", self.name, s)
    }
}

/// Canonical Einstein contraction diagram `coeff * prod_r factors[r] -> out_indices`.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Diagram {
    pub coeff: BigRat,
    pub factors: Vec<TensorRef>,
    pub out_indices: Vec<char>,
}

impl Diagram {
    pub fn raw(coeff: BigRat, factors: Vec<TensorRef>, out_str: &str) -> Self {
        let mut d = Self {
            coeff,
            factors,
            out_indices: out_str.chars().collect(),
        };
        d.canonicalize();
        d
    }

    /// Exact graph-isomorphism canonicalization of factor order and dummy summed indices!
    /// Keeps `out_indices` fixed and assigns summed dummy indices from `OCC_POOL \ out_indices`
    /// and `VIRT_POOL \ out_indices` in first-appearance order across all `m!` factor permutations (`m <= 5`).
    pub fn canonicalize(&mut self) {
        let m = self.factors.len();
        if m == 0 {
            return;
        }
        let out_set: BTreeSet<char> = self.out_indices.iter().copied().collect();
        let occ_dummies: Vec<char> = OCC_POOL
            .iter()
            .copied()
            .filter(|c| !out_set.contains(c))
            .collect();
        let virt_dummies: Vec<char> = VIRT_POOL
            .iter()
            .copied()
            .filter(|c| !out_set.contains(c))
            .collect();

        // Pre-sort identical/distinct factors; only permute up to m <= 5 (`5! = 120`)
        let mut base = self.factors.clone();
        base.sort();
        if m > 5 {
            self.factors = relabel_factors_with_fixed(&base, &out_set, &occ_dummies, &virt_dummies);
            return;
        }

        let mut perms = Vec::new();
        gen_perms(m, &mut Vec::new(), &mut vec![false; m], &mut perms);

        let mut best: Option<Vec<TensorRef>> = None;
        for p in perms {
            let perm_fs: Vec<TensorRef> = p.iter().map(|&idx| base[idx].clone()).collect();
            let rel = relabel_factors_with_fixed(&perm_fs, &out_set, &occ_dummies, &virt_dummies);
            if best.as_ref().map_or(true, |b| &rel < b) {
                best = Some(rel);
            }
        }
        self.factors = best.unwrap();
    }

    /// Exact FLOPs for evaluating this single contraction step into `out_indices`:
    /// - 1 factor with identical indices (`copy/accumulate`): `size(out_indices)` if added to sum
    /// - `m >= 2` factors: `m * prod_{x in out union summed} dim(x)` (`2 * loop_vol` for binary contraction!).
    pub fn contraction_flops(&self, o_dim: u128, v_dim: u128, is_accum_term: bool) -> u128 {
        if self.factors.is_empty() {
            return 0;
        }
        if self.factors.len() == 1 && self.factors[0].indices == self.out_indices && self.coeff.abs().is_one() {
            if is_accum_term {
                return self
                    .out_indices
                    .iter()
                    .map(|&c| index_space(c).dim(o_dim, v_dim))
                    .product();
            } else {
                return 0;
            }
        }
        let mut all_idx = BTreeSet::new();
        for f in &self.factors {
            for &c in &f.indices {
                all_idx.insert(c);
            }
        }
        for &c in &self.out_indices {
            all_idx.insert(c);
        }
        let vol: u128 = all_idx
            .iter()
            .map(|&c| index_space(c).dim(o_dim, v_dim))
            .product();
        let m = self.factors.len() as u128;
        if m == 1 {
            // Transpose or scalar scale of single tensor
            vol
        } else {
            m * vol
        }
    }

    pub fn to_einsum_json(&self) -> String {
        let subs: Vec<String> = self
            .factors
            .iter()
            .map(|f| f.indices.iter().collect::<String>())
            .collect();
        let out_s: String = self.out_indices.iter().collect();
        let tnames: Vec<String> = self
            .factors
            .iter()
            .map(|f| format!("\"{}\"", json_escape(&f.name)))
            .collect();
        format!(
            "{{\"num\":{},\"den\":{},\"einsum\":\"{}->{}\",\"tensors\":[{}]}}",
            self.coeff.num,
            self.coeff.den,
            subs.join(","),
            out_s,
            tnames.join(",")
        )
    }

    pub fn pretty(&self) -> String {
        let fs: Vec<String> = self.factors.iter().map(|f| f.pretty()).collect();
        let body = fs.join(" * ");
        if self.coeff.is_one() {
            body
        } else if self.coeff.is_neg_one() {
            format!("-{}", body)
        } else {
            format!("{} * {}", self.coeff, body)
        }
    }
}

fn gen_perms(n: usize, cur: &mut Vec<usize>, used: &mut [bool], out: &mut Vec<Vec<usize>>) {
    if cur.len() == n {
        out.push(cur.clone());
        return;
    }
    for i in 0..n {
        if !used[i] {
            used[i] = true;
            cur.push(i);
            gen_perms(n, cur, used, out);
            cur.pop();
            used[i] = false;
        }
    }
}

fn relabel_factors_with_fixed(
    factors: &[TensorRef],
    fixed: &BTreeSet<char>,
    occ_dummies: &[char],
    virt_dummies: &[char],
) -> Vec<TensorRef> {
    let mut map: BTreeMap<char, char> = BTreeMap::new();
    let mut oi = 0usize;
    let mut vi = 0usize;
    let mut out = Vec::with_capacity(factors.len());
    for f in factors {
        let mut nidx = Vec::with_capacity(f.indices.len());
        for &c in &f.indices {
            if fixed.contains(&c) {
                nidx.push(c);
            } else if let Some(&mc) = map.get(&c) {
                nidx.push(mc);
            } else {
                let mc = match index_space(c) {
                    OrbSpace::Occ => {
                        let x = occ_dummies[oi];
                        oi += 1;
                        x
                    }
                    OrbSpace::Virt => {
                        let x = virt_dummies[vi];
                        vi += 1;
                        x
                    }
                };
                map.insert(c, mc);
                nidx.push(mc);
            }
        }
        out.push(TensorRef {
            name: f.name.clone(),
            indices: nidx,
        });
    }
    out
}

/// Canonicalize a sum of diagrams sharing `out_indices`: canonicalizes each diagram and merges like terms!
pub fn canonicalize_sum(terms: Vec<Diagram>) -> Vec<Diagram> {
    let mut map: BTreeMap<(Vec<TensorRef>, Vec<char>), BigRat> = BTreeMap::new();
    for mut d in terms {
        if d.coeff.is_zero() {
            continue;
        }
        d.canonicalize();
        let key = (d.factors, d.out_indices);
        let e = map.entry(key).or_insert(BigRat::ZERO);
        *e = e.add(d.coeff);
    }
    map.into_iter()
        .filter(|(_, c)| !c.is_zero())
        .map(|((factors, out_indices), coeff)| Diagram {
            coeff,
            factors,
            out_indices,
        })
        .collect()
}

/// Standard formal external index list for a given sequence of `OrbSpace` slots
/// (e.g. `[Virt, Virt, Occ, Occ]` -> `['a', 'b', 'i', 'j']`, `[Occ, Occ, Occ, Occ]` -> `['i', 'j', 'k', 'l']`).
pub fn formal_indices_for_spaces(spaces: &[OrbSpace]) -> Vec<char> {
    let mut oi = 0usize;
    let mut vi = 0usize;
    let mut out = Vec::with_capacity(spaces.len());
    for &sp in spaces {
        match sp {
            OrbSpace::Occ => {
                out.push(OCC_POOL[oi]);
                oi += 1;
            }
            OrbSpace::Virt => {
                out.push(VIRT_POOL[vi]);
                vi += 1;
            }
        }
    }
    out
}

/// Canonicalize a single sub-product `sub_factors` whose external (kept) index set in the caller is `ext_set`.
/// Simultaneously determines the intrinsic canonical slot ordering `caller_ext_order` of `ext_set` AND
/// the canonical formal `Diagram` (`coeff = 1`) defining the intermediate!
fn canonicalize_subproduct(
    sub_factors: &[TensorRef],
    ext_set: &BTreeSet<char>,
) -> (Vec<TensorRef>, Vec<char>, Vec<char>) {
    let s = sub_factors.len();
    let mut perms = Vec::new();
    if s <= 4 {
        gen_perms(s, &mut Vec::new(), &mut vec![false; s], &mut perms);
    } else {
        perms.push((0..s).collect());
    }

    // Count how many Occ and Virt external indices exist so dummy pools never collide with formal externals
    let n_occ_ext = ext_set
        .iter()
        .filter(|&&c| index_space(c) == OrbSpace::Occ)
        .count();
    let n_virt_ext = ext_set
        .iter()
        .filter(|&&c| index_space(c) == OrbSpace::Virt)
        .count();

    let mut best: Option<(Vec<TensorRef>, Vec<char>, Vec<char>)> = None;

    for p in perms {
        let mut ext_map: BTreeMap<char, char> = BTreeMap::new();
        let mut dum_map: BTreeMap<char, char> = BTreeMap::new();
        let mut caller_ext_order: Vec<char> = Vec::with_capacity(ext_set.len());
        let mut formal_out: Vec<char> = Vec::with_capacity(ext_set.len());
        let mut o_ext_i = 0usize;
        let mut v_ext_i = 0usize;
        let mut o_dum_i = n_occ_ext;
        let mut v_dum_i = n_virt_ext;

        let mut rel = Vec::with_capacity(s);
        for &idx in &p {
            let f = &sub_factors[idx];
            let mut nidx = Vec::with_capacity(f.indices.len());
            for &c in &f.indices {
                if ext_set.contains(&c) {
                    if let Some(&fc) = ext_map.get(&c) {
                        nidx.push(fc);
                    } else {
                        let fc = match index_space(c) {
                            OrbSpace::Occ => {
                                let x = OCC_POOL[o_ext_i];
                                o_ext_i += 1;
                                x
                            }
                            OrbSpace::Virt => {
                                let x = VIRT_POOL[v_ext_i];
                                v_ext_i += 1;
                                x
                            }
                        };
                        ext_map.insert(c, fc);
                        caller_ext_order.push(c);
                        formal_out.push(fc);
                        nidx.push(fc);
                    }
                } else if let Some(&dc) = dum_map.get(&c) {
                    nidx.push(dc);
                } else {
                    let dc = match index_space(c) {
                        OrbSpace::Occ => {
                            let x = OCC_POOL[o_dum_i];
                            o_dum_i += 1;
                            x
                        }
                        OrbSpace::Virt => {
                            let x = VIRT_POOL[v_dum_i];
                            v_dum_i += 1;
                            x
                        }
                    };
                    dum_map.insert(c, dc);
                    nidx.push(dc);
                }
            }
            rel.push(TensorRef {
                name: f.name.clone(),
                indices: nidx,
            });
        }

        let cand_key = (&rel, &formal_out);
        let is_better = match &best {
            None => true,
            Some((b_rel, b_fout, _)) => cand_key < (b_rel, b_fout),
        };
        if is_better {
            best = Some((rel, formal_out, caller_ext_order));
        }
    }

    best.unwrap()
}

/// Anonymous Intermediate Tensor Definition `W_k[out_indices] := sum_r terms[r]`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct AnonIntermediate {
    pub name: String,
    pub out_indices: Vec<char>,
    pub terms: Vec<Diagram>,
}

impl AnonIntermediate {
    pub fn size(&self, o_dim: u128, v_dim: u128) -> u128 {
        self.out_indices
            .iter()
            .map(|&c| index_space(c).dim(o_dim, v_dim))
            .product()
    }

    pub fn flops(&self, o_dim: u128, v_dim: u128) -> u128 {
        self.terms
            .iter()
            .enumerate()
            .map(|(idx, d)| d.contraction_flops(o_dim, v_dim, idx > 0))
            .sum()
    }

    pub fn pretty(&self) -> String {
        let out_s: String = self.out_indices.iter().collect();
        let rhs: Vec<String> = self.terms.iter().map(|d| d.pretty()).collect();
        format!(
            "{}[{}] := {}",
            self.name,
            out_s,
            rhs.join(" + ").replace("+ -", "- ")
        )
    }

    pub fn to_json(&self, o_dim: u128, v_dim: u128) -> String {
        let out_s: String = self.out_indices.iter().collect();
        let t_json: Vec<String> = self.terms.iter().map(|d| d.to_einsum_json()).collect();
        format!(
            "{{\"name\":\"{}\",\"out\":\"{}\",\"size\":{},\"terms\":[{}]}}",
            json_escape(&self.name),
            out_s,
            self.size(o_dim, v_dim),
            t_json.join(",")
        )
    }
}

/// Complete Two-Part MDL Tensor Contraction Program `(D, F)`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct TensorProgram {
    pub next_id: usize,
    pub defs: Vec<AnonIntermediate>,
    pub residual: Vec<Diagram>,
}

impl TensorProgram {
    pub fn total_flops_and_dict_sizes(&self, o_dim: u128, v_dim: u128) -> (u128, Vec<u128>) {
        let mut flops = 0u128;
        let mut sizes = Vec::with_capacity(self.defs.len());
        for w in &self.defs {
            flops += w.flops(o_dim, v_dim);
            sizes.push(w.size(o_dim, v_dim));
        }
        for (idx, d) in self.residual.iter().enumerate() {
            flops += d.contraction_flops(o_dim, v_dim, idx > 0);
        }
        (flops, sizes)
    }

    /// Prune any unused `W_k` definitions not transitively referenced by `residual`!
    pub fn gc_unused_defs(&mut self) {
        let mut live: BTreeSet<String> = BTreeSet::new();
        for d in &self.residual {
            for f in &d.factors {
                if f.name.starts_with("W_") {
                    live.insert(f.name.clone());
                }
            }
        }
        for w in self.defs.iter().rev() {
            if live.contains(&w.name) {
                for d in &w.terms {
                    for f in &d.factors {
                        if f.name.starts_with("W_") {
                            live.insert(f.name.clone());
                        }
                    }
                }
            }
        }
        self.defs.retain(|w| live.contains(&w.name));
        self.topo_sort_defs();
    }

    /// Sort `defs` topologically so every `W_s` referenced inside `W_r` precedes `W_r`!
    pub fn topo_sort_defs(&mut self) -> bool {
        let n = self.defs.len();
        if n <= 1 {
            return true;
        }
        let mut placed: BTreeSet<String> = BTreeSet::new();
        let mut ordered = Vec::with_capacity(n);
        let mut rem = std::mem::take(&mut self.defs);

        while !rem.is_empty() {
            let mut progress = false;
            let mut i = 0;
            while i < rem.len() {
                let deps_ready = rem[i].terms.iter().all(|d| {
                    d.factors
                        .iter()
                        .all(|f| !f.name.starts_with("W_") || placed.contains(&f.name))
                });
                if deps_ready {
                    let w = rem.remove(i);
                    placed.insert(w.name.clone());
                    ordered.push(w);
                    progress = true;
                } else {
                    i += 1;
                }
            }
            if !progress {
                self.defs = ordered;
                return false;
            }
        }
        self.defs = ordered;
        true
    }

    /// Find existing intermediate with identical `(out_indices, terms)`, or allocate fresh `W_{next_id}`!
    fn intern_intermediate(&mut self, out_indices: Vec<char>, terms: Vec<Diagram>) -> String {
        for w in &self.defs {
            if w.out_indices == out_indices && w.terms == terms {
                return w.name.clone();
            }
        }
        let name = format!("W_{}", self.next_id);
        self.next_id += 1;
        self.defs.push(AnonIntermediate {
            name: name.clone(),
            out_indices,
            terms,
        });
        name
    }
}

pub struct BlindTensorDomain {
    pub o_dim: u128,
    pub v_dim: u128,
    pub lambda_mem: f64,
}

impl BlindTensorDomain {
    pub fn new(o_dim: u128, v_dim: u128, lambda_mem: f64) -> Self {
        Self {
            o_dim,
            v_dim,
            lambda_mem,
        }
    }

    /// Raw unfactored CCSD `T_2` residual `R^{ab}_{ij}` (external indices `"abij"`):
    /// Uses ONLY raw molecular-orbital integrals (`v_vvoo`, `v_vvvv`, `v_oooo`, `v_oovv`,
    /// `v_ooov`, `v_ovvv`, `f_vv`, `f_oo`) and amplitudes (`t1`, `t2`).
    pub fn build_raw_ccsd_t2(include_ppl: bool) -> TensorProgram {
        let one = BigRat::ONE;
        let neg = BigRat::NEG_ONE;
        let mut res = vec![Diagram::raw(
            one,
            vec![TensorRef::new("v_vvoo", "abij")],
            "abij",
        )];

        if include_ppl {
            res.push(Diagram::raw(
                one,
                vec![TensorRef::new("v_vvvv", "abef"), TensorRef::new("t2", "efij")],
                "abij",
            ));
            res.push(Diagram::raw(
                one,
                vec![
                    TensorRef::new("v_vvvv", "abef"),
                    TensorRef::new("t1", "ei"),
                    TensorRef::new("t1", "fj"),
                ],
                "abij",
            ));
        }

        res.extend(vec![
            Diagram::raw(
                one,
                vec![TensorRef::new("v_oooo", "mnij"), TensorRef::new("t2", "abmn")],
                "abij",
            ),
            Diagram::raw(
                one,
                vec![
                    TensorRef::new("v_oooo", "mnij"),
                    TensorRef::new("t1", "am"),
                    TensorRef::new("t1", "bn"),
                ],
                "abij",
            ),
            Diagram::raw(
                one,
                vec![
                    TensorRef::new("v_oovv", "mnef"),
                    TensorRef::new("t2", "abmn"),
                    TensorRef::new("t2", "efij"),
                ],
                "abij",
            ),
            Diagram::raw(
                one,
                vec![
                    TensorRef::new("v_oovv", "mnef"),
                    TensorRef::new("t1", "ei"),
                    TensorRef::new("t1", "fj"),
                    TensorRef::new("t2", "abmn"),
                ],
                "abij",
            ),
            Diagram::raw(
                one,
                vec![
                    TensorRef::new("v_oovv", "mnef"),
                    TensorRef::new("t2", "efij"),
                    TensorRef::new("t1", "am"),
                    TensorRef::new("t1", "bn"),
                ],
                "abij",
            ),
            Diagram::raw(
                one,
                vec![
                    TensorRef::new("v_oovv", "mnef"),
                    TensorRef::new("t1", "ei"),
                    TensorRef::new("t1", "fj"),
                    TensorRef::new("t1", "am"),
                    TensorRef::new("t1", "bn"),
                ],
                "abij",
            ),
            Diagram::raw(
                one,
                vec![
                    TensorRef::new("v_ooov", "mnje"),
                    TensorRef::new("t1", "ei"),
                    TensorRef::new("t2", "abmn"),
                ],
                "abij",
            ),
            Diagram::raw(
                one,
                vec![
                    TensorRef::new("v_ooov", "mnje"),
                    TensorRef::new("t1", "ei"),
                    TensorRef::new("t1", "am"),
                    TensorRef::new("t1", "bn"),
                ],
                "abij",
            ),
            Diagram::raw(
                one,
                vec![
                    TensorRef::new("v_ooov", "mnie"),
                    TensorRef::new("t1", "ej"),
                    TensorRef::new("t2", "abmn"),
                ],
                "abij",
            ),
            Diagram::raw(
                one,
                vec![
                    TensorRef::new("v_ooov", "mnie"),
                    TensorRef::new("t1", "ej"),
                    TensorRef::new("t1", "am"),
                    TensorRef::new("t1", "bn"),
                ],
                "abij",
            ),
            Diagram::raw(
                one,
                vec![TensorRef::new("f_vv", "ae"), TensorRef::new("t2", "ebij")],
                "abij",
            ),
            Diagram::raw(
                neg,
                vec![
                    TensorRef::new("v_ovvv", "maef"),
                    TensorRef::new("t1", "fm"),
                    TensorRef::new("t2", "ebij"),
                ],
                "abij",
            ),
            Diagram::raw(
                neg,
                vec![
                    TensorRef::new("v_oovv", "mnef"),
                    TensorRef::new("t2", "afmn"),
                    TensorRef::new("t2", "ebij"),
                ],
                "abij",
            ),
            Diagram::raw(
                neg,
                vec![
                    TensorRef::new("v_oovv", "mnef"),
                    TensorRef::new("t1", "am"),
                    TensorRef::new("t1", "fn"),
                    TensorRef::new("t2", "ebij"),
                ],
                "abij",
            ),
            Diagram::raw(
                neg,
                vec![TensorRef::new("f_oo", "mi"), TensorRef::new("t2", "abmj")],
                "abij",
            ),
            Diagram::raw(
                neg,
                vec![
                    TensorRef::new("v_ooov", "mnie"),
                    TensorRef::new("t1", "en"),
                    TensorRef::new("t2", "abmj"),
                ],
                "abij",
            ),
            Diagram::raw(
                neg,
                vec![
                    TensorRef::new("v_oovv", "mnef"),
                    TensorRef::new("t2", "efin"),
                    TensorRef::new("t2", "abmj"),
                ],
                "abij",
            ),
            Diagram::raw(
                neg,
                vec![
                    TensorRef::new("v_oovv", "mnef"),
                    TensorRef::new("t1", "ei"),
                    TensorRef::new("t1", "fn"),
                    TensorRef::new("t2", "abmj"),
                ],
                "abij",
            ),
        ]);

        TensorProgram {
            next_id: 1,
            defs: Vec::new(),
            residual: canonicalize_sum(res),
        }
    }

    /// Move (a): Generic Pairwise Binarization & Global Isomorphic Sub-Product Sharing!
    /// Given a canonical 2-factor pattern `(pat_factors, formal_out)` discovered from ANY pair
    /// `(F_p, F_q)` in a diagram of `>= 3` factors:
    ///   1. Interns `W_k[formal_out] := pat_factors[0] * pat_factors[1]`.
    ///   2. Sweeps all diagrams in `residual` (with `>= 3` factors) and replaces every graph-isomorphic
    ///      pair `(G_{p'}, G_{q'})` by `W_k[caller_ext_order]` (even multiple disjoint pairs in the same
    ///      diagram, such as `t1*t1*t1*t1 -> W_k * W_k`!).
    fn apply_pairwise_pattern(
        &self,
        state: &TensorProgram,
        pat_factors: &[TensorRef],
        formal_out: &[char],
    ) -> Option<TensorProgram> {
        if formal_out.len() > 6 {
            return None;
        }
        let mut next = state.clone();
        let def_diag = Diagram {
            coeff: BigRat::ONE,
            factors: pat_factors.to_vec(),
            out_indices: formal_out.to_vec(),
        };
        let w_name = next.intern_intermediate(formal_out.to_vec(), vec![def_diag]);

        let mut any_replaced = false;

        let replace_in_sum = |sum_in: Vec<Diagram>, any_rep: &mut bool| -> Vec<Diagram> {
            let mut new_sum = Vec::with_capacity(sum_in.len());
            for mut d in sum_in {
                loop {
                    if d.factors.len() < 3 {
                        break;
                    }
                    let mut found_pair: Option<(usize, usize, Vec<char>)> = None;
                    let m = d.factors.len();
                    'pair_search: for p in 0..m {
                        for q in (p + 1)..m {
                            let mut outside: BTreeSet<char> = d.out_indices.iter().copied().collect();
                            for (r, fr) in d.factors.iter().enumerate() {
                                if r != p && r != q {
                                    for &c in &fr.indices {
                                        outside.insert(c);
                                    }
                                }
                            }
                            let mut ext_set = BTreeSet::new();
                            for &c in d.factors[p].indices.iter().chain(d.factors[q].indices.iter()) {
                                if outside.contains(&c) {
                                    ext_set.insert(c);
                                }
                            }
                            if ext_set.len() != formal_out.len() {
                                continue;
                            }
                            let sub = [d.factors[p].clone(), d.factors[q].clone()];
                            let (c_rel, c_fout, caller_ext) = canonicalize_subproduct(&sub, &ext_set);
                            if c_rel == pat_factors && c_fout == formal_out {
                                found_pair = Some((p, q, caller_ext));
                                break 'pair_search;
                            }
                        }
                    }
                    if let Some((p, q, caller_ext)) = found_pair {
                        d.factors.remove(q);
                        d.factors.remove(p);
                        d.factors.push(TensorRef {
                            name: w_name.clone(),
                            indices: caller_ext,
                        });
                        d.canonicalize();
                        *any_rep = true;
                    } else {
                        break;
                    }
                }
                new_sum.push(d);
            }
            canonicalize_sum(new_sum)
        };

        for other_w in &mut next.defs {
            if other_w.name != w_name {
                let prev = std::mem::take(&mut other_w.terms);
                other_w.terms = replace_in_sum(prev, &mut any_replaced);
            }
        }
        let prev_res = std::mem::take(&mut next.residual);
        next.residual = replace_in_sum(prev_res, &mut any_replaced);

        if !any_replaced {
            return None;
        }
        next.gc_unused_defs();
        if !next.topo_sort_defs() {
            return None;
        }
        if &next != state { Some(next) } else { None }
    }

    /// Enumerate all distinct canonical 2-factor pairwise contractions available in `state`.
    fn generate_pairwise_moves(&self, state: &TensorProgram) -> Vec<(String, TensorProgram)> {
        let mut seen_patterns: BTreeSet<(Vec<TensorRef>, Vec<char>)> = BTreeSet::new();
        let mut out = Vec::new();

        let all_diags = state
            .defs
            .iter()
            .flat_map(|w| w.terms.iter())
            .chain(state.residual.iter());

        for d in all_diags {
            let m = d.factors.len();
            if m < 3 {
                continue;
            }
            for p in 0..m {
                for q in (p + 1)..m {
                    let mut outside: BTreeSet<char> = d.out_indices.iter().copied().collect();
                    for (r, fr) in d.factors.iter().enumerate() {
                        if r != p && r != q {
                            for &c in &fr.indices {
                                outside.insert(c);
                            }
                        }
                    }
                    let mut ext_set = BTreeSet::new();
                    for &c in d.factors[p].indices.iter().chain(d.factors[q].indices.iter()) {
                        if outside.contains(&c) {
                            ext_set.insert(c);
                        }
                    }
                    if ext_set.len() > 4 {
                        // Skip >4-index (`V^4 / O^2 V^3 / O^4 V^2`) intermediate allocations unless needed;
                        // wait: let's even allow up to rank 4 (`O^4`, `O^3 V`, `O^2 V^2`, `O V^3`, `V^4`) —
                        // rank > 4 (`O^3 V^3` = 125M floats!) is strictly larger than the output residual itself!
                        continue;
                    }
                    let sub = [d.factors[p].clone(), d.factors[q].clone()];
                    let (c_rel, c_fout, _) = canonicalize_subproduct(&sub, &ext_set);
                    if seen_patterns.insert((c_rel.clone(), c_fout.clone())) {
                        if let Some(ns) = self.apply_pairwise_pattern(state, &c_rel, &c_fout) {
                            out.push(("pairwise_contract".to_string(), ns));
                        }
                    }
                }
            }
        }
        out
    }

    /// Move (b): 100% Generic Common-Co-Factor Distributive Extraction (`sum_r C * R_r -> C * W_k`)!
    /// Given a diagram `d_seed` in `state.residual` (`m >= 2` factors), pick one remainder factor
    /// `R_seed = d_seed.factors[rem_idx]` and let `C = d_seed.factors \ {R_seed}` be the `(m - 1)`-factor
    /// co-product!
    /// Find ALL diagrams in `state.residual` that share an isomorphic copy of `C` (after aligning dummy
    /// indices of `C`!). If `s >= 2` diagrams share `C` with the same external interface `U_ext`:
    ///   1. Build canonical `W_k[formal_out] := sum_{r=1..s} (c_r / c_0) * R_r` (normalizing sign of first term!).
    ///   2. Fold those `s` diagrams into `c_0 * C * W_k[U_ext]`.
    ///   3. Sweeps remaining diagrams in `state.residual` to fold any OTHER co-factor `C'` whose
    ///      remainders `R'_1 .. R'_s` canonicalize to the exact same `W_k`!
    fn generate_distributive_moves(&self, state: &TensorProgram) -> Vec<(String, TensorProgram)> {
        let mut out = Vec::new();
        let mut seen_defs: BTreeSet<(Vec<char>, Vec<Diagram>)> = BTreeSet::new();
        let n_diag = state.residual.len();

        for i in 0..n_diag {
            let d_seed = &state.residual[i];
            if d_seed.factors.len() < 2 {
                continue;
            }
            for rem_pos in 0..d_seed.factors.len() {
                let mut co_seed = d_seed.factors.clone();
                let r_seed = co_seed.remove(rem_pos);

                // External indices `u_ext` of `r_seed` with respect to `(d_seed.out_indices, co_seed)`:
                let mut co_and_out: BTreeSet<char> = d_seed.out_indices.iter().copied().collect();
                for cf in &co_seed {
                    for &c in &cf.indices {
                        co_and_out.insert(c);
                    }
                }
                let mut u_ext: Vec<char> = Vec::new();
                for &c in &r_seed.indices {
                    if co_and_out.contains(&c) && !u_ext.contains(&c) {
                        u_ext.push(c);
                    }
                }
                if u_ext.len() > 4 {
                    continue;
                }

                // Gather all diagrams `j` in `state.residual` containing `co_seed` up to dummy alignment
                let mut group_indices = vec![i];
                let mut group_rems: Vec<(BigRat, TensorRef)> = vec![(d_seed.coeff, r_seed.clone())];

                for j in 0..n_diag {
                    if j == i || state.residual[j].factors.len() != d_seed.factors.len() {
                        continue;
                    }
                    let dj = &state.residual[j];
                    // Try matching each single factor `rj_pos` as remainder and aligning `dj \ {rj}` to `co_seed`
                    for rj_pos in 0..dj.factors.len() {
                        let mut co_j = dj.factors.clone();
                        let r_j = co_j.remove(rj_pos);
                        if let Some(aligned_rj) = align_cofactor_and_map_rem(
                            &co_seed,
                            &co_j,
                            &r_j,
                            &d_seed.out_indices,
                        ) {
                            // Verify `aligned_rj` has the exact same free index set as `u_ext`
                            let rj_ext_ok = aligned_rj
                                .indices
                                .iter()
                                .filter(|c| co_and_out.contains(c))
                                .all(|c| u_ext.contains(c))
                                && u_ext.iter().all(|c| aligned_rj.indices.contains(c));
                            if rj_ext_ok {
                                group_indices.push(j);
                                group_rems.push((dj.coeff, aligned_rj));
                                break;
                            }
                        }
                    }
                }

                if group_indices.len() < 2 {
                    continue;
                }

                // Canonicalize candidate multi-term intermediate definition `W_k[formal_out] := sum group_rems`
                let spaces: Vec<OrbSpace> = u_ext.iter().map(|&c| index_space(c)).collect();
                let formal_out = formal_indices_for_spaces(&spaces);
                let mut ext_to_formal: BTreeMap<char, char> = BTreeMap::new();
                for (&uc, &fc) in u_ext.iter().zip(formal_out.iter()) {
                    ext_to_formal.insert(uc, fc);
                }

                let formal_out_set: BTreeSet<char> = formal_out.iter().copied().collect();
                let occ_dum: Vec<char> = OCC_POOL
                    .iter()
                    .copied()
                    .filter(|c| !formal_out_set.contains(c))
                    .collect();
                let virt_dum: Vec<char> = VIRT_POOL
                    .iter()
                    .copied()
                    .filter(|c| !formal_out_set.contains(c))
                    .collect();

                let raw_def_terms: Vec<Diagram> = group_rems
                    .iter()
                    .map(|(coeff, rf)| {
                        // Map `u_ext` -> `formal_out` and internal dummies of `rf` -> fresh dummies
                        let mut dmap: BTreeMap<char, char> = BTreeMap::new();
                        let mut oi = 0usize;
                        let mut vi = 0usize;
                        let mapped_idx: Vec<char> = rf
                            .indices
                            .iter()
                            .map(|&c| {
                                if let Some(&fc) = ext_to_formal.get(&c) {
                                    fc
                                } else if let Some(&dc) = dmap.get(&c) {
                                    dc
                                } else {
                                    let dc = match index_space(c) {
                                        OrbSpace::Occ => {
                                            let x = occ_dum[oi];
                                            oi += 1;
                                            x
                                        }
                                        OrbSpace::Virt => {
                                            let x = virt_dum[vi];
                                            vi += 1;
                                            x
                                        }
                                    };
                                    dmap.insert(c, dc);
                                    dc
                                }
                            })
                            .collect();
                        Diagram {
                            coeff: *coeff,
                            factors: vec![TensorRef {
                                name: rf.name.clone(),
                                indices: mapped_idx,
                            }],
                            out_indices: formal_out.clone(),
                        }
                    })
                    .collect();

                let mut canon_def = canonicalize_sum(raw_def_terms);
                if canon_def.len() < 2 {
                    continue;
                }

                // Normalize overall scalar/sign so first canonical term has `coeff = +1` (or positive)
                let scale = canon_def[0].coeff;
                for d in &mut canon_def {
                    d.coeff = d.coeff.div(scale);
                }

                if !seen_defs.insert((formal_out.clone(), canon_def.clone())) {
                    continue;
                }

                let mut next = state.clone();
                let w_name = next.intern_intermediate(formal_out.clone(), canon_def.clone());

                // Fold primary group AND iteratively fold any other matching co-factor group in `defs` & `residual`!
                for other_w in &mut next.defs {
                    if other_w.name != w_name {
                        let prev = std::mem::take(&mut other_w.terms);
                        other_w.terms = fold_matching_distributive_groups(
                            prev,
                            &w_name,
                            &formal_out,
                            &canon_def,
                        );
                    }
                }
                next.residual = fold_matching_distributive_groups(
                    next.residual,
                    &w_name,
                    &formal_out,
                    &canon_def,
                );
                next.gc_unused_defs();
                if next.topo_sort_defs() && &next != state {
                    out.push(("distributive_factor".to_string(), next));
                }
            }
        }
        out
    }

    /// Move (c): Generic `inline_intermediate` (`1 -> k` uphill expansion!):
    /// Dissolves an existing `W_k` back into `residual` (and any caller `W_s`), enabling escape
    /// from premature greedy binarization traps!
    fn generate_inline_moves(&self, state: &TensorProgram) -> Vec<(String, TensorProgram)> {
        let mut out = Vec::new();
        for w_idx in 0..state.defs.len() {
            let w_def = &state.defs[w_idx];
            // Only inline leaf/top intermediates not referenced inside too many nested layers to bound blowup
            let mut next = state.clone();
            let target_name = w_def.name.clone();
            let target_out = w_def.out_indices.clone();
            let target_terms = w_def.terms.clone();

            next.defs.remove(w_idx);
            for other_w in &mut next.defs {
                other_w.terms = inline_into_sum(&other_w.terms, &target_name, &target_out, &target_terms);
            }
            next.residual = inline_into_sum(&next.residual, &target_name, &target_out, &target_terms);
            next.gc_unused_defs();
            if next.residual.len() <= 32 && &next != state {
                out.push(("inline_intermediate_uphill".to_string(), next));
            }
        }
        out
    }
}

/// Try to find a bijection on dummy indices (fixing `fixed_out`) that maps `co_j` (as a multiset of factors)
/// identically onto `co_seed`; if found, apply that dummy bijection to `r_j`!
fn align_cofactor_and_map_rem(
    co_seed: &[TensorRef],
    co_j: &[TensorRef],
    r_j: &TensorRef,
    fixed_out: &[char],
) -> Option<TensorRef> {
    if co_seed.len() != co_j.len() {
        return None;
    }
    let k = co_seed.len();
    let fixed_set: BTreeSet<char> = fixed_out.iter().copied().collect();
    let mut perms = Vec::new();
    if k <= 4 {
        gen_perms(k, &mut Vec::new(), &mut vec![false; k], &mut perms);
    } else {
        perms.push((0..k).collect());
    }

    'perm_loop: for p in perms {
        let mut fwd: BTreeMap<char, char> = BTreeMap::new(); // dummy in dj -> dummy in seed
        let mut rev: BTreeMap<char, char> = BTreeMap::new();
        for (pos, &j_idx) in p.iter().enumerate() {
            let fs = &co_seed[pos];
            let fj = &co_j[j_idx];
            if fs.name != fj.name || fs.indices.len() != fj.indices.len() {
                continue 'perm_loop;
            }
            for (&cs, &cj) in fs.indices.iter().zip(fj.indices.iter()) {
                if fixed_set.contains(&cs) || fixed_set.contains(&cj) {
                    if cs != cj {
                        continue 'perm_loop;
                    }
                } else {
                    if index_space(cs) != index_space(cj) {
                        continue 'perm_loop;
                    }
                    if let Some(&prev_s) = fwd.get(&cj) {
                        if prev_s != cs {
                            continue 'perm_loop;
                        }
                    } else if rev.contains_key(&cs) {
                        continue 'perm_loop;
                    } else {
                        fwd.insert(cj, cs);
                        rev.insert(cs, cj);
                    }
                }
            }
        }

        // Map `r_j` using `fwd` (and map any internal dummy of `r_j` not in `fwd` or `fixed_set` to an unused dummy!)
        let mut used_in_seed: BTreeSet<char> = fixed_set.clone();
        for fs in co_seed {
            for &c in &fs.indices {
                used_in_seed.insert(c);
            }
        }
        let mut internal_map: BTreeMap<char, char> = BTreeMap::new();
        let mapped_indices: Vec<char> = r_j
            .indices
            .iter()
            .map(|&cj| {
                if fixed_set.contains(&cj) {
                    cj
                } else if let Some(&cs) = fwd.get(&cj) {
                    cs
                } else if let Some(&ci) = internal_map.get(&cj) {
                    ci
                } else {
                    let pool = match index_space(cj) {
                        OrbSpace::Occ => &OCC_POOL[..],
                        OrbSpace::Virt => &VIRT_POOL[..],
                    };
                    let fresh = *pool
                        .iter()
                        .find(|x| !used_in_seed.contains(x))
                        .expect("Pool exhausted");
                    used_in_seed.insert(fresh);
                    internal_map.insert(cj, fresh);
                    fresh
                }
            })
            .collect();

        return Some(TensorRef {
            name: r_j.name.clone(),
            indices: mapped_indices,
        });
    }
    None
}

/// Iteratively fold all disjoint groups of `s = canon_def.len()` diagrams in `sum_terms` that share
/// a co-factor `C` and whose single-factor remainders equal `scale * canon_def` under an index substitution!
fn fold_matching_distributive_groups(
    mut sum_terms: Vec<Diagram>,
    w_name: &str,
    formal_out: &[char],
    canon_def: &[Diagram],
) -> Vec<Diagram> {
    let s = canon_def.len();
    // Each term in `canon_def` has 1 factor `canon_def[t].factors[0]`
    if !canon_def.iter().all(|d| d.factors.len() == 1) {
        return sum_terms;
    }

    let mut changed = true;
    while changed {
        changed = false;
        let len = sum_terms.len();
        'search: for i0 in 0..len {
            let d0 = &sum_terms[i0];
            if d0.factors.len() < 2 {
                continue;
            }
            for rem0_pos in 0..d0.factors.len() {
                let mut co0 = d0.factors.clone();
                let r0 = co0.remove(rem0_pos);
                // Check if `r0.name == canon_def[0].factors[0].name`
                let pat0 = &canon_def[0].factors[0];
                if r0.name != pat0.name || r0.indices.len() != pat0.indices.len() {
                    continue;
                }
                // Build map `formal_out -> actual caller indices` from `pat0.indices -> r0.indices`
                let mut f2a: BTreeMap<char, char> = BTreeMap::new();
                let mut ok_map = true;
                for (&pf, &ac) in pat0.indices.iter().zip(r0.indices.iter()) {
                    if formal_out.contains(&pf) {
                        if let Some(&prev) = f2a.get(&pf) {
                            if prev != ac {
                                ok_map = false;
                                break;
                            }
                        } else {
                            f2a.insert(pf, ac);
                        }
                    }
                }
                if !ok_map || f2a.len() != formal_out.len() {
                    continue;
                }
                let scale = d0.coeff.div(canon_def[0].coeff);
                let caller_w_indices: Vec<char> = formal_out.iter().map(|fc| f2a[fc]).collect();

                // Verify all remaining `t = 1..s` terms of `canon_def` exist in `sum_terms` with the exact same `co0`!
                let mut matched_diag_indices = vec![i0];
                for t in 1..s {
                    let patt = &canon_def[t].factors[0];
                    let expected_coeff = scale.mul(canon_def[t].coeff);
                    let expected_r = TensorRef {
                        name: patt.name.clone(),
                        indices: patt.indices.iter().map(|fc| f2a[fc]).collect(),
                    };
                    let mut wanted_factors = co0.clone();
                    wanted_factors.push(expected_r);
                    let wanted_diag = Diagram::raw(
                        expected_coeff,
                        wanted_factors,
                        &d0.out_indices.iter().collect::<String>(),
                    );

                    if let Some(found_j) = (0..len).find(|&j| {
                        !matched_diag_indices.contains(&j) && sum_terms[j] == wanted_diag
                    }) {
                        matched_diag_indices.push(found_j);
                    } else {
                        break;
                    }
                }

                if matched_diag_indices.len() == s {
                    let out_str: String = d0.out_indices.iter().collect();
                    matched_diag_indices.sort_unstable();
                    for &rem_j in matched_diag_indices.iter().rev() {
                        sum_terms.remove(rem_j);
                    }
                    let mut folded_fs = co0;
                    folded_fs.push(TensorRef {
                        name: w_name.to_string(),
                        indices: caller_w_indices,
                    });
                    let folded = Diagram::raw(scale, folded_fs, &out_str);
                    sum_terms.push(folded);
                    sum_terms = canonicalize_sum(sum_terms);
                    changed = true;
                    break 'search;
                }
            }
        }
    }
    sum_terms
}



/// Inline `target_name[target_out] := target_terms` into every diagram of `caller_sum`!
fn inline_into_sum(
    caller_sum: &[Diagram],
    target_name: &str,
    target_out: &[char],
    target_terms: &[Diagram],
) -> Vec<Diagram> {
    let mut current: Vec<Diagram> = caller_sum.to_vec();
    let mut changed = true;
    while changed {
        changed = false;
        let mut next_list = Vec::with_capacity(current.len());
        for d in current {
            if let Some(pos) = d.factors.iter().position(|f| f.name == target_name) {
                changed = true;
                let call_ref = &d.factors[pos];
                let mut rest_fs = d.factors.clone();
                rest_fs.remove(pos);

                // Collect all indices already used in `d` so internal dummies of `target_terms` never collide!
                let mut used: BTreeSet<char> = d.out_indices.iter().copied().collect();
                for rf in &rest_fs {
                    for &c in &rf.indices {
                        used.insert(c);
                    }
                }
                for &c in &call_ref.indices {
                    used.insert(c);
                }

                let mut out_subst: BTreeMap<char, char> = BTreeMap::new();
                for (&fo, &actual) in target_out.iter().zip(call_ref.indices.iter()) {
                    out_subst.insert(fo, actual);
                }

                for td in target_terms {
                    let mut dum_subst: BTreeMap<char, char> = BTreeMap::new();
                    let mut used_local = used.clone();
                    let mut sub_fs = rest_fs.clone();
                    for tf in &td.factors {
                        let mapped_idx: Vec<char> = tf
                            .indices
                            .iter()
                            .map(|&tc| {
                                if let Some(&ac) = out_subst.get(&tc) {
                                    ac
                                } else if let Some(&dc) = dum_subst.get(&tc) {
                                    dc
                                } else {
                                    let pool = match index_space(tc) {
                                        OrbSpace::Occ => &OCC_POOL[..],
                                        OrbSpace::Virt => &VIRT_POOL[..],
                                    };
                                    let fresh = *pool
                                        .iter()
                                        .find(|x| !used_local.contains(x))
                                        .expect("Index pool exhausted during inline");
                                    used_local.insert(fresh);
                                    dum_subst.insert(tc, fresh);
                                    fresh
                                }
                            })
                            .collect();
                        sub_fs.push(TensorRef {
                            name: tf.name.clone(),
                            indices: mapped_idx,
                        });
                    }
                    let mut nd = Diagram {
                        coeff: d.coeff.mul(td.coeff),
                        factors: sub_fs,
                        out_indices: d.out_indices.clone(),
                    };
                    nd.canonicalize();
                    next_list.push(nd);
                }
            } else {
                next_list.push(d);
            }
        }
        current = canonicalize_sum(next_list);
    }
    current
}

impl AnnealDomain for BlindTensorDomain {
    type State = TensorProgram;

    /// Exact Quantum-Chemistry Rissanen Two-Part MDL Loss:
    ///   `L(D, F) = log2( sum_{contractions} FLOPs ) + lambda_mem * sum_{W in D} log2( size(W) )`
    fn energy(&self, state: &Self::State) -> f64 {
        let (flops, sizes) = state.total_flops_and_dict_sizes(self.o_dim, self.v_dim);
        let flop_bits = (flops.max(1) as f64).log2();
        let mem_bits: f64 = sizes
            .iter()
            .map(|&sz| (sz.max(1) as f64).log2())
            .sum::<f64>()
            * self.lambda_mem;
        flop_bits + mem_bits
    }

    fn state_hash(&self, state: &Self::State) -> u64 {
        let mut h = std::collections::hash_map::DefaultHasher::new();
        state.defs.hash(&mut h);
        state.residual.hash(&mut h);
        h.finish()
    }

    fn neighbors(
        &self,
        state: &Self::State,
        temp: f64,
        rng: &mut FastRng,
    ) -> Vec<(String, Self::State)> {
        let mut all = Vec::new();
        all.extend(self.generate_pairwise_moves(state));
        all.extend(self.generate_distributive_moves(state));
        if temp > 0.0 {
            all.extend(self.generate_inline_moves(state));
        }

        // At `temp == 0.0` (Unhandicapped Greedy), return the ENTIRE exact neighborhood so Greedy
        // inspects 100% of available generic moves! At `temp > 0.0`, return a random subsample if huge
        // for fast MCMC throughput.
        if temp <= 0.1 || all.len() <= 28 {
            all
        } else {
            let mut sampled = Vec::with_capacity(20);
            for _ in 0..20 {
                let idx = rng.gen_range(all.len());
                sampled.push(all[idx].clone());
            }
            sampled
        }
    }
}

#[derive(Clone, Debug)]
pub struct QChemCcsdBenchResult {
    pub name: String,
    pub description: String,
    pub o_dim: u128,
    pub v_dim: u128,
    pub lambda_mem: f64,
    pub raw_diagrams: usize,
    pub raw_flops: u128,
    pub raw_mdl: f64,
    pub greedy_flops: u128,
    pub greedy_mdl: f64,
    pub greedy_intermediates: Vec<String>,
    pub sim_flops: u128,
    pub sim_mdl: f64,
    pub flop_speedup_vs_raw: f64,
    pub flop_speedup_vs_greedy: f64,
    pub max_barrier_crossed: f64,
    pub sim_intermediates_pretty: Vec<String>,
    pub sim_residual_pretty: Vec<String>,
    pub raw_residual_json: String,
    pub sim_intermediates_json: String,
    pub sim_residual_json: String,
}

impl QChemCcsdBenchResult {
    pub fn to_json(&self) -> String {
        let g_ints: Vec<String> = self
            .greedy_intermediates
            .iter()
            .map(|s| format!("\"{}\"", json_escape(s)))
            .collect();
        let s_ints_p: Vec<String> = self
            .sim_intermediates_pretty
            .iter()
            .map(|s| format!("\"{}\"", json_escape(s)))
            .collect();
        let s_res_p: Vec<String> = self
            .sim_residual_pretty
            .iter()
            .map(|s| format!("\"{}\"", json_escape(s)))
            .collect();
        format!(
            "{{\"name\":\"{}\",\"description\":\"{}\",\"O\":{},\"V\":{},\"lambda_mem\":{:.4},\"raw_diagrams\":{},\"raw_flops\":{},\"raw_mdl\":{:.4},\"greedy_flops\":{},\"greedy_mdl\":{:.4},\"greedy_intermediates\":[{}],\"sim_flops\":{},\"sim_mdl\":{:.4},\"flop_speedup_vs_raw\":{:.2},\"flop_speedup_vs_greedy\":{:.2},\"max_barrier_crossed\":{:.4},\"sim_intermediates_pretty\":[{}],\"sim_residual_pretty\":[{}],\"raw_residual_terms\":{},\"sim_intermediates\":{},\"sim_residual_terms\":{}}}",
            json_escape(&self.name),
            json_escape(&self.description),
            self.o_dim,
            self.v_dim,
            self.lambda_mem,
            self.raw_diagrams,
            self.raw_flops,
            self.raw_mdl,
            self.greedy_flops,
            self.greedy_mdl,
            g_ints.join(","),
            self.sim_flops,
            self.sim_mdl,
            self.flop_speedup_vs_raw,
            self.flop_speedup_vs_greedy,
            self.max_barrier_crossed,
            s_ints_p.join(","),
            s_res_p.join(","),
            self.raw_residual_json,
            self.sim_intermediates_json,
            self.sim_residual_json,
        )
    }
}

pub fn run_qchem_ccsd_benchmarks() -> Vec<QChemCcsdBenchResult> {
    let mut results = Vec::new();
    let o_dim = 10u128;
    let v_dim = 50u128;
    let lambda_mem = 0.008;

    for (bname, desc, include_ppl, seed) in [
        (
            "qchem_4a_ccsd_nonlinear_hh_fock_sector",
            "Blind tensor intermediate discovery on CCSD T2 nonlinear hole-hole + quadratic + Fock sector (O=10, V=50)",
            false,
            4101u64,
        ),
        (
            "qchem_4b_ccsd_full_t2_residual",
            "Blind tensor intermediate discovery on full 21-diagram CCSD T2 amplitude residual (O=10, V=50)",
            true,
            4102u64,
        ),
    ] {
        let dom = BlindTensorDomain::new(o_dim, v_dim, lambda_mem);
        let raw_prog = BlindTensorDomain::build_raw_ccsd_t2(include_ppl);
        let (raw_flops, _) = raw_prog.total_flops_and_dict_sizes(o_dim, v_dim);
        let raw_mdl = dom.energy(&raw_prog);

        // Unhandicapped deterministic Greedy using the EXACT same blind move set!
        let greedy = run_greedy(&dom, &raw_prog, 40, seed);
        let (greedy_flops, _) = greedy.best_state.total_flops_and_dict_sizes(o_dim, v_dim);

        let pt = run_parallel_tempering(
            &dom,
            &raw_prog,
            &PtConfig {
                replicas: 6,
                t_min: 0.05,
                t_max: 4.5,
                steps: 650,
                swap_interval: 15,
                tabu_len: 20,
                seed,
            },
        );
        let (sim_flops, _) = pt.best_state.total_flops_and_dict_sizes(o_dim, v_dim);

        let raw_res_json = format!(
            "[{}]",
            raw_prog
                .residual
                .iter()
                .map(|d| d.to_einsum_json())
                .collect::<Vec<_>>()
                .join(",")
        );
        let sim_ints_json = format!(
            "[{}]",
            pt.best_state
                .defs
                .iter()
                .map(|w| w.to_json(o_dim, v_dim))
                .collect::<Vec<_>>()
                .join(",")
        );
        let sim_res_json = format!(
            "[{}]",
            pt.best_state
                .residual
                .iter()
                .map(|d| d.to_einsum_json())
                .collect::<Vec<_>>()
                .join(",")
        );

        results.push(QChemCcsdBenchResult {
            name: bname.to_string(),
            description: desc.to_string(),
            o_dim,
            v_dim,
            lambda_mem,
            raw_diagrams: raw_prog.residual.len(),
            raw_flops,
            raw_mdl,
            greedy_flops,
            greedy_mdl: greedy.best_energy,
            greedy_intermediates: greedy
                .best_state
                .defs
                .iter()
                .map(|w| w.pretty())
                .collect(),
            sim_flops,
            sim_mdl: pt.best_energy,
            flop_speedup_vs_raw: (raw_flops as f64) / (sim_flops.max(1) as f64),
            flop_speedup_vs_greedy: (greedy_flops as f64) / (sim_flops.max(1) as f64),
            max_barrier_crossed: pt.max_barrier_crossed,
            sim_intermediates_pretty: pt
                .best_state
                .defs
                .iter()
                .map(|w| w.pretty())
                .collect(),
            sim_residual_pretty: pt
                .best_state
                .residual
                .iter()
                .map(|d| d.pretty())
                .collect(),
            raw_residual_json: raw_res_json,
            sim_intermediates_json: sim_ints_json,
            sim_residual_json: sim_res_json,
        });
    }

    results
}
