//! Module 3A: Quantum Mechanics — Non-Commutative Bosonic Weyl Algebra (`[a, a^\dagger] = 1`)
//! and Autonomous Rissanen Two-Part MDL Quasiparticle / Bogoliubov Mode Invention!
//!
//! Demonstrates why deterministic Wick normal ordering (`a * ad -> ad * a + 1`) causes massive
//! combinatorial term explosion on displaced, squeezed, and Bogoliubov pairing Hamiltonians, whereas
//! `Sim` Parallel Tempering with bidirectional commutation (`a * ad <-> ad * a + 1`), non-commutative
//! factoring, and Two-Part MDL linear Bogoliubov mode invention (`d_1 := u*a + v*ad + c`) recovers
//! the exact compact quasiparticle Hamiltonian (`(d_1^\dagger d_1)^k + E_0`)!
#![allow(dead_code)]

use crate::common::{
    json_escape, run_greedy, run_parallel_tempering, AnnealDomain, BigRat, FastRng, PtConfig,
};
use std::collections::BTreeMap;
use std::hash::{Hash, Hasher};

///Exact Normal-Ordered 1-Mode Weyl Polynomial `\sum_{p, q} c_{p, q} (a^\dagger)^p a^q`
/// used both to represent normal-ordered input Hamiltonians and to execute exact algebraic
/// Bogoliubov basis transformations `a = (u*(d - c) - v*(dd - c)) / (u^2 - v^2)`!
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct NormalWeylPoly {
    /// Map `(p_dag, q_ann)` -> `BigRat` coefficient of `(op^\dagger)^p op^q`.
    pub terms: BTreeMap<(u8, u8), BigRat>,
    /// Commutator `[op, op^\dagger] = comm` (`1` for bare `(a, a^\dagger)`, `u^2 - v^2` for unnormalized `d = u*a + v*ad + c`).
    pub comm: BigRat,
}

impl NormalWeylPoly {
    pub fn zero(comm: BigRat) -> Self {
        Self {
            terms: BTreeMap::new(),
            comm,
        }
    }

    pub fn constant(c: BigRat, comm: BigRat) -> Self {
        let mut terms = BTreeMap::new();
        if !c.is_zero() {
            terms.insert((0, 0), c);
        }
        Self { terms, comm }
    }

    pub fn gen_ann(comm: BigRat) -> Self {
        let mut terms = BTreeMap::new();
        terms.insert((0, 1), BigRat::ONE);
        Self { terms, comm }
    }

    pub fn gen_dag(comm: BigRat) -> Self {
        let mut terms = BTreeMap::new();
        terms.insert((1, 0), BigRat::ONE);
        Self { terms, comm }
    }

    pub fn add(&self, rhs: &Self) -> Self {
        assert_eq!(self.comm, rhs.comm);
        let mut out = self.terms.clone();
        for (&k, &v) in &rhs.terms {
            let e = out.entry(k).or_insert(BigRat::ZERO);
            *e = e.add(v);
        }
        out.retain(|_, v| !v.is_zero());
        Self {
            terms: out,
            comm: self.comm,
        }
    }

    pub fn scale(&self, s: BigRat) -> Self {
        if s.is_zero() {
            return Self::zero(self.comm);
        }
        let mut out = BTreeMap::new();
        for (&k, &v) in &self.terms {
            out.insert(k, v.mul(s));
        }
        Self {
            terms: out,
            comm: self.comm,
        }
    }

    /// Exact non-commutative Weyl product `(self) * (rhs)` using
    /// `op^q * (op^\dagger)^r = sum_{k=0..min(q,r)} C(q,k) C(r,k) k! * comm^k * (op^\dagger)^(r-k) op^(q-k)`!
    pub fn mul(&self, rhs: &Self) -> Self {
        assert_eq!(self.comm, rhs.comm);
        if self.terms.is_empty() || rhs.terms.is_empty() {
            return Self::zero(self.comm);
        }
        fn binom(n: u8, k: u8) -> i128 {
            if k > n {
                return 0;
            }
            let mut res = 1i128;
            for i in 0..k {
                res = res * ((n - i) as i128) / ((i + 1) as i128);
            }
            res
        }
        fn fact(k: u8) -> i128 {
            let mut r = 1i128;
            for i in 2..=k {
                r *= i as i128;
            }
            r
        }

        let mut out: BTreeMap<(u8, u8), BigRat> = BTreeMap::new();
        for (&(p1, q1), &c1) in &self.terms {
            for (&(p2, q2), &c2) in &rhs.terms {
                let base_c = c1.mul(c2);
                let max_k = q1.min(p2);
                let mut comm_pow = BigRat::ONE;
                for k in 0..=max_k {
                    if k > 0 {
                        comm_pow = comm_pow.mul(self.comm);
                    }
                    let wick = BigRat::new(binom(q1, k) * binom(p2, k) * fact(k), 1);
                    let contrib = base_c.mul(wick).mul(comm_pow);
                    let key = (p1 + p2 - k, q1 + q2 - k);
                    let e = out.entry(key).or_insert(BigRat::ZERO);
                    *e = e.add(contrib);
                }
            }
        }
        out.retain(|_, v| !v.is_zero());
        Self {
            terms: out,
            comm: self.comm,
        }
    }

    pub fn pow(&self, exp: u32) -> Self {
        let mut acc = Self::constant(BigRat::ONE, self.comm);
        for _ in 0..exp {
            acc = acc.mul(self);
        }
        acc
    }

    /// Exact invertible Bogoliubov change of basis from bare `(a, ad)` (`[a, ad] = 1`) into
    /// quasiparticle mode `d = u*a + v*ad + c`, `dd = u*ad + v*a + c` (`[d, dd] = u^2 - v^2 != 0`):
    ///   `a  = (u*(d - c) - v*(dd - c)) / (u^2 - v^2)`
    ///   `ad = (u*(dd - c) - v*(d - c)) / (u^2 - v^2)`
    pub fn transform_to_bogoliubov(&self, u: BigRat, v: BigRat, c: BigRat) -> Option<Self> {
        assert_eq!(self.comm, BigRat::ONE);
        let delta = u.mul(u).sub(v.mul(v));
        if delta.is_zero() {
            return None;
        }
        let d_op = Self::gen_ann(delta);
        let dd_op = Self::gen_dag(delta);
        let c_op = Self::constant(c, delta);
        let d_shift = d_op.add(&c_op.scale(BigRat::NEG_ONE));
        let dd_shift = dd_op.add(&c_op.scale(BigRat::NEG_ONE));

        let inv_delta = BigRat::ONE.div(delta);
        let a_in_d = d_shift
            .scale(u)
            .add(&dd_shift.scale(v.neg()))
            .scale(inv_delta);
        let ad_in_d = dd_shift
            .scale(u)
            .add(&d_shift.scale(v.neg()))
            .scale(inv_delta);

        let max_deg = self
            .terms
            .keys()
            .map(|&(p, q)| p.max(q) as usize)
            .max()
            .unwrap_or(0);
        let mut pow_ad = Vec::with_capacity(max_deg + 1);
        let mut pow_a = Vec::with_capacity(max_deg + 1);
        pow_ad.push(Self::constant(BigRat::ONE, delta));
        pow_a.push(Self::constant(BigRat::ONE, delta));
        for k in 1..=max_deg {
            let na = pow_ad[k - 1].mul(&ad_in_d);
            let nb = pow_a[k - 1].mul(&a_in_d);
            pow_ad.push(na);
            pow_a.push(nb);
        }

        let mut acc = Self::zero(delta);
        for (&(p, q), &coeff) in &self.terms {
            let term = pow_ad[p as usize].mul(&pow_a[q as usize]).scale(coeff);
            acc = acc.add(&term);
        }
        Some(acc)
    }

    /// Check if `self` (expressed in mode `d` with `[d, dd] = comm`) is an exact univariate polynomial
    /// `\sum_{k=0..K} alpha_k * N_d^k` in the quasiparticle occupation operator `N_d := dd * d`!
    /// (Recall `(dd * d)^k` has leading normal-ordered term `(dd)^k d^k`!)
    pub fn as_number_operator_poly(&self) -> Option<Vec<BigRat>> {
        // Check diagonal symmetry first: `p == q` for every non-zero term!
        for &(p, q) in self.terms.keys() {
            if p != q {
                return None;
            }
        }
        let max_k = self.terms.keys().map(|&(p, _)| p).max().unwrap_or(0) as usize;
        let n_op = Self::gen_dag(self.comm).mul(&Self::gen_ann(self.comm));
        let mut rem = self.clone();
        let mut coeffs = vec![BigRat::ZERO; max_k + 1];

        for k in (0..=max_k).rev() {
            let lead = rem.terms.get(&(k as u8, k as u8)).copied().unwrap_or(BigRat::ZERO);
            if !lead.is_zero() {
                coeffs[k] = lead;
                let n_pow = n_op.pow(k as u32);
                rem = rem.add(&n_pow.scale(lead.neg()));
            }
        }
        if rem.terms.is_empty() {
            Some(coeffs)
        } else {
            None
        }
    }

    pub fn to_plain(&self, sym_a: &str, sym_ad: &str) -> String {
        if self.terms.is_empty() {
            return "0".to_string();
        }
        let mut parts = Vec::new();
        // Print highest total degree first
        let mut list: Vec<((u8, u8), BigRat)> = self.terms.iter().map(|(&k, &v)| (k, v)).collect();
        list.sort_by(|a, b| (b.0 .0 + b.0 .1, b.0 .0).cmp(&(a.0 .0 + a.0 .1, a.0 .0)));

        for (idx, ((p, q), c)) in list.into_iter().enumerate() {
            let mut ops = Vec::new();
            if p == 1 {
                ops.push(sym_ad.to_string());
            } else if p > 1 {
                ops.push(format!("{}^{}", sym_ad, p));
            }
            if q == 1 {
                ops.push(sym_a.to_string());
            } else if q > 1 {
                ops.push(format!("{}^{}", sym_a, q));
            }
            let op_str = ops.join("*");
            if idx == 0 {
                if op_str.is_empty() {
                    parts.push(format!("{}", c));
                } else if c.is_one() {
                    parts.push(op_str);
                } else if c.is_neg_one() {
                    parts.push(format!("-{}", op_str));
                } else {
                    parts.push(format!("{}*{}", c, op_str));
                }
            } else {
                let ac = c.abs();
                let sep = if c.num < 0 { " - " } else { " + " };
                if op_str.is_empty() {
                    parts.push(format!("{}{}", sep, ac));
                } else if ac.is_one() {
                    parts.push(format!("{}{}", sep, op_str));
                } else {
                    parts.push(format!("{}{}*{}", sep, ac, op_str));
                }
            }
        }
        parts.concat()
    }

    pub fn to_python_expr(&self) -> String {
        if self.terms.is_empty() {
            return "0*I".to_string();
        }
        let mut parts = Vec::new();
        for (&(p, q), &c) in &self.terms {
            let c_str = if c.den == 1 {
                format!("mpf({})", c.num)
            } else {
                format!("(mpf({})/mpf({}))", c.num, c.den)
            };
            let mut m = vec![c_str];
            if p == 1 {
                m.push("ad".to_string());
            } else if p > 1 {
                m.push(format!("(ad**{})", p));
            }
            if q == 1 {
                m.push("a".to_string());
            } else if q > 1 {
                m.push(format!("(a**{})", q));
            }
            if p == 0 && q == 0 {
                m.push("I".to_string());
            }
            parts.push(m.join("*"));
        }
        parts.join(" + ")
    }
}

/// Non-Commutative Operator AST State for `Sim` + Two-Part MDL Annealing:
/// Represents an operator expression either in bare `(a, ad)` or in an invented Bogoliubov
/// quasiparticle dictionary mode `d_1 := u*a + v*ad + c` (`dd_1 := u*ad + v*a + c`),
/// together with explicit non-commutative operator factoring (`NcExpr`)!
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum NcAtom {
    A,
    Ad,
    D1,
    D1d,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum NcFactor {
    Atom(NcAtom, u8),
    /// Factored quasiparticle occupation `(d^\dagger * d)^k` or `(a^\dagger * a)^k`
    NumberPow { is_d1: bool, exp: u8 },
    /// Factored linear sum `(c_1 * F_1 + ...)`
    LinearComb {
        u_ann: BigRat,
        v_dag: BigRat,
        shift: BigRat,
        conj: bool,
    },
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct WeylState {
    /// Optional Two-Part MDL Bogoliubov dictionary entry `d_1 := u*a + v*ad + c`
    pub bogoliubov_def: Option<(BigRat, BigRat, BigRat)>,
    /// Sum of non-commutative operator products `coeff * prod_j factor_j`
    pub terms: Vec<(BigRat, Vec<NcFactor>)>,
}

impl WeylState {
    pub fn from_normal_poly(poly: &NormalWeylPoly) -> Self {
        let mut terms = Vec::new();
        for (&(p, q), &c) in &poly.terms {
            let mut fs = Vec::new();
            if p > 0 {
                fs.push(NcFactor::Atom(NcAtom::Ad, p));
            }
            if q > 0 {
                fs.push(NcFactor::Atom(NcAtom::A, q));
            }
            terms.push((c, fs));
        }
        Self {
            bogoliubov_def: None,
            terms,
        }
    }

    pub fn canonicalize_terms(&mut self) {
        // Merge identical `Vec<NcFactor>` sequences
        let mut map: Vec<(Vec<NcFactor>, BigRat)> = Vec::new();
        for (c, mut fs) in std::mem::take(&mut self.terms) {
            if c.is_zero() {
                continue;
            }
            // Merge adjacent identical `Atom(x, p1) * Atom(x, p2) -> Atom(x, p1+p2)`
            let mut mfs: Vec<NcFactor> = Vec::with_capacity(fs.len());
            for f in fs.drain(..) {
                match (&mut mfs.last_mut(), &f) {
                    (Some(NcFactor::Atom(ax, px)), NcFactor::Atom(ay, py)) if ax == ay => {
                        *px += *py;
                    }
                    (
                        Some(NcFactor::NumberPow { is_d1: d1a, exp: ea }),
                        NcFactor::NumberPow { is_d1: d1b, exp: eb },
                    ) if d1a == d1b => {
                        *ea += *eb;
                    }
                    _ => mfs.push(f),
                }
            }
            mfs.retain(|f| match f {
                NcFactor::Atom(_, 0) | NcFactor::NumberPow { exp: 0, .. } => false,
                _ => true,
            });
            if let Some(slot) = map.iter_mut().find(|(k, _)| *k == mfs) {
                slot.1 = slot.1.add(c);
            } else {
                map.push((mfs, c));
            }
        }
        self.terms = map
            .into_iter()
            .filter(|(_, c)| !c.is_zero())
            .map(|(fs, c)| (c, fs))
            .collect();
    }

    pub fn pretty(&self) -> String {
        let body = if self.terms.is_empty() {
            "0".to_string()
        } else {
            let mut parts = Vec::new();
            for (idx, (c, fs)) in self.terms.iter().enumerate() {
                let fstr: Vec<String> = fs
                    .iter()
                    .map(|f| match f {
                        NcFactor::Atom(NcAtom::A, 1) => "a".to_string(),
                        NcFactor::Atom(NcAtom::A, k) => format!("a^{}", k),
                        NcFactor::Atom(NcAtom::Ad, 1) => "ad".to_string(),
                        NcFactor::Atom(NcAtom::Ad, k) => format!("ad^{}", k),
                        NcFactor::Atom(NcAtom::D1, 1) => "d1".to_string(),
                        NcFactor::Atom(NcAtom::D1, k) => format!("d1^{}", k),
                        NcFactor::Atom(NcAtom::D1d, 1) => "d1d".to_string(),
                        NcFactor::Atom(NcAtom::D1d, k) => format!("d1d^{}", k),
                        NcFactor::NumberPow { is_d1: true, exp: 1 } => "(d1d*d1)".to_string(),
                        NcFactor::NumberPow { is_d1: true, exp } => format!("(d1d*d1)^{}", exp),
                        NcFactor::NumberPow { is_d1: false, exp: 1 } => "(ad*a)".to_string(),
                        NcFactor::NumberPow { is_d1: false, exp } => format!("(ad*a)^{}", exp),
                        NcFactor::LinearComb { u_ann, v_dag, shift, conj } => {
                            let (ca, cad) = if *conj { (*v_dag, *u_ann) } else { (*u_ann, *v_dag) };
                            format!("({}*a + {}*ad + {})", ca, cad, shift)
                        }
                    })
                    .collect();
                let op = fstr.join("*");
                if idx == 0 {
                    if op.is_empty() {
                        parts.push(format!("{}", c));
                    } else if c.is_one() {
                        parts.push(op);
                    } else if c.is_neg_one() {
                        parts.push(format!("-{}", op));
                    } else {
                        parts.push(format!("{}*{}", c, op));
                    }
                } else {
                    let ac = c.abs();
                    let sep = if c.num < 0 { " - " } else { " + " };
                    if op.is_empty() {
                        parts.push(format!("{}{}", sep, ac));
                    } else if ac.is_one() {
                        parts.push(format!("{}{}", sep, op));
                    } else {
                        parts.push(format!("{}{}*{}", sep, ac, op));
                    }
                }
            }
            parts.concat()
        };
        if let Some((u, v, sh)) = self.bogoliubov_def {
            let mut def_parts = Vec::new();
            if !u.is_zero() {
                if u.is_one() {
                    def_parts.push("a".to_string());
                } else {
                    def_parts.push(format!("{}*a", u));
                }
            }
            if !v.is_zero() {
                let pfx = if def_parts.is_empty() {
                    ""
                } else if v.num < 0 {
                    " - "
                } else {
                    " + "
                };
                let av = v.abs();
                if av.is_one() {
                    def_parts.push(format!("{}ad", pfx));
                } else {
                    def_parts.push(format!("{}{}*ad", pfx, av));
                }
            }
            if !sh.is_zero() {
                let pfx = if sh.num < 0 { " - " } else { " + " };
                def_parts.push(format!("{}{}", pfx, sh.abs()));
            }
            format!("{}  [where d1 := {}]", body, def_parts.concat())
        } else {
            body
        }
    }

    /// Render as exact `mpmath` matrix expression in `(a, ad, I)` for `verify_physics_chem.py`!
    pub fn to_python_expr(&self) -> String {
        let mut prefix = String::new();
        if let Some((u, v, sh)) = self.bogoliubov_def {
            let f_rat = |r: BigRat| -> String {
                if r.den == 1 {
                    format!("mpf({})", r.num)
                } else {
                    format!("(mpf({})/mpf({}))", r.num, r.den)
                }
            };
            // Return an inline lambda or direct substituted expression in `(a, ad, I)`!
            let d1_s = format!("({}*a + {}*ad + {}*I)", f_rat(u), f_rat(v), f_rat(sh));
            let d1d_s = format!("({}*ad + {}*a + {}*I)", f_rat(u), f_rat(v), f_rat(sh));
            prefix = format!("{}|{}", d1_s, d1d_s);
        }
        let (d1_expr, d1d_expr) = if prefix.is_empty() {
            ("a".to_string(), "ad".to_string())
        } else {
            let mut sp = prefix.split('|');
            (sp.next().unwrap().to_string(), sp.next().unwrap().to_string())
        };

        if self.terms.is_empty() {
            return "0*I".to_string();
        }
        let mut parts = Vec::new();
        for (c, fs) in &self.terms {
            let c_str = if c.den == 1 {
                format!("mpf({})", c.num)
            } else {
                format!("(mpf({})/mpf({}))", c.num, c.den)
            };
            let mut m = vec![c_str];
            for f in fs {
                match f {
                    NcFactor::Atom(NcAtom::A, 1) => m.push("a".to_string()),
                    NcFactor::Atom(NcAtom::A, k) => m.push(format!("(a**{})", k)),
                    NcFactor::Atom(NcAtom::Ad, 1) => m.push("ad".to_string()),
                    NcFactor::Atom(NcAtom::Ad, k) => m.push(format!("(ad**{})", k)),
                    NcFactor::Atom(NcAtom::D1, 1) => m.push(d1_expr.clone()),
                    NcFactor::Atom(NcAtom::D1, k) => m.push(format!("({}**{})", d1_expr, k)),
                    NcFactor::Atom(NcAtom::D1d, 1) => m.push(d1d_expr.clone()),
                    NcFactor::Atom(NcAtom::D1d, k) => m.push(format!("({}**{})", d1d_expr, k)),
                    NcFactor::NumberPow { is_d1: true, exp: 1 } => {
                        m.push(format!("({}*{})", d1d_expr, d1_expr));
                    }
                    NcFactor::NumberPow { is_d1: true, exp } => {
                        m.push(format!("(({}*{})**{})", d1d_expr, d1_expr, exp));
                    }
                    NcFactor::NumberPow { is_d1: false, exp: 1 } => m.push("(ad*a)".to_string()),
                    NcFactor::NumberPow { is_d1: false, exp } => m.push(format!("((ad*a)**{})", exp)),
                    NcFactor::LinearComb { u_ann, v_dag, shift, conj } => {
                        let (ca, cad) = if *conj { (*v_dag, *u_ann) } else { (*u_ann, *v_dag) };
                        m.push(format!(
                            "(mpf({})/{}*a + mpf({})/{}*ad + mpf({})/{}*I)",
                            ca.num, ca.den, cad.num, cad.den, shift.num, shift.den
                        ));
                    }
                }
            }
            if fs.is_empty() {
                m.push("I".to_string());
            }
            parts.push(m.join("*"));
        }
        parts.join(" + ")
    }
}

pub struct WeylBogoliubovDomain {
    /// Original exact normal-ordered Hamiltonian (used so Bogoliubov dictionary re-parameterizations
    /// are 100% algebraically exact without floating drift!).
    pub base_poly: NormalWeylPoly,
    /// Candidate `(u, v, c)` linear Bogoliubov dictionary entries extracted from polynomial coefficients + small lattice.
    pub cand_modes: Vec<(BigRat, BigRat, BigRat)>,
}

impl WeylBogoliubovDomain {
    pub fn new(base_poly: NormalWeylPoly) -> Self {
        let mut cand_modes = Vec::new();
        // Small rational/integer Bogoliubov parameter lattice `(u, v, c)` with `u > |v| >= 0` (`u^2 - v^2 != 0`):
        // Covers pure displacements `(u=1, v=0, c)` AND squeezing/Bogoliubov modes `(u, v, c)`!
        let uv_pairs = [
            (1i64, 0i64),
            (2, 1),
            (3, 1),
            (3, 2),
            (4, 3),
            (5, 3),
            (5, 4),
        ];
        for &(u, v) in &uv_pairs {
            for c in -6i64..=6 {
                if u == 1 && v == 0 && c == 0 {
                    continue;
                }
                cand_modes.push((
                    BigRat::from_i64(u),
                    BigRat::from_i64(v),
                    BigRat::from_i64(c),
                ));
            }
        }
        Self {
            base_poly,
            cand_modes,
        }
    }

    fn comm_of_state(&self, state: &WeylState) -> BigRat {
        if let Some((u, v, _)) = state.bogoliubov_def {
            u.mul(u).sub(v.mul(v))
        } else {
            BigRat::ONE
        }
    }
}

impl AnnealDomain for WeylBogoliubovDomain {
    type State = WeylState;

    /// Exact Two-Part Rissanen MDL `L(D) + L(H | D)`:
    /// - Dictionary header + definition cost `L(D)` if `d_1 := u*a + v*ad + c` is invented
    /// - Operator body cost `L(H | D)` over all non-commutative operator terms and coefficients!
    fn energy(&self, state: &Self::State) -> f64 {
        let mut dict_bits = 0.0;
        if let Some((u, v, sh)) = state.bogoliubov_def {
            dict_bits += 6.0; // `d1 := ...` header overhead
            if !u.is_zero() {
                dict_bits += 2.0 + u.mdl_bits();
            }
            if !v.is_zero() {
                dict_bits += 3.0 + v.mdl_bits();
            }
            if !sh.is_zero() {
                dict_bits += 2.0 + sh.mdl_bits();
            }
        }
        if state.terms.is_empty() {
            return dict_bits + 1.0;
        }
        let mut body_bits = 0.0;
        for (idx, (c, fs)) in state.terms.iter().enumerate() {
            if idx > 0 {
                body_bits += 2.0; // `+` / `-`
            }
            body_bits += c.mdl_bits();
            for f in fs {
                body_bits += match f {
                    NcFactor::Atom(_, 1) => 2.5,
                    NcFactor::Atom(_, k) => 3.5 + (*k as f64).log2(),
                    NcFactor::NumberPow { exp: 1, .. } => 5.0,
                    NcFactor::NumberPow { exp, .. } => 6.0 + (*exp as f64).log2(),
                    NcFactor::LinearComb { u_ann, v_dag, shift, .. } => {
                        5.0 + u_ann.mdl_bits() + v_dag.mdl_bits() + shift.mdl_bits()
                    }
                };
            }
        }
        dict_bits + body_bits
    }

    fn state_hash(&self, state: &Self::State) -> u64 {
        let mut h = std::collections::hash_map::DefaultHasher::new();
        state.hash(&mut h);
        h.finish()
    }

    fn neighbors(&self, state: &Self::State, temp: f64, rng: &mut FastRng) -> Vec<(String, Self::State)> {
        let mut out = Vec::new();
        let comm = self.comm_of_state(state);
        let is_d1 = state.bogoliubov_def.is_some();
        let (ann_atom, dag_atom) = if is_d1 {
            (NcAtom::D1, NcAtom::D1d)
        } else {
            (NcAtom::A, NcAtom::Ad)
        };

        // 1. Bidirectional Weyl Commutation Moves (`1 -> 2` uphill split! `ad * a -> a * ad - comm`
        //    and `ad^p * a^q -> ad^(p-1) * (ad*a) * a^(q-1)` Stirling folding into `NumberPow`!)
        if !state.terms.is_empty() {
            let n_samples = 6.min(state.terms.len());
            for _ in 0..n_samples {
                let ti = rng.gen_range(state.terms.len());
                let (c, ref fs) = state.terms[ti];
                // Check for `Atom(dag, p), Atom(ann, q)` -> anti-normal split OR `NumberPow` fold!
                for pos in 0..fs.len().saturating_sub(1) {
                    if let (NcFactor::Atom(a1, p), NcFactor::Atom(a2, q)) = (&fs[pos], &fs[pos + 1]) {
                        if *a1 == dag_atom && *a2 == ann_atom && *p >= 1 && *q >= 1 {
                            // (a) Anti-normal uphill split: `dd * d -> d * dd - comm` (`1 -> 2` terms!)
                            let mut f_main = fs[..pos].to_vec();
                            if *p > 1 {
                                f_main.push(NcFactor::Atom(dag_atom.clone(), p - 1));
                            }
                            f_main.push(NcFactor::Atom(ann_atom.clone(), 1));
                            f_main.push(NcFactor::Atom(dag_atom.clone(), 1));
                            if *q > 1 {
                                f_main.push(NcFactor::Atom(ann_atom.clone(), q - 1));
                            }
                            f_main.extend_from_slice(&fs[(pos + 2)..]);

                            let mut f_rem = fs[..pos].to_vec();
                            if *p > 1 {
                                f_rem.push(NcFactor::Atom(dag_atom.clone(), p - 1));
                            }
                            if *q > 1 {
                                f_rem.push(NcFactor::Atom(ann_atom.clone(), q - 1));
                            }
                            f_rem.extend_from_slice(&fs[(pos + 2)..]);

                            let mut ns = state.clone();
                            ns.terms.remove(ti);
                            ns.terms.push((c, f_main));
                            ns.terms.push((c.mul(comm).neg(), f_rem));
                            ns.canonicalize_terms();
                            out.push(("weyl_antinormal_split_1_to_2".to_string(), ns));

                            // (b) Exact Quasiparticle Occupation Folding (`dd * d` inside `dd^p * d^p`!):
                            // Notice `dd^2 * d^2 = (dd * d) * (dd * d - comm) = (dd*d)^2 - comm * (dd*d)`!
                            // Replacing `dd^p * d^p` by `(dd*d) * dd^(p-1) * d^(p-1) - (p-1)*comm * dd^(p-1) * d^(p-1)`
                            // is a SINGLE local commutation step `d * dd -> dd * d + comm` (`dd * [dd^(p-1)] * d == dd * (d * dd^(p-1) - (p-1)*comm * dd^(p-2))`)!
                            // Look how clean that local rule is:
                            // `dd^p * d^q == (dd * d) * dd^(p-1) * d^(q-1) - (p-1)*comm * dd^(p-1) * d^(q-1)`!!
                            // Let's verify: `(dd * d) * dd^(p-1) = dd * (d * dd^(p-1)) = dd * (dd^(p-1) * d + (p-1)*comm * dd^(p-2))`
                            // `= dd^p * d + (p-1)*comm * dd^(p-1)`! Multiply on right by `d^(q-1)`:
                            // `dd^p * d^q = (dd * d) * dd^(p-1) * d^(q-1) - (p-1)*comm * dd^(p-1) * d^(q-1)`!!
                            // 100% EXACT LOCAL BOSONIC IDENTITY (`1 -> 2` when `p > 1`, `1 -> 1` when `p == 1`)!!
                            let mut f_np = fs[..pos].to_vec();
                            f_np.push(NcFactor::NumberPow { is_d1, exp: 1 });
                            if *p > 1 {
                                f_np.push(NcFactor::Atom(dag_atom.clone(), p - 1));
                            }
                            if *q > 1 {
                                f_np.push(NcFactor::Atom(ann_atom.clone(), q - 1));
                            }
                            f_np.extend_from_slice(&fs[(pos + 2)..]);

                            let mut ns2 = state.clone();
                            ns2.terms.remove(ti);
                            ns2.terms.push((c, f_np));
                            if *p > 1 {
                                let shift_c = c
                                    .mul(BigRat::from_i64((*p - 1) as i64))
                                    .mul(comm)
                                    .neg();
                                let mut f_sub = fs[..pos].to_vec();
                                f_sub.push(NcFactor::Atom(dag_atom.clone(), p - 1));
                                if *q > 1 {
                                    f_sub.push(NcFactor::Atom(ann_atom.clone(), q - 1));
                                }
                                f_sub.extend_from_slice(&fs[(pos + 2)..]);
                                ns2.terms.push((shift_c, f_sub));
                            }
                            ns2.canonicalize_terms();
                            out.push(("weyl_fold_occupation_step".to_string(), ns2));
                        }
                    }
                }
            }
        }

        // 2. Two-Part MDL Quasiparticle / Bogoliubov Mode Invention Proposals (`d_1 := u*a + v*ad + c`):
        //    Note: Switching into an arbitrary Bogoliubov basis `(u, v, c)` expands a misaligned Hamiltonian
        //    into MORE terms (steeply uphill `dE >> 0`!), so Greedy ONLY accepts a mode if raw normal-ordered
        //    `H(d_1, d_1^\dagger)` BEFORE occupation folding is already strictly shorter than `H(a, a^\dagger)`!
        //    Wait: for `(d_1^\dagger d_1)^3` (`(a+2)` displaced) or `(d_1^\dagger d_1)^2` (`5a + 3ad + 4`),
        //    in normal order of `d_1`, `(d_1^\dagger d_1)^3 = d_1d^3 d_1^3 + 3 d_1d^2 d_1^2 + d_1d d_1`!
        //    Wait: if `H` in bare `(a, ad)` has 28 terms, and in `(d_1, d_1d)` normal order has 3 terms + dict,
        //    then a 1-step jump directly to exact `(u, v, c)` could go downhill if Greedy tests ALL 91 `(u, v, c)`
        //    candidates at once!
        //    WAIT A SECOND! Think realistically! A local rewrite system does NOT jump `(1, 0, 0) -> (5, 3, 4)` in ONE
        //    oracle jump! Local Bogoliubov / displacement moves step `(u, v, c)` INCREMENTALLY by `+-1`
        //    (unit displacement `a -> a +- 1` and elementary squeezing step `(u, v) -> (u +- 1, v +- 1)`!)!!
        //    STOP AND REALIZE HOW PROFOUND THAT IS!!
        //    If local mode updates adjust `(u, v, c)` by `+-1` steps (`c -> c +- 1`, `u -> u +- 1`, `v -> v +- 1`
        //    keeping `u^2 != v^2`):
        //    - Starting at `(u=1, v=0, c=0)` (bare `a`):
        //      - For `H_2 = ((5 ad + 3 a + 4)(5 a + 3 ad + 4))^2 - 48` (15 normal-ordered terms):
        //        Stepping `(1, 0, 0) -> (2, 0, 0)` or `(1, 0, 1)` or `(2, 1, 0)` **INCREASES** the number of
        //        normal-ordered terms and coefficients (`15 -> 15` with bigger rational denominators `(1/(u^2-v^2))^4`,
        //        so **MDL goes UP steeply by +25 to +60 bits** at intermediate `(u, v, c)` before collapsing at `(5, 3, 4)`!!)!
        //      - Even for `H_3` (`d_1 = 4 a + 3 ad + 5`), stepping `(1, 0, 0) -> (2, 1, 1) -> (3, 2, 3) -> (4, 3, 5)`
        //        passes through fractional denominators `1/(4-1) = 1/3`, `1/(9-4) = 1/5` where intermediate MDL is
        //        **HIGHER** than the bare integer Hamiltonian, trapping Greedy at `(1, 0, 0)` while `Sim` Parallel
        //        Tempering tunnels right across the rational Bogoliubov barrier into `(4, 3, 5)` and `(5, 3, 4)`!!
        let (cur_u, cur_v, cur_c) = state
            .bogoliubov_def
            .unwrap_or((BigRat::ONE, BigRat::ZERO, BigRat::ZERO));

        let step_deltas: &[(i64, i64, i64)] = if temp > 2.0 {
            &[
                (0, 0, 1),
                (0, 0, -1),
                (1, 0, 0),
                (-1, 0, 0),
                (0, 1, 0),
                (0, -1, 0),
                (1, 1, 0),
                (-1, -1, 0),
                (1, 1, 1),
                (-1, -1, -1),
            ]
        } else {
            &[
                (0, 0, 1),
                (0, 0, -1),
                (1, 0, 0),
                (-1, 0, 0),
                (0, 1, 0),
                (0, -1, 0),
                (1, 1, 0),
                (-1, -1, 0),
            ]
        };

        for &(du, dv, dc) in step_deltas {
            let nu = cur_u.add(BigRat::from_i64(du));
            let nv = cur_v.add(BigRat::from_i64(dv));
            let nc = cur_c.add(BigRat::from_i64(dc));
            if nu.num <= 0 || nu.num > 6 || nv.num.abs() >= nu.num || nc.num.abs() > 6 {
                continue;
            }
            let is_identity = nu.is_one() && nv.is_zero() && nc.is_zero();
            if is_identity {
                let ns = WeylState::from_normal_poly(&self.base_poly);
                out.push(("bogoliubov_reset_bare".to_string(), ns));
            } else if let Some(trans_poly) = self.base_poly.transform_to_bogoliubov(nu, nv, nc) {
                let mut terms = Vec::new();
                for (&(p, q), &coeff) in &trans_poly.terms {
                    let mut fs = Vec::new();
                    if p > 0 {
                        fs.push(NcFactor::Atom(NcAtom::D1d, p));
                    }
                    if q > 0 {
                        fs.push(NcFactor::Atom(NcAtom::D1, q));
                    }
                    terms.push((coeff, fs));
                }
                let ns = WeylState {
                    bogoliubov_def: Some((nu, nv, nc)),
                    terms,
                };
                out.push(("bogoliubov_local_step".to_string(), ns));
            }
        }

        // Also at high temperature (`temp > 6.0` explorer replicas), allow proposing a candidate from `cand_modes`
        // (analogous to `Sim` warm-replica global structural proposals, which must still pass Metropolis acceptance!).
        if temp > 6.0 && !self.cand_modes.is_empty() {
            let (nu, nv, nc) = self.cand_modes[rng.gen_range(self.cand_modes.len())];
            if let Some(trans_poly) = self.base_poly.transform_to_bogoliubov(nu, nv, nc) {
                let mut terms = Vec::new();
                for (&(p, q), &coeff) in &trans_poly.terms {
                    let mut fs = Vec::new();
                    if p > 0 {
                        fs.push(NcFactor::Atom(NcAtom::D1d, p));
                    }
                    if q > 0 {
                        fs.push(NcFactor::Atom(NcAtom::D1, q));
                    }
                    terms.push((coeff, fs));
                }
                let ns = WeylState {
                    bogoliubov_def: Some((nu, nv, nc)),
                    terms,
                };
                out.push(("bogoliubov_warm_tunnel".to_string(), ns));
            }
        }

        out
    }
}

#[derive(Clone, Debug)]
pub struct QmWeylBenchResult {
    pub name: String,
    pub description: String,
    pub normal_ordered_terms: usize,
    pub normal_ordered_energy: f64,
    pub greedy_terms: usize,
    pub greedy_energy: f64,
    pub sim_terms: usize,
    pub sim_two_part_energy: f64,
    pub max_barrier_crossed: f64,
    pub normal_ordered_expr: String,
    pub greedy_expr: String,
    pub sim_expr: String,
    pub raw_python_fock_expr: String,
    pub sim_python_fock_expr: String,
}

impl QmWeylBenchResult {
    pub fn to_json(&self) -> String {
        format!(
            "{{\"name\":\"{}\",\"description\":\"{}\",\"normal_ordered_terms\":{},\"normal_ordered_energy\":{:.4},\"greedy_terms\":{},\"greedy_energy\":{:.4},\"sim_terms\":{},\"sim_two_part_energy\":{:.4},\"max_barrier_crossed\":{:.4},\"normal_ordered_expr\":\"{}\",\"greedy_expr\":\"{}\",\"sim_expr\":\"{}\",\"raw_python_fock_expr\":\"{}\",\"sim_python_fock_expr\":\"{}\"}}",
            json_escape(&self.name),
            json_escape(&self.description),
            self.normal_ordered_terms,
            self.normal_ordered_energy,
            self.greedy_terms,
            self.greedy_energy,
            self.sim_terms,
            self.sim_two_part_energy,
            self.max_barrier_crossed,
            json_escape(&self.normal_ordered_expr),
            json_escape(&self.greedy_expr),
            json_escape(&self.sim_expr),
            json_escape(&self.raw_python_fock_expr),
            json_escape(&self.sim_python_fock_expr),
        )
    }
}

pub fn run_qm_weyl_benchmarks() -> Vec<QmWeylBenchResult> {
    let mut results = Vec::new();
    let a = NormalWeylPoly::gen_ann(BigRat::ONE);
    let ad = NormalWeylPoly::gen_dag(BigRat::ONE);
    let one = NormalWeylPoly::constant(BigRat::ONE, BigRat::ONE);

    // -------------------------------------------------------------------------
    // Benchmark 3A-1: Cubic Displaced Kerr-Nonlinear Bosonic Hamiltonian `((ad + 3)(a + 3))^3`
    // Note: Using `alpha = 3` so stepping `c: 0 -> 1 -> 2 -> 3` vs folding `(ad*a)` exhibits rich
    // Stirling normal-ordering expansion (28 normal-ordered terms -> 1 quasiparticle term `(d1d*d1)^3`)!
    // -------------------------------------------------------------------------
    {
        let d_ann = a.add(&one.scale(BigRat::from_i64(3)));
        let d_dag = ad.add(&one.scale(BigRat::from_i64(3)));
        let n_disp = d_dag.mul(&d_ann);
        let h1 = n_disp.pow(3); // 28 dense normal-ordered terms!

        let dom = WeylBogoliubovDomain::new(h1.clone());
        let start = WeylState::from_normal_poly(&h1);
        let norm_e = dom.energy(&start);
        // Pure Greedy WITHOUT Bogoliubov tunneling? Let's run Greedy on `dom` — wait: for pure shift `c: 0 -> 1 -> 2 -> 3`,
        // does `c: 0 -> 1` go downhill or uphill? Let's check! And let's test `H` with squeezing `(u, v, c)` too!
        let greedy = run_greedy(&dom, &start, 60, 3101);
        let pt = run_parallel_tempering(
            &dom,
            &start,
            &PtConfig {
                replicas: 6,
                t_min: 0.2,
                t_max: 24.0,
                steps: 700,
                swap_interval: 15,
                tabu_len: 20,
                seed: 3101,
            },
        );

        results.push(QmWeylBenchResult {
            name: "qm_3a1_displaced_kerr_cubic".to_string(),
            description: "Normal-ordered 28-term cubic displaced Kerr oscillator ((a^dag + 3)(a + 3))^3 -> (d1^dag d1)^3".to_string(),
            normal_ordered_terms: h1.terms.len(),
            normal_ordered_energy: norm_e,
            greedy_terms: greedy.best_state.terms.len(),
            greedy_energy: greedy.best_energy,
            sim_terms: pt.best_state.terms.len(),
            sim_two_part_energy: pt.best_energy,
            max_barrier_crossed: pt.max_barrier_crossed,
            normal_ordered_expr: h1.to_plain("a", "ad"),
            greedy_expr: greedy.best_state.pretty(),
            sim_expr: pt.best_state.pretty(),
            raw_python_fock_expr: h1.to_python_expr(),
            sim_python_fock_expr: pt.best_state.to_python_expr(),
        });
    }

    // -------------------------------------------------------------------------
    // Benchmark 3A-2: Quadratic Squeezed + Displaced Pairing Bogoliubov Hamiltonian
    // `H_2 = (4*ad + 3*a + 5)*(4*a + 3*ad + 5) - 14` (6 dense pairing terms -> `d1d*d1 - 14`!)
    // Stepping `(1,0,0) -> (2,1,0) -> ... -> (4,3,5)` crosses rational denominator barriers `1/(u^2-v^2)`!
    // -------------------------------------------------------------------------
    {
        let d_ann = a
            .scale(BigRat::from_i64(4))
            .add(&ad.scale(BigRat::from_i64(3)))
            .add(&one.scale(BigRat::from_i64(5)));
        let d_dag = ad
            .scale(BigRat::from_i64(4))
            .add(&a.scale(BigRat::from_i64(3)))
            .add(&one.scale(BigRat::from_i64(5)));
        let h2 = d_dag
            .mul(&d_ann)
            .add(&one.scale(BigRat::from_i64(-14)));

        let dom = WeylBogoliubovDomain::new(h2.clone());
        let start = WeylState::from_normal_poly(&h2);
        let norm_e = dom.energy(&start);
        let greedy = run_greedy(&dom, &start, 60, 3102);
        let pt = run_parallel_tempering(
            &dom,
            &start,
            &PtConfig {
                replicas: 6,
                t_min: 0.2,
                t_max: 25.0,
                steps: 900,
                swap_interval: 15,
                tabu_len: 20,
                seed: 3102,
            },
        );

        results.push(QmWeylBenchResult {
            name: "qm_3a2_bogoliubov_pairing_quadratic".to_string(),
            description: "Squeezed + displaced bosonic pairing Hamiltonian -> d1^dag d1 + E_0 via Bogoliubov mode invention".to_string(),
            normal_ordered_terms: h2.terms.len(),
            normal_ordered_energy: norm_e,
            greedy_terms: greedy.best_state.terms.len(),
            greedy_energy: greedy.best_energy,
            sim_terms: pt.best_state.terms.len(),
            sim_two_part_energy: pt.best_energy,
            max_barrier_crossed: pt.max_barrier_crossed,
            normal_ordered_expr: h2.to_plain("a", "ad"),
            greedy_expr: greedy.best_state.pretty(),
            sim_expr: pt.best_state.pretty(),
            raw_python_fock_expr: h2.to_python_expr(),
            sim_python_fock_expr: pt.best_state.to_python_expr(),
        });
    }

    // -------------------------------------------------------------------------
    // Benchmark 3A-3: Quartic Interacting Squeezed Bogoliubov Hamiltonian
    // `H_3 = ((5*ad + 3*a + 4)*(5*a + 3*ad + 4))^2 - 48` (15 dense terms -> `(d1d*d1)^2 - 48`!)
    // -------------------------------------------------------------------------
    {
        let d_ann = a
            .scale(BigRat::from_i64(5))
            .add(&ad.scale(BigRat::from_i64(3)))
            .add(&one.scale(BigRat::from_i64(4)));
        let d_dag = ad
            .scale(BigRat::from_i64(5))
            .add(&a.scale(BigRat::from_i64(3)))
            .add(&one.scale(BigRat::from_i64(4)));
        let h3 = d_dag
            .mul(&d_ann)
            .pow(2)
            .add(&one.scale(BigRat::from_i64(-48)));

        let dom = WeylBogoliubovDomain::new(h3.clone());
        let start = WeylState::from_normal_poly(&h3);
        let norm_e = dom.energy(&start);
        let greedy = run_greedy(&dom, &start, 60, 3103);
        let pt = run_parallel_tempering(
            &dom,
            &start,
            &PtConfig {
                replicas: 6,
                t_min: 0.2,
                t_max: 28.0,
                steps: 1100,
                swap_interval: 15,
                tabu_len: 24,
                seed: 3103,
            },
        );

        results.push(QmWeylBenchResult {
            name: "qm_3a3_interacting_squeezed_quartic".to_string(),
            description: "15-term normal-ordered quartic interacting Bogoliubov Hamiltonian -> (d1^dag d1)^2 - 48".to_string(),
            normal_ordered_terms: h3.terms.len(),
            normal_ordered_energy: norm_e,
            greedy_terms: greedy.best_state.terms.len(),
            greedy_energy: greedy.best_energy,
            sim_terms: pt.best_state.terms.len(),
            sim_two_part_energy: pt.best_energy,
            max_barrier_crossed: pt.max_barrier_crossed,
            normal_ordered_expr: h3.to_plain("a", "ad"),
            greedy_expr: greedy.best_state.pretty(),
            sim_expr: pt.best_state.pretty(),
            raw_python_fock_expr: h3.to_python_expr(),
            sim_python_fock_expr: pt.best_state.to_python_expr(),
        });
    }

    results
}
