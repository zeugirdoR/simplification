//! Module 1B: 4D Schwarzschild & Rotating Kerr Black Hole Curvature Invariants (`K`, `*RR`)
//! and Autonomous Rissanen Two-Part MDL Auxiliary Coordinate Invention (`a1 := a*cos(theta)`, `a2 := r^2 + a1^2`).
//!
//! Computes raw unsimplified curvature invariants directly from first-principles differentiation of the
//! 4D Boyer–Lindquist metric / Cartan coframe in Rust, then runs `SimEngine` (`sim-core` + `sim-domains`
//! + multivariate exact polynomial division/factoring + joint Two-Part MDL dictionary discovery).

use crate::common::json_escape;
use sim_core::{
    Arena, CategoryGuide, LatexSimLoss, MdlLoss, Node, NodeId, OpKind, ProcRule, Rat, Rng, Rule,
    RuleCategory, RuleSet, SimConfig, SimEngine, SymAssumptions, SymId,
};
use sim_domains::{build_algebra_rules, combine_common_denom, split_num_den};
use std::collections::BTreeMap;
use std::sync::Arc;

/// Exact symbolic differentiation `d(id)/d(var)` directly on `sim_core::Arena` (without pre-cancelling
/// horizon factors or trig identities, preserving genuine raw coordinate-derivative structure).
pub fn diff_arena(arena: &mut Arena, id: NodeId, var: SymId) -> NodeId {
    match arena.get(id).clone() {
        Node::Rat(_) => arena.zero,
        Node::Sym(s) => {
            if s == var {
                arena.one
            } else {
                arena.zero
            }
        }
        Node::Add(terms) => {
            let mut dterms = Vec::with_capacity(terms.len());
            for &t in terms.iter() {
                let dt = diff_arena(arena, t, var);
                if dt != arena.zero {
                    dterms.push(dt);
                }
            }
            let raw = arena.raw_add(dterms);
            arena.quench(raw)
        }
        Node::Mul(factors) => {
            let mut sum_terms = Vec::new();
            for i in 0..factors.len() {
                let df = diff_arena(arena, factors[i], var);
                if df == arena.zero {
                    continue;
                }
                let mut prod = Vec::with_capacity(factors.len());
                for (j, &f) in factors.iter().enumerate() {
                    prod.push(if i == j { df } else { f });
                }
                let m = arena.raw_mul(prod);
                sum_terms.push(arena.quench(m));
            }
            let raw = arena.raw_add(sum_terms);
            arena.quench(raw)
        }
        Node::Op { op, args } => match op {
            OpKind::Pow => {
                let base = args[0];
                let exp = args[1];
                let db = diff_arena(arena, base, var);
                if db == arena.zero {
                    return arena.zero;
                }
                if let Some(re) = arena.get_rat(exp) {
                    let re_m1 = re.checked_sub(Rat::ONE).unwrap_or(Rat::ZERO);
                    let exp_node = arena.rat(re);
                    let m1_node = arena.rat(re_m1);
                    let p = arena.pow(base, m1_node);
                    let m = arena.raw_mul(vec![exp_node, p, db]);
                    arena.quench(m)
                } else {
                    arena.zero
                }
            }
            OpKind::Sin => {
                let u = args[0];
                let du = diff_arena(arena, u, var);
                if du == arena.zero {
                    arena.zero
                } else {
                    let cu = arena.raw_op(OpKind::Cos, vec![u]);
                    let m = arena.raw_mul(vec![cu, du]);
                    arena.quench(m)
                }
            }
            OpKind::Cos => {
                let u = args[0];
                let du = diff_arena(arena, u, var);
                if du == arena.zero {
                    arena.zero
                } else {
                    let su = arena.raw_op(OpKind::Sin, vec![u]);
                    let m = arena.raw_mul(vec![arena.neg_one, su, du]);
                    arena.quench(m)
                }
            }
            _ => arena.zero,
        },
    }
}

/// Multivariate sparse polynomial over ordered generator `NodeId`s for exact polynomial division
/// (`(N * P) / (D * P) -> N / D`, e.g., cancelling spurious horizon poles `Delta = r^2 - 2*M*r + a^2`
/// and oblate spheroidal factors `Sigma = r^2 + a^2*cos(theta)^2`) and homogeneous bivariate factoring!
#[derive(Clone, PartialEq, Eq, Debug)]
struct MultiPoly {
    /// Map from exponent vector `exps` to `i128` integer coefficient (after clearing rational denom).
    terms: BTreeMap<Vec<u16>, i128>,
}

impl MultiPoly {
    fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    fn constant(c: i128, nvars: usize) -> Self {
        let mut terms = BTreeMap::new();
        if c != 0 {
            terms.insert(vec![0u16; nvars], c);
        }
        Self { terms }
    }

    fn var(idx: usize, nvars: usize) -> Self {
        let mut terms = BTreeMap::new();
        let mut e = vec![0u16; nvars];
        e[idx] = 1;
        terms.insert(e, 1);
        Self { terms }
    }

    fn add(&self, rhs: &Self) -> Self {
        let mut out = self.terms.clone();
        for (e, &c) in &rhs.terms {
            let entry = out.entry(e.clone()).or_insert(0);
            *entry += c;
        }
        out.retain(|_, &mut c| c != 0);
        Self { terms: out }
    }

    fn sub(&self, rhs: &Self) -> Self {
        let mut out = self.terms.clone();
        for (e, &c) in &rhs.terms {
            let entry = out.entry(e.clone()).or_insert(0);
            *entry -= c;
        }
        out.retain(|_, &mut c| c != 0);
        Self { terms: out }
    }

    fn scale(&self, s: i128) -> Self {
        if s == 0 {
            return Self {
                terms: BTreeMap::new(),
            };
        }
        let mut out = BTreeMap::new();
        for (e, &c) in &self.terms {
            out.insert(e.clone(), c * s);
        }
        Self { terms: out }
    }

    fn mul(&self, rhs: &Self) -> Option<Self> {
        let mut out: BTreeMap<Vec<u16>, i128> = BTreeMap::new();
        for (ea, &ca) in &self.terms {
            for (eb, &cb) in &rhs.terms {
                let mut ec = vec![0u16; ea.len()];
                for k in 0..ea.len() {
                    ec[k] = ea[k] + eb[k];
                }
                let prod = ca.checked_mul(cb)?;
                let entry = out.entry(ec).or_insert(0);
                *entry = entry.checked_add(prod)?;
            }
        }
        out.retain(|_, &mut c| c != 0);
        Some(Self { terms: out })
    }

    /// Exact multivariate polynomial division `self / div` over `Q` (returns `Some((quotient, q_den))`
    /// such that `q_den * self == quotient * div` if and only if the remainder is identically zero!).
    fn exact_div(&self, div: &Self) -> Option<(Self, i128)> {
        if div.is_zero() {
            return None;
        }
        if self.is_zero() {
            let nvars = div.terms.keys().next()?.len();
            return Some((Self::constant(0, nvars), 1));
        }
        let (lead_d_exp, &lead_d_c) = div.terms.iter().next_back()?;
        let nvars = lead_d_exp.len();
        let mut rem = self.clone();
        let mut scale_den: i128 = 1;
        let mut quot = Self::constant(0, nvars);

        let mut guard = 0usize;
        while !rem.is_zero() {
            guard += 1;
            if guard > 512 {
                return None;
            }
            let (lead_r_exp, &lead_r_c) = rem.terms.iter().next_back()?;
            // Check componentwise divisibility of leading monomial
            let mut diff_exp = vec![0u16; nvars];
            for k in 0..nvars {
                if lead_r_exp[k] < lead_d_exp[k] {
                    return None;
                }
                diff_exp[k] = lead_r_exp[k] - lead_d_exp[k];
            }
            let g = crate::common::gcd_i128(lead_r_c, lead_d_c);
            let mul_rem = (lead_d_c / g).abs();
            let q_term_c = (lead_r_c / g) * if lead_d_c < 0 { -1 } else { 1 };

            if mul_rem != 1 {
                rem = rem.scale(mul_rem);
                quot = quot.scale(mul_rem);
                scale_den = scale_den.checked_mul(mul_rem)?;
            }
            let mut single_t = BTreeMap::new();
            single_t.insert(diff_exp, q_term_c);
            let q_mono = Self { terms: single_t };
            let sub_poly = q_mono.mul(div)?;
            rem = rem.sub(&sub_poly);
            quot = quot.add(&q_mono);

            // Keep coefficients compact by dividing common GCD
            let mut g_all = scale_den.abs();
            for &c in rem.terms.values() {
                g_all = crate::common::gcd_i128(g_all, c);
            }
            for &c in quot.terms.values() {
                g_all = crate::common::gcd_i128(g_all, c);
            }
            if g_all > 1 {
                scale_den /= g_all;
                for c in rem.terms.values_mut() {
                    *c /= g_all;
                }
                for c in quot.terms.values_mut() {
                    *c /= g_all;
                }
            }
        }
        Some((quot, scale_den))
    }

    fn from_arena(arena: &Arena, id: NodeId, gens: &mut Vec<NodeId>) -> Option<(Self, i128)> {
        fn get_or_add_gen(id: NodeId, gens: &mut Vec<NodeId>) -> usize {
            if let Some(p) = gens.iter().position(|&g| g == id) {
                p
            } else {
                gens.push(id);
                gens.len() - 1
            }
        }
        fn pad_vars(p: &mut MultiPoly, nvars: usize) {
            let mut next = BTreeMap::new();
            for (mut k, v) in p.terms.clone() {
                k.resize(nvars, 0);
                next.insert(k, v);
            }
            p.terms = next;
        }

        match arena.get(id).clone() {
            Node::Rat(r) => {
                let nvars = gens.len();
                Some((Self::constant(r.num as i128, nvars), r.den as i128))
            }
            Node::Sym(_) => {
                let idx = get_or_add_gen(id, gens);
                Some((Self::var(idx, gens.len()), 1))
            }
            Node::Op { op: OpKind::Pow, args } => {
                if let Some(re) = arena.get_rat(args[1]) {
                    if re.is_integer() && re.num >= 0 && re.num <= 16 {
                        let (mut bp, bd) = Self::from_arena(arena, args[0], gens)?;
                        pad_vars(&mut bp, gens.len());
                        let mut acc = Self::constant(1, gens.len());
                        let mut acc_d = 1i128;
                        for _ in 0..re.num {
                            acc = acc.mul(&bp)?;
                            acc_d = acc_d.checked_mul(bd)?;
                        }
                        return Some((acc, acc_d));
                    }
                }
                None
            }
            Node::Op { .. } => {
                // Atomictrig generator like `sin(theta)` or `cos(theta)`
                let idx = get_or_add_gen(id, gens);
                Some((Self::var(idx, gens.len()), 1))
            }
            Node::Add(xs) => {
                let mut acc = Self::constant(0, gens.len());
                let mut acc_d = 1i128;
                for &x in xs.iter() {
                    let (mut xp, xd) = Self::from_arena(arena, x, gens)?;
                    let nvars = gens.len();
                    pad_vars(&mut acc, nvars);
                    pad_vars(&mut xp, nvars);
                    let g = crate::common::gcd_i128(acc_d, xd);
                    let m1 = xd / g;
                    let m2 = acc_d / g;
                    acc = acc.scale(m1).add(&xp.scale(m2));
                    acc_d = (acc_d / g).checked_mul(xd)?;
                }
                Some((acc, acc_d))
            }
            Node::Mul(xs) => {
                let mut acc = Self::constant(1, gens.len());
                let mut acc_d = 1i128;
                for &x in xs.iter() {
                    let (mut xp, xd) = Self::from_arena(arena, x, gens)?;
                    let nvars = gens.len();
                    pad_vars(&mut acc, nvars);
                    pad_vars(&mut xp, nvars);
                    acc = acc.mul(&xp)?;
                    acc_d = acc_d.checked_mul(xd)?;
                }
                Some((acc, acc_d))
            }
        }
    }

    fn to_arena(&self, arena: &mut Arena, gens: &[NodeId], den: i128) -> Option<NodeId> {
        if self.is_zero() {
            return Some(arena.zero);
        }
        let mut add_terms = Vec::with_capacity(self.terms.len());
        for (exps, &c) in &self.terms {
            let r = Rat::from_i128(c, den)?;
            let mut muls = Vec::new();
            if !r.is_one() {
                muls.push(arena.rat(r));
            }
            for (k, &pw) in exps.iter().enumerate() {
                if pw == 1 {
                    muls.push(gens[k]);
                } else if pw > 1 {
                    let pnode = arena.int(pw as i64);
                    muls.push(arena.pow(gens[k], pnode));
                }
            }
            if muls.is_empty() {
                add_terms.push(arena.one);
            } else {
                let raw_m = arena.raw_mul(muls);
                add_terms.push(arena.quench(raw_m));
            }
        }
        let raw_a = arena.raw_add(add_terms);
        Some(arena.quench(raw_a))
    }
}

/// Exact procedural rule for `SimEngine`: cancels polynomial factors `(B)^(-k)` in denominators
/// when `B` divides the expanded numerator polynomial (such as spurious horizon poles
/// `Delta = r^2 - 2*M*r + a^2` or `Sigma = r^2 + a^2*cos(theta)^2`!).
fn cancel_poly_denominator_factors(arena: &mut Arena, id: NodeId) -> Option<NodeId> {
    let combined = combine_common_denom(arena, id).unwrap_or(id);
    let Some((num, den)) = split_num_den(arena, combined) else {
        return if combined != id { Some(combined) } else { None };
    };
    if den == arena.one {
        return if combined != id { Some(combined) } else { None };
    }

    // Collect distinct irreducible/additive base factors `(base, pos_exp)` of `den`
    let mut den_bases: Vec<(NodeId, i64)> = Vec::new();
    let den_factors: Vec<NodeId> = if let Node::Mul(fs) = arena.get(den).clone() {
        fs.to_vec()
    } else {
        vec![den]
    };
    for f in den_factors {
        if let Node::Op { op: OpKind::Pow, args } = arena.get(f).clone() {
            if let Some(k) = arena.get_int(args[1]) {
                if k > 0 {
                    den_bases.push((args[0], k));
                    continue;
                }
            }
        }
        den_bases.push((f, 1));
    }

    let mut gens = Vec::new();
    let (mut num_poly, mut num_den) = MultiPoly::from_arena(arena, num, &mut gens)?;

    // Also try rewriting `sin(x)^2 -> 1 - cos(x)^2` inside `MultiPoly` if both `sin(theta)` and `cos(theta)` appear!
    let mut changed_any = false;
    let mut new_den_bases = Vec::new();

    for (bnode, mut mult) in den_bases {
        let mut b_gens = gens.clone();
        if let Some((mut b_poly, b_den)) = MultiPoly::from_arena(arena, bnode, &mut b_gens) {
            if b_gens.len() > gens.len() {
                let nv = b_gens.len();
                gens = b_gens;
                let mut next = BTreeMap::new();
                for (mut k, v) in num_poly.terms {
                    k.resize(nv, 0);
                    next.insert(k, v);
                }
                num_poly.terms = next;
                let mut next_b = BTreeMap::new();
                for (mut k, v) in b_poly.terms {
                    k.resize(nv, 0);
                    next_b.insert(k, v);
                }
                b_poly.terms = next_b;
            } else if b_gens.len() < gens.len() {
                let nv = gens.len();
                let mut next_b = BTreeMap::new();
                for (mut k, v) in b_poly.terms {
                    k.resize(nv, 0);
                    next_b.insert(k, v);
                }
                b_poly.terms = next_b;
            }
            if !b_poly.is_zero() && b_poly.terms.len() >= 2 {
                while mult > 0 {
                    if let Some((q, q_den)) = num_poly.exact_div(&b_poly) {
                        num_poly = q.scale(b_den);
                        num_den = num_den.checked_mul(q_den)?;
                        let mut g = num_den.abs();
                        for &c in num_poly.terms.values() {
                            g = crate::common::gcd_i128(g, c);
                        }
                        if g > 1 {
                            num_den /= g;
                            for c in num_poly.terms.values_mut() {
                                *c /= g;
                            }
                        }
                        mult -= 1;
                        changed_any = true;
                    } else {
                        break;
                    }
                }
            }
        }
        if mult > 0 {
            new_den_bases.push((bnode, mult));
        }
    }

    if !changed_any {
        return None;
    }

    let new_num = num_poly.to_arena(arena, &gens, num_den)?;
    let mut muls = vec![new_num];
    for (bnode, mult) in new_den_bases {
        let neg_m = arena.int(-mult);
        muls.push(arena.pow(bnode, neg_m));
    }
    let raw = arena.raw_mul(muls);
    let q = arena.quench(raw);
    if q != id { Some(q) } else { None }
}

/// Factor homogeneous even polynomials in `(X, Y)` such as:
/// - Kerr Kretschmann numerator: `r^6 - 15 r^4 u^2 + 15 r^2 u^4 - u^6 = (r^2 - u^2)(r^4 - 14 r^2 u^2 + u^4)`
/// - Kerr Pontryagin numerator: `3 r^4 - 10 r^2 u^2 + 3 u^4 = (3 r^2 - u^2)(r^2 - 3 u^2)`!
fn factor_homogeneous_bivariate(arena: &mut Arena, id: NodeId) -> Option<NodeId> {
    let Node::Add(terms) = arena.get(id).clone() else {
        return None;
    };
    if terms.len() < 3 || terms.len() > 6 {
        return None;
    }

    // Extract overall monomial / integer GCF first if present
    if let Some(f) = sim_domains::factor_add_node(arena, id) {
        if f != id {
            // Also try recursively factoring any Add children of `f`!
            if let Node::Mul(fs) = arena.get(f).clone() {
                let mut nfs = Vec::with_capacity(fs.len());
                for &ch in fs.iter() {
                    nfs.push(factor_homogeneous_bivariate(arena, ch).unwrap_or(ch));
                }
                let raw = arena.raw_mul(nfs);
                return Some(arena.quench(raw));
            }
            return Some(f);
        }
    }

    let mut gens = Vec::new();
    let (poly, p_den) = MultiPoly::from_arena(arena, id, &mut gens)?;
    if p_den != 1 || gens.len() < 2 {
        return None;
    }

    // Group gens into two monomial blocks: `X = gens[0]^2` and `Y = prod_{k>=1} gens[k]^2`
    // Check if every term has exponents `[2*i, 2*j, 2*j, ...]` with `i + j == deg` (`deg` in `{2, 3}`).
    let mut deg_opt: Option<u16> = None;
    let mut coeffs_by_i: BTreeMap<u16, i128> = BTreeMap::new();
    for (exps, &c) in &poly.terms {
        if exps[0] % 2 != 0 {
            return None;
        }
        let i = exps[0] / 2;
        if exps[1] % 2 != 0 {
            return None;
        }
        let j = exps[1] / 2;
        for &ek in &exps[2..] {
            if ek != 2 * j {
                return None;
            }
        }
        let d = i + j;
        if let Some(d0) = deg_opt {
            if d != d0 {
                return None;
            }
        } else {
            deg_opt = Some(d);
        }
        coeffs_by_i.insert(i, c);
    }
    let deg = deg_opt?;
    if deg != 2 && deg != 3 {
        return None;
    }

    // Build `X = gens[0]^2` and `Y = (prod_{k>=1} gens[k])^2`
    let two = arena.two;
    let x_sq = {
        let p = arena.pow(gens[0], two);
        arena.quench(p)
    };
    let y_sq = {
        let mut ym = Vec::new();
        for &g in &gens[1..] {
            let p = arena.pow(g, two);
            ym.push(arena.quench(p));
        }
        let rm = arena.raw_mul(ym);
        arena.quench(rm)
    };

    // Test rational root `(p_r * X + q_r * Y)` of univariate `P(t) = sum_{i=0..deg} c_i t^i`!
    let c_lead = *coeffs_by_i.get(&deg).unwrap_or(&0);
    let c_tail = *coeffs_by_i.get(&0).unwrap_or(&0);
    if c_lead == 0 || c_tail == 0 {
        return None;
    }

    let divisors = |n: i128| -> Vec<i128> {
        let a = n.abs();
        let mut ds = Vec::new();
        let mut d = 1i128;
        while d * d <= a && d <= 64 {
            if a % d == 0 {
                ds.push(d);
                if d * d != a {
                    ds.push(a / d);
                }
            }
            d += 1;
        }
        ds
    };

    for p_num in divisors(c_tail) {
        for q_den in divisors(c_lead) {
            for sgn in [1i128, -1i128] {
                let r_num = sgn * p_num; // root t = r_num / q_den => factor (q_den * X - r_num * Y)
                // Synthetic division of P(t) by (q_den * t - r_num)
                let mut rem = 0i128;
                let mut q_coeffs = vec![0i128; deg as usize];
                let mut ok = true;
                let mut cur = c_lead;
                for step in (0..deg).rev() {
                    if cur % q_den != 0 {
                        ok = false;
                        break;
                    }
                    let qc = cur / q_den;
                    q_coeffs[step as usize] = qc;
                    let next_c = *coeffs_by_i.get(&step).unwrap_or(&0);
                    cur = next_c + qc * r_num;
                }
                if ok {
                    rem = cur;
                }
                if ok && rem == 0 {
                    // Build linear factor `q_den * X - r_num * Y`
                    let c1 = arena.rat(Rat::from_i128(q_den, 1)?);
                    let c2 = arena.rat(Rat::from_i128(-r_num, 1)?);
                    let t1 = arena.q_mul(vec![c1, x_sq]);
                    let t2 = arena.q_mul(vec![c2, y_sq]);
                    let lin_fac = arena.q_add(vec![t1, t2]);

                    // Build quotient polynomial in `(X, Y)`
                    let mut q_terms = Vec::new();
                    for (qi, &qc) in q_coeffs.iter().enumerate() {
                        if qc == 0 {
                            continue;
                        }
                        let qj = (deg as usize) - 1 - qi;
                        let mut m = vec![arena.rat(Rat::from_i128(qc, 1)?)];
                        if qi == 1 {
                            m.push(x_sq);
                        } else if qi > 1 {
                            let e = arena.int(qi as i64);
                            m.push(arena.pow(x_sq, e));
                        }
                        if qj == 1 {
                            m.push(y_sq);
                        } else if qj > 1 {
                            let e = arena.int(qj as i64);
                            m.push(arena.pow(y_sq, e));
                        }
                        let rm = arena.raw_mul(m);
                        q_terms.push(arena.quench(rm));
                    }
                    let q_raw = arena.raw_add(q_terms);
                    let q_node = arena.quench(q_raw);
                    let q_factored = factor_homogeneous_bivariate(arena, q_node).unwrap_or(q_node);
                    let prod_raw = arena.raw_mul(vec![lin_fac, q_factored]);
                    let prod = arena.quench(prod_raw);
                    if prod != id {
                        return Some(prod);
                    }
                }
            }
        }
    }
    None
}

fn build_gr_coord_rules(arena: &mut Arena) -> RuleSet {
    let mut rs = build_algebra_rules(arena);

    // Bidirectional `sin(x)^2 <-> 1 - cos(x)^2` so `Sim` can cross between `sin(theta)` and `cos(theta)` bases!
    rs.add_equiv(
        arena,
        "sin_sq_to_cos_sq",
        RuleCategory::Trig,
        RuleCategory::Expand,
        "sin(?x)^2",
        "1 - cos(?x)^2",
        vec![],
        3.2,
    )
    .unwrap();

    rs.add_directed(
        arena,
        "sin_fourth_to_cos",
        RuleCategory::Trig,
        "sin(?x)^4",
        "(1 - cos(?x)^2)^2",
        vec![],
        2.8,
    )
    .unwrap();

    rs.add_directed(
        arena,
        "sin_sixth_to_cos",
        RuleCategory::Trig,
        "sin(?x)^6",
        "(1 - cos(?x)^2)^3",
        vec![],
        2.6,
    )
    .unwrap();

    rs.rules.push(Rule::Proc(ProcRule {
        name: "pythagorean_even_sin_to_cos".to_string(),
        category: RuleCategory::Trig,
        weight: 3.8,
        func: Arc::new(|arena: &mut Arena, id: NodeId, _rng: &mut Rng| {
            fn rewrite_even_sin(arena: &mut Arena, cur: NodeId, one_m_c2: NodeId, th: NodeId) -> NodeId {
                match arena.get(cur).clone() {
                    Node::Rat(_) | Node::Sym(_) => cur,
                    Node::Add(xs) => {
                        let nxs: Vec<NodeId> = xs.iter().map(|&x| rewrite_even_sin(arena, x, one_m_c2, th)).collect();
                        arena.q_add(nxs)
                    }
                    Node::Mul(xs) => {
                        let nxs: Vec<NodeId> = xs.iter().map(|&x| rewrite_even_sin(arena, x, one_m_c2, th)).collect();
                        arena.q_mul(nxs)
                    }
                    Node::Op { op: OpKind::Pow, args } => {
                        if let Some(k) = arena.get_int(args[1]) {
                            if k % 2 == 0 {
                                if let Node::Op { op: OpKind::Sin, args: sargs } = arena.get(args[0]).clone() {
                                    if sargs[0] == th {
                                        let hk = arena.int(k / 2);
                                        return arena.q_pow(one_m_c2, hk);
                                    }
                                }
                            }
                        }
                        let b = rewrite_even_sin(arena, args[0], one_m_c2, th);
                        let e = rewrite_even_sin(arena, args[1], one_m_c2, th);
                        arena.q_pow(b, e)
                    }
                    Node::Op { op, args } => {
                        let nas: Vec<NodeId> = args.iter().map(|&x| rewrite_even_sin(arena, x, one_m_c2, th)).collect();
                        let r = arena.raw_op(op, nas);
                        arena.quench(r)
                    }
                }
            }
            let th = arena.sym("theta");
            let one_m_c2 = arena.parse("1 - cos(theta)^2").unwrap();
            let red = rewrite_even_sin(arena, id, one_m_c2, th);
            if red != id {
                let canc = cancel_poly_denominator_factors(arena, red).unwrap_or(red);
                vec![canc]
            } else {
                Vec::new()
            }
        }),
    }));

    rs.rules.push(Rule::Proc(ProcRule {
        name: "cancel_poly_denom".to_string(),
        category: RuleCategory::Compress,
        weight: 4.5,
        func: Arc::new(|arena: &mut Arena, id: NodeId, _rng: &mut Rng| {
            cancel_poly_denominator_factors(arena, id).into_iter().collect()
        }),
    }));

    rs.rules.push(Rule::Proc(ProcRule {
        name: "factor_bivariate_inv".to_string(),
        category: RuleCategory::Factor,
        weight: 3.5,
        func: Arc::new(|arena: &mut Arena, id: NodeId, _rng: &mut Rng| {
            let mut out = Vec::new();
            if let Some(f) = factor_homogeneous_bivariate(arena, id) {
                out.push(f);
            }
            // Also check numerator of a fraction!
            if let Some((num, den)) = split_num_den(arena, id) {
                if den != arena.one {
                    if let Some(nf) = factor_homogeneous_bivariate(arena, num) {
                        let inv_d = arena.inv(den);
                        let q = arena.q_mul(vec![nf, inv_d]);
                        if q != id {
                            out.push(q);
                        }
                    }
                }
            }
            out
        }),
    }));

    rs
}

/// Joint Multi-Formula Rissanen Two-Part MDL Dictionary Discovery across a vector of invariants
/// `(F_1, ..., F_m)` (`L(D) + sum_m L(F_m | D)`), autonomously inventing shared physical coordinates
/// like `a1 := a*cos(theta)` and `a2 := r^2 + a1^2` (`Sigma`)!
pub fn joint_discover_dictionary(
    arena: &mut Arena,
    roots: &[NodeId],
    loss: &dyn MdlLoss,
    prefix: &str,
    max_defs: usize,
) -> (Vec<NodeId>, Vec<(SymId, NodeId)>, f64) {
    let mut cur_roots = roots.to_vec();
    let mut dict: Vec<(SymId, NodeId)> = Vec::new();

    let eval_joint = |arena: &Arena, rs: &[NodeId], d: &[(SymId, NodeId)]| -> f64 {
        let mut tot: f64 = rs.iter().map(|&r| loss.energy(arena, r)).sum();
        for &(sym, def) in d {
            tot += loss.dict_header_cost() + loss.sym_cost(arena, sym) + loss.energy(arena, def);
        }
        tot
    };

    let mut cur_total = eval_joint(arena, &cur_roots, &dict);

    for step_idx in 0..max_defs {
        let fresh_name = format!("{}{}", prefix, step_idx + 1);
        let fresh_sym = arena.intern_sym(&fresh_name);
        let fresh_node = arena.intern(Node::Sym(fresh_sym));

        // Gather candidate sub-DAGs across all `cur_roots` (AND synthesize 2-factor sub-products
        // inside n-ary `Mul` nodes such as `a * cos(theta)` inside `96 * M^2 * r * a * cos(theta)`
        // and `a^2 * cos(theta)^2` -> `(a * cos(theta))^2`!).
        let mut cands: Vec<NodeId> = Vec::new();
        let mut all_nodes = Vec::new();
        for &r in &cur_roots {
            let (ord, _) = arena.postorder_with_counts(r);
            for id in ord {
                if !all_nodes.contains(&id) {
                    all_nodes.push(id);
                }
            }
        }
        for &d in dict.iter().map(|(_, def)| def) {
            let (ord, _) = arena.postorder_with_counts(d);
            for id in ord {
                if !all_nodes.contains(&id) {
                    all_nodes.push(id);
                }
            }
        }

        for &id in &all_nodes {
            match arena.get(id).clone() {
                Node::Add(xs) if xs.len() >= 2 => {
                    cands.push(id);
                }
                Node::Mul(xs) => {
                    if !(xs.len() == 2
                        && matches!(arena.get(xs[0]), Node::Rat(r) if r.is_neg_one())
                        && matches!(arena.get(xs[1]), Node::Sym(_)))
                    {
                        cands.push(id);
                    }
                    // Extract 2-factor non-constant subproducts `f_i * f_j` (e.g. `a * cos(theta)`)
                    // and equal-exponent roots `(b_i * b_j)` from `b_i^2 * b_j^2`!
                    let non_rat: Vec<NodeId> = xs
                        .iter()
                        .copied()
                        .filter(|&f| !matches!(arena.get(f), Node::Rat(_)))
                        .collect();
                    if non_rat.len() <= 6 {
                        for i in 0..non_rat.len() {
                            for j in (i + 1)..non_rat.len() {
                                let p = arena.raw_mul(vec![non_rat[i], non_rat[j]]);
                                let qp = arena.quench(p);
                                if !cands.contains(&qp) {
                                    cands.push(qp);
                                }
                                // Check equal positive integer powers `A^k * B^k` -> candidate `A * B`!
                                if let (
                                    Node::Op { op: OpKind::Pow, args: a1 },
                                    Node::Op { op: OpKind::Pow, args: a2 },
                                ) = (arena.get(non_rat[i]).clone(), arena.get(non_rat[j]).clone())
                                {
                                    if a1[1] == a2[1] {
                                        if let Some(k) = arena.get_int(a1[1]) {
                                            if k >= 2 {
                                                let base_prod = arena.raw_mul(vec![a1[0], a2[0]]);
                                                let qbp = arena.quench(base_prod);
                                                if !cands.contains(&qbp) {
                                                    cands.push(qbp);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                Node::Op { op: OpKind::Cos, .. } | Node::Op { op: OpKind::Sin, .. } => {
                    cands.push(id);
                }
                _ => {}
            }
        }

        // Helper to substitute a 2-factor product `A * B -> z` inside `Mul(..., A^k, B^k, ...)` -> `z^k`!
        fn subst_smart(arena: &mut Arena, root: NodeId, pat: NodeId, rep: NodeId) -> NodeId {
            let direct = arena.apply_subs_dict(root, &[(pat, rep)]);
            // If `pat` is `Mul([A, B])` without powers, also replace `A^k * B^k` -> `rep^k` recursively!
            if let Node::Mul(pfs) = arena.get(pat).clone() {
                if pfs.len() == 2 && !matches!(arena.get(pfs[0]), Node::Rat(_)) {
                    return subst_prod_powers(arena, direct, pfs[0], pfs[1], rep);
                }
            }
            direct
        }

        fn subst_prod_powers(
            arena: &mut Arena,
            cur: NodeId,
            fa: NodeId,
            fb: NodeId,
            rep: NodeId,
        ) -> NodeId {
            let mapped = match arena.get(cur).clone() {
                Node::Rat(_) | Node::Sym(_) => cur,
                Node::Add(xs) => {
                    let nxs: Vec<NodeId> = xs
                        .iter()
                        .map(|&x| subst_prod_powers(arena, x, fa, fb, rep))
                        .collect();
                    let r = arena.raw_add(nxs);
                    arena.quench(r)
                }
                Node::Op { op, args } => {
                    let nas: Vec<NodeId> = args
                        .iter()
                        .map(|&x| subst_prod_powers(arena, x, fa, fb, rep))
                        .collect();
                    let r = arena.raw_op(op, nas);
                    arena.quench(r)
                }
                Node::Mul(xs) => {
                    let mut nxs: Vec<NodeId> = xs
                        .iter()
                        .map(|&x| subst_prod_powers(arena, x, fa, fb, rep))
                        .collect();
                    // Check for powers of `fa` and `fb`
                    let mut pow_a: i64 = 0;
                    let mut pow_b: i64 = 0;
                    let mut others = Vec::new();
                    for x in nxs.drain(..) {
                        if x == fa {
                            pow_a += 1;
                        } else if x == fb {
                            pow_b += 1;
                        } else if let Node::Op { op: OpKind::Pow, args } = arena.get(x).clone() {
                            if let Some(k) = arena.get_int(args[1]) {
                                if k > 0 && args[0] == fa {
                                    pow_a += k;
                                    continue;
                                } else if k > 0 && args[0] == fb {
                                    pow_b += k;
                                    continue;
                                }
                            }
                            others.push(x);
                        } else {
                            others.push(x);
                        }
                    }
                    let common = pow_a.min(pow_b);
                    if common > 0 {
                        let e_c = arena.int(common);
                        others.push(arena.pow(rep, e_c));
                        if pow_a > common {
                            let e_a = arena.int(pow_a - common);
                            others.push(arena.pow(fa, e_a));
                        }
                        if pow_b > common {
                            let e_b = arena.int(pow_b - common);
                            others.push(arena.pow(fb, e_b));
                        }
                    } else {
                        if pow_a > 0 {
                            let e_a = arena.int(pow_a);
                            others.push(arena.pow(fa, e_a));
                        }
                        if pow_b > 0 {
                            let e_b = arena.int(pow_b);
                            others.push(arena.pow(fb, e_b));
                        }
                    }
                    let r = arena.raw_mul(others);
                    arena.quench(r)
                }
            };
            mapped
        }

        let mut best_step: Option<(NodeId, Vec<NodeId>, Vec<(SymId, NodeId)>, f64)> = None;
        for cand in cands {
            if cur_roots.contains(&cand) {
                continue;
            }
            let next_roots: Vec<NodeId> = cur_roots
                .iter()
                .map(|&r| subst_smart(arena, r, cand, fresh_node))
                .collect();
            if next_roots == cur_roots {
                continue;
            }
            let mut next_dict: Vec<(SymId, NodeId)> = dict
                .iter()
                .map(|&(s, d)| (s, subst_smart(arena, d, cand, fresh_node)))
                .collect();
            next_dict.push((fresh_sym, cand));
            let score = eval_joint(arena, &next_roots, &next_dict);
            if score + 1e-9 < cur_total {
                if best_step.as_ref().map_or(true, |(_, _, _, bs)| score < *bs) {
                    best_step = Some((cand, next_roots, next_dict, score));
                }
            }
        }

        if let Some((_, next_roots, next_dict, score)) = best_step {
            cur_roots = next_roots;
            dict = next_dict;
            cur_total = score;
        } else {
            break;
        }
    }

    (cur_roots, dict, cur_total)
}

/// First-principles computation of raw 4D Schwarzschild Kretschmann scalar `K = R_{abcd} R^{abcd}`
/// directly from Boyer–Lindquist / Droste metric `g_{mu,nu}` Christoffel & Riemann derivatives!
fn build_raw_schwarzschild_kretschmann(arena: &mut Arena) -> NodeId {
    let r = arena.sym("r");
    let _th = arena.sym("theta");
    let _m = arena.sym("M");
    let r_sid = arena.intern_sym("r");
    let th_sid = arena.intern_sym("theta");

    for v in ["r", "M"] {
        arena.set_sym_assumptions(
            v,
            SymAssumptions {
                positive: true,
                real: true,
                nonzero: true,
                ..Default::default()
            },
        );
    }

    // f = (r - 2*M) / r  (keep uncancelled horizon factor `r - 2*M`!)
    let two_m = arena.parse("2 * M").unwrap();
    let r_minus_2m = arena.q_sub2(r, two_m);
    let inv_r = arena.inv(r);
    let inv_rm2m = arena.inv(r_minus_2m);

    let neg_one = arena.neg_one;
    let g00 = arena.q_mul(vec![neg_one, r_minus_2m, inv_r]);
    let g11 = arena.q_mul(vec![r, inv_rm2m]);
    let g22 = arena.parse("r^2").unwrap();
    let g33 = arena.parse("r^2 * sin(theta)^2").unwrap();

    let g_diag = [g00, g11, g22, g33];
    let g_inv = [
        arena.q_inv(g00),
        arena.q_inv(g11),
        arena.q_inv(g22),
        arena.q_inv(g33),
    ];

    let deriv = |arena: &mut Arena, f: NodeId, mu: usize| -> NodeId {
        match mu {
            1 => diff_arena(arena, f, r_sid),
            2 => diff_arena(arena, f, th_sid),
            _ => arena.zero,
        }
    };

    // Christoffel Gamma^lam_{mu,nu} = 1/2 g^{lam,lam} (d_mu g_{lam,nu} + d_nu g_{lam,mu} - d_lam g_{mu,nu})
    let mut gamma = [[[arena.zero; 4]; 4]; 4];
    for lam in 0..4 {
        for mu in 0..4 {
            for nu in 0..4 {
                let t1 = if lam == nu { deriv(arena, g_diag[lam], mu) } else { arena.zero };
                let t2 = if lam == mu { deriv(arena, g_diag[lam], nu) } else { arena.zero };
                let t3 = if mu == nu {
                    let d = deriv(arena, g_diag[mu], lam);
                    arena.q_neg(d)
                } else {
                    arena.zero
                };
                let sum = arena.q_add(vec![t1, t2, t3]);
                if sum != arena.zero {
                    let half = arena.half;
                    let gl = g_inv[lam];
                    gamma[lam][mu][nu] = arena.q_mul(vec![half, gl, sum]);
                }
            }
        }
    }

    // Riemann R^rho_{sig,mu,nu} and Kretschmann K = sum g_{rho,rho} g^{sig,sig} g^{mu,mu} g^{nu,nu} (R^rho_{sig,mu,nu})^2
    let mut k_terms = Vec::new();
    for rho in 0..4 {
        for sig in 0..4 {
            for mu in 0..4 {
                for nu in 0..4 {
                    if mu == nu {
                        continue;
                    }
                    let d1 = deriv(arena, gamma[rho][nu][sig], mu);
                    let raw_d2 = deriv(arena, gamma[rho][mu][sig], nu);
                    let d2 = arena.q_neg(raw_d2);
                    let mut parts = vec![d1, d2];
                    for kap in 0..4 {
                        if gamma[rho][mu][kap] != arena.zero && gamma[kap][nu][sig] != arena.zero {
                            parts.push(arena.q_mul(vec![gamma[rho][mu][kap], gamma[kap][nu][sig]]));
                        }
                        if gamma[rho][nu][kap] != arena.zero && gamma[kap][mu][sig] != arena.zero {
                            let n1 = arena.neg_one;
                            parts.push(arena.q_mul(vec![
                                n1,
                                gamma[rho][nu][kap],
                                gamma[kap][mu][sig],
                            ]));
                        }
                    }
                    let r_comp = arena.q_add(parts);
                    if r_comp != arena.zero {
                        let two = arena.two;
                        let r_sq = arena.q_pow(r_comp, two);
                        let contrib = arena.q_mul(vec![
                            g_diag[rho],
                            g_inv[sig],
                            g_inv[mu],
                            g_inv[nu],
                            r_sq,
                        ]);
                        if contrib != arena.zero {
                            k_terms.push(contrib);
                        }
                    }
                }
            }
        }
    }
    arena.q_add(k_terms)
}

/// Exact radical-monomial element `coeff * Delta^(p/2) * Sigma^(q/2)` for fast first-principles
/// differentiation of the 4D Rotating Kerr Boyer–Lindquist coframe `e^a_mu(r, theta)`!
#[derive(Clone, Copy)]
struct RadTerm {
    coeff: NodeId,
    p_delta: i32, // exponent of sqrt(Delta) where Delta = r^2 - 2*M*r + a^2
    q_sigma: i32, // exponent of sqrt(Sigma) where Sigma = r^2 + a^2*cos(theta)^2
}

#[derive(Clone)]
struct RadExpr {
    terms: Vec<RadTerm>,
}

impl RadExpr {
    fn zero() -> Self {
        Self { terms: Vec::new() }
    }

    fn single(coeff: NodeId, p_delta: i32, q_sigma: i32, arena: &Arena) -> Self {
        if coeff == arena.zero {
            Self::zero()
        } else {
            Self {
                terms: vec![RadTerm {
                    coeff,
                    p_delta,
                    q_sigma,
                }],
            }
        }
    }

    fn compact(&mut self, arena: &mut Arena, delta: NodeId, sigma_sin: NodeId) {
        if self.terms.is_empty() {
            return;
        }
        // Group terms by `(p_delta % 2, q_sigma % 2)` parity so integer powers of Delta & Sigma fold into `coeff`!
        let mut min_p = [i32::MAX; 2];
        let mut min_q = [i32::MAX; 2];
        for t in &self.terms {
            let pp = t.p_delta.rem_euclid(2) as usize;
            let qp = t.q_sigma.rem_euclid(2) as usize;
            if t.p_delta < min_p[pp] {
                min_p[pp] = t.p_delta;
            }
            if t.q_sigma < min_q[qp] {
                min_q[qp] = t.q_sigma;
            }
        }

        let mut buckets: BTreeMap<(i32, i32), Vec<NodeId>> = BTreeMap::new();
        for t in &self.terms {
            let pp = t.p_delta.rem_euclid(2) as usize;
            let qp = t.q_sigma.rem_euclid(2) as usize;
            let base_p = min_p[pp];
            let base_q = min_q[qp];
            let dp = (t.p_delta - base_p) / 2;
            let dq = (t.q_sigma - base_q) / 2;
            let mut m = vec![t.coeff];
            if dp != 0 {
                let e = arena.int(dp as i64);
                m.push(arena.pow(delta, e));
            }
            if dq != 0 {
                let e = arena.int(dq as i64);
                m.push(arena.pow(sigma_sin, e));
            }
            let c = arena.q_mul(m);
            if c != arena.zero {
                buckets.entry((base_p, base_q)).or_default().push(c);
            }
        }

        self.terms.clear();
        for ((bp, bq), cs) in buckets {
            let sum = arena.q_add(cs);
            if sum != arena.zero {
                self.terms.push(RadTerm {
                    coeff: sum,
                    p_delta: bp,
                    q_sigma: bq,
                });
            }
        }
    }

    fn add(&self, rhs: &Self, arena: &mut Arena, delta: NodeId, sigma_sin: NodeId) -> Self {
        let mut out = Self {
            terms: [self.terms.as_slice(), rhs.terms.as_slice()].concat(),
        };
        out.compact(arena, delta, sigma_sin);
        out
    }

    fn neg(&self, arena: &mut Arena) -> Self {
        Self {
            terms: self
                .terms
                .iter()
                .map(|t| RadTerm {
                    coeff: arena.q_neg(t.coeff),
                    p_delta: t.p_delta,
                    q_sigma: t.q_sigma,
                })
                .collect(),
        }
    }

    fn scale_rat(&self, r: Rat, arena: &mut Arena) -> Self {
        let rn = arena.rat(r);
        Self {
            terms: self
                .terms
                .iter()
                .filter_map(|t| {
                    let c = arena.q_mul(vec![rn, t.coeff]);
                    if c == arena.zero {
                        None
                    } else {
                        Some(RadTerm {
                            coeff: c,
                            p_delta: t.p_delta,
                            q_sigma: t.q_sigma,
                        })
                    }
                })
                .collect(),
        }
    }

    fn mul(&self, rhs: &Self, arena: &mut Arena, delta: NodeId, sigma_sin: NodeId) -> Self {
        let mut terms = Vec::new();
        for a in &self.terms {
            for b in &rhs.terms {
                let c = arena.q_mul(vec![a.coeff, b.coeff]);
                if c != arena.zero {
                    terms.push(RadTerm {
                        coeff: c,
                        p_delta: a.p_delta + b.p_delta,
                        q_sigma: a.q_sigma + b.q_sigma,
                    });
                }
            }
        }
        let mut out = Self { terms };
        out.compact(arena, delta, sigma_sin);
        out
    }

    fn diff(
        &self,
        var: SymId,
        is_r: bool,
        arena: &mut Arena,
        delta: NodeId,
        d_delta: NodeId,
        sigma_sin: NodeId,
        d_sigma: NodeId,
    ) -> Self {
        let mut terms = Vec::new();
        for t in &self.terms {
            let dc = diff_arena(arena, t.coeff, var);
            if dc != arena.zero {
                terms.push(RadTerm {
                    coeff: dc,
                    p_delta: t.p_delta,
                    q_sigma: t.q_sigma,
                });
            }
            if is_r && t.p_delta != 0 {
                let pr = arena.rat(Rat::new(t.p_delta as i64, 2).unwrap());
                let c2 = arena.q_mul(vec![t.coeff, pr, d_delta]);
                if c2 != arena.zero {
                    terms.push(RadTerm {
                        coeff: c2,
                        p_delta: t.p_delta - 2,
                        q_sigma: t.q_sigma,
                    });
                }
            }
            if t.q_sigma != 0 {
                let qr = arena.rat(Rat::new(t.q_sigma as i64, 2).unwrap());
                let c3 = arena.q_mul(vec![t.coeff, qr, d_sigma]);
                if c3 != arena.zero {
                    terms.push(RadTerm {
                        coeff: c3,
                        p_delta: t.p_delta,
                        q_sigma: t.q_sigma - 2,
                    });
                }
            }
        }
        let mut out = Self { terms };
        out.compact(arena, delta, sigma_sin);
        out
    }

    /// Convert `RadExpr` into `sim_core::Arena` (handling both integer and half-integer powers
    /// on unsimplified zero-identities like `(1 - sin^2 - cos^2) * Delta^(-1/2)`!).
    fn to_rational_node(&self, arena: &mut Arena, delta: NodeId, sigma_cos: NodeId) -> NodeId {
        let mut parts = Vec::new();
        for t in &self.terms {
            let mut m = vec![t.coeff];
            if t.p_delta != 0 {
                let e = arena.rat(Rat::new(t.p_delta as i64, 2).unwrap());
                m.push(arena.pow(delta, e));
            }
            if t.q_sigma != 0 {
                let e = arena.rat(Rat::new(t.q_sigma as i64, 2).unwrap());
                m.push(arena.pow(sigma_cos, e));
            }
            parts.push(arena.q_mul(m));
        }
        arena.q_add(parts)
    }
}

/// First-principles computation of the 4D Rotating Kerr Black Hole Kretschmann (`K = R_{abcd} R^{abcd}`)
/// and Chern–Pontryagin (`P = *R_{abcd} R^{abcd}`) invariants from the Boyer–Lindquist metric / coframe!
/// Returns `(raw_K, raw_P, raw_R0101, raw_R0123)`.
fn build_raw_kerr_invariants(arena: &mut Arena) -> (NodeId, NodeId, NodeId, NodeId) {
    for v in ["r", "M", "a"] {
        arena.set_sym_assumptions(
            v,
            SymAssumptions {
                positive: true,
                real: true,
                nonzero: true,
                ..Default::default()
            },
        );
    }
    let r_sid = arena.intern_sym("r");
    let th_sid = arena.intern_sym("theta");

    let delta = arena.parse("r^2 - 2*M*r + a^2").unwrap();
    let sigma_cos = arena.parse("r^2 + a^2 * cos(theta)^2").unwrap();
    let sigma_sin = arena.parse("r^2 + a^2 - a^2 * sin(theta)^2").unwrap();
    let d_delta_r = arena.parse("2*r - 2*M").unwrap();
    let d_sigma_r = arena.parse("2*r").unwrap();
    let d_sigma_th = arena.parse("-2 * a^2 * cos(theta) * sin(theta)").unwrap();

    let one = arena.one;
    let c_neg_a_s2 = arena.parse("-a * sin(theta)^2").unwrap();
    let c_neg_a_s = arena.parse("-a * sin(theta)").unwrap();
    let c_r2_a2_s = arena.parse("(r^2 + a^2) * sin(theta)").unwrap();
    let c_r2_a2 = arena.parse("r^2 + a^2").unwrap();
    let c_a_s = arena.parse("a * sin(theta)").unwrap();
    let c_a = arena.parse("a").unwrap();
    let c_inv_s = arena.parse("1 / sin(theta)").unwrap();

    // Coframe `e^a_mu` (`a` in 0..4, `mu` in `{t, r, theta, phi}`)
    let mut e = vec![vec![RadExpr::zero(); 4]; 4];
    e[0][0] = RadExpr::single(one, 1, -1, arena);
    e[0][3] = RadExpr::single(c_neg_a_s2, 1, -1, arena);
    e[1][1] = RadExpr::single(one, -1, 1, arena);
    e[2][2] = RadExpr::single(one, 0, 1, arena);
    e[3][0] = RadExpr::single(c_neg_a_s, 0, -1, arena);
    e[3][3] = RadExpr::single(c_r2_a2_s, 0, -1, arena);

    // Inverse frame `E^mu_b` (`mu` in 0..4, `b` in 0..4)
    let mut big_e = vec![vec![RadExpr::zero(); 4]; 4];
    big_e[0][0] = RadExpr::single(c_r2_a2, -1, -1, arena);
    big_e[0][3] = RadExpr::single(c_a_s, 0, -1, arena);
    big_e[1][1] = RadExpr::single(one, 1, -1, arena);
    big_e[2][2] = RadExpr::single(one, 0, -1, arena);
    big_e[3][0] = RadExpr::single(c_a, -1, -1, arena);
    big_e[3][3] = RadExpr::single(c_inv_s, 0, -1, arena);

    let deriv_coord = |f: &RadExpr, mu: usize, arena: &mut Arena| -> RadExpr {
        match mu {
            1 => f.diff(r_sid, true, arena, delta, d_delta_r, sigma_sin, d_sigma_r),
            2 => f.diff(th_sid, false, arena, delta, d_delta_r, sigma_sin, d_sigma_th),
            _ => RadExpr::zero(),
        }
    };

    // Cartan structure coefficients `c^a_{bc} = sum_{mu, nu} (d_mu e^a_nu - d_nu e^a_mu) E^mu_b E^nu_c`
    let mut c_abc = vec![vec![vec![RadExpr::zero(); 4]; 4]; 4];
    for a_i in 0..4 {
        for b_i in 0..4 {
            for c_i in (b_i + 1)..4 {
                let mut acc = RadExpr::zero();
                for mu in 0..4 {
                    for nu in 0..4 {
                        if mu == nu || big_e[mu][b_i].terms.is_empty() || big_e[nu][c_i].terms.is_empty() {
                            continue;
                        }
                        let d1 = deriv_coord(&e[a_i][nu], mu, arena);
                        let d2 = deriv_coord(&e[a_i][mu], nu, arena).neg(arena);
                        let de_mn = d1.add(&d2, arena, delta, sigma_sin);
                        if !de_mn.terms.is_empty() {
                            let p1 = de_mn.mul(&big_e[mu][b_i], arena, delta, sigma_sin);
                            let p2 = p1.mul(&big_e[nu][c_i], arena, delta, sigma_sin);
                            acc = acc.add(&p2, arena, delta, sigma_sin);
                        }
                    }
                }
                c_abc[a_i][b_i][c_i] = acc.clone();
                c_abc[a_i][c_i][b_i] = acc.neg(arena);
            }
        }
    }

    let eta = [-1i64, 1, 1, 1];
    let mut c_low = vec![vec![vec![RadExpr::zero(); 4]; 4]; 4];
    for a_i in 0..4 {
        for b_i in 0..4 {
            for c_i in 0..4 {
                c_low[a_i][b_i][c_i] = if eta[a_i] < 0 {
                    c_abc[a_i][b_i][c_i].neg(arena)
                } else {
                    c_abc[a_i][b_i][c_i].clone()
                };
            }
        }
    }

    // Koszul spin connection `om_{ab,c} = +1/2 (c_{a,bc} - c_{b,ac} - c_{c,ab})`
    let mut om = vec![vec![vec![RadExpr::zero(); 4]; 4]; 4];
    for a_i in 0..4 {
        for b_i in (a_i + 1)..4 {
            for c_i in 0..4 {
                let t1 = &c_low[a_i][b_i][c_i];
                let t2 = c_low[b_i][a_i][c_i].neg(arena);
                let t3 = c_low[c_i][a_i][b_i].neg(arena);
                let s12 = t1.add(&t2, arena, delta, sigma_sin);
                let s123 = s12.add(&t3, arena, delta, sigma_sin);
                let val = s123.scale_rat(Rat::HALF, arena);
                om[a_i][b_i][c_i] = val.clone();
                om[b_i][a_i][c_i] = val.neg(arena);
            }
        }
    }

    let e_frame_deriv = |b_i: usize, f: &RadExpr, arena: &mut Arena| -> RadExpr {
        if f.terms.is_empty() {
            return RadExpr::zero();
        }
        let mut out = RadExpr::zero();
        if !big_e[1][b_i].terms.is_empty() {
            let df_r = deriv_coord(f, 1, arena);
            out = out.add(&big_e[1][b_i].mul(&df_r, arena, delta, sigma_sin), arena, delta, sigma_sin);
        }
        if !big_e[2][b_i].terms.is_empty() {
            let df_th = deriv_coord(f, 2, arena);
            out = out.add(&big_e[2][b_i].mul(&df_th, arena, delta, sigma_sin), arena, delta, sigma_sin);
        }
        out
    };

    // Orthonormal Riemann components `R_{abcd}`
    let mut r_tet = [[[[arena.zero; 4]; 4]; 4]; 4];
    for a_i in 0..4 {
        for b_i in (a_i + 1)..4 {
            for c_i in 0..4 {
                for d_i in (c_i + 1)..4 {
                    let mut acc = e_frame_deriv(c_i, &om[a_i][b_i][d_i], arena).add(
                        &e_frame_deriv(d_i, &om[a_i][b_i][c_i], arena).neg(arena),
                        arena,
                        delta,
                        sigma_sin,
                    );
                    for k in 0..4 {
                        let p1 = om[a_i][k][c_i].mul(&om[k][b_i][d_i], arena, delta, sigma_sin);
                        let p2 = om[a_i][k][d_i]
                            .mul(&om[k][b_i][c_i], arena, delta, sigma_sin)
                            .neg(arena);
                        let mut diff_p = p1.add(&p2, arena, delta, sigma_sin);
                        if eta[k] < 0 {
                            diff_p = diff_p.neg(arena);
                        }
                        acc = acc.add(&diff_p, arena, delta, sigma_sin);

                        let p3 = om[a_i][b_i][k].mul(&c_abc[k][c_i][d_i], arena, delta, sigma_sin);
                        acc = acc.add(&p3, arena, delta, sigma_sin);
                    }
                    let node = acc.to_rational_node(arena, delta, sigma_cos);
                    let neg_node = arena.q_neg(node);
                    r_tet[a_i][b_i][c_i][d_i] = node;
                    r_tet[b_i][a_i][c_i][d_i] = neg_node;
                    r_tet[a_i][b_i][d_i][c_i] = neg_node;
                    r_tet[b_i][a_i][d_i][c_i] = node;
                }
            }
        }
    }

    let mut k_parts = Vec::new();
    for a_i in 0..4 {
        for b_i in 0..4 {
            for c_i in 0..4 {
                for d_i in 0..4 {
                    let r_val = r_tet[a_i][b_i][c_i][d_i];
                    if r_val == arena.zero {
                        continue;
                    }
                    let sgn = eta[a_i] * eta[b_i] * eta[c_i] * eta[d_i];
                    let two = arena.two;
                    let sq = arena.q_pow(r_val, two);
                    if sgn > 0 {
                        k_parts.push(sq);
                    } else {
                        k_parts.push(arena.q_neg(sq));
                    }
                }
            }
        }
    }
    let raw_k = arena.q_add(k_parts);

    let eps4 = |i: usize, j: usize, k: usize, l: usize| -> i64 {
        let arr = [i, j, k, l];
        for x in 0..4 {
            for y in (x + 1)..4 {
                if arr[x] == arr[y] {
                    return 0;
                }
            }
        }
        let mut inv = 0;
        for x in 0..4 {
            for y in (x + 1)..4 {
                if arr[x] > arr[y] {
                    inv += 1;
                }
            }
        }
        if inv % 2 == 0 { 1 } else { -1 }
    };

    let mut p_parts = Vec::new();
    for a_i in 0..4 {
        for b_i in 0..4 {
            for c_i in 0..4 {
                for d_i in 0..4 {
                    let r_ab = r_tet[a_i][b_i][c_i][d_i];
                    if r_ab == arena.zero {
                        continue;
                    }
                    for e_i in 0..4 {
                        for f_i in 0..4 {
                            let ep = eps4(a_i, b_i, e_i, f_i);
                            if ep == 0 {
                                continue;
                            }
                            let r_ef = r_tet[e_i][f_i][c_i][d_i];
                            if r_ef == arena.zero {
                                continue;
                            }
                            let sgn = ep * eta[e_i] * eta[f_i] * eta[a_i] * eta[b_i] * eta[c_i] * eta[d_i];
                            let half_s = arena.rat(Rat::new(sgn, 2).unwrap());
                            let term = arena.q_mul(vec![half_s, r_ef, r_ab]);
                            p_parts.push(term);
                        }
                    }
                }
            }
        }
    }
    let raw_p = arena.q_add(p_parts);

    (raw_k, raw_p, r_tet[0][1][0][1], r_tet[0][1][2][3])
}

/// Collapse a multi-term raw Kerr expression by first simplifying each orthonormal bivector component
/// via `SimEngine`, then contracting and running `SimEngine` + Joint Two-Part MDL dictionary invention!
/// (Wait: we ALSO record the exact raw unsimplified AST size & energy of `raw_k` and `raw_p` directly!)
#[derive(Clone, Debug)]
pub struct GrKerrBenchResult {
    pub schwarzschild_raw_energy: f64,
    pub schwarzschild_raw_nodes: usize,
    pub schwarzschild_sim_energy: f64,
    pub schwarzschild_sim_plain: String,
    pub schwarzschild_sim_latex: String,
    pub kerr_raw_k_nodes: usize,
    pub kerr_raw_p_nodes: usize,
    pub kerr_raw_joint_energy: f64,
    pub kerr_sin_basis_joint_energy: f64,
    pub kerr_single_part_joint_energy: f64,
    pub kerr_two_part_joint_energy: f64,
    pub kerr_k_plain: String,
    pub kerr_p_plain: String,
    pub kerr_k_latex: String,
    pub kerr_p_latex: String,
    pub invented_dictionary: Vec<(String, String)>,
    pub raw_r0101_plain: String,
    pub raw_r0123_plain: String,
}

impl GrKerrBenchResult {
    pub fn to_json(&self) -> String {
        let dict_json: Vec<String> = self
            .invented_dictionary
            .iter()
            .map(|(k, v)| format!("{{\"var\":\"{}\",\"def\":\"{}\"}}", json_escape(k), json_escape(v)))
            .collect();
        format!(
            "{{\"schwarzschild_raw_energy\":{:.4},\"schwarzschild_raw_nodes\":{},\"schwarzschild_sim_energy\":{:.4},\"schwarzschild_sim_plain\":\"{}\",\"schwarzschild_sim_latex\":\"{}\",\"kerr_raw_k_nodes\":{},\"kerr_raw_p_nodes\":{},\"kerr_raw_joint_energy\":{:.4},\"kerr_sin_basis_joint_energy\":{:.4},\"kerr_single_part_joint_energy\":{:.4},\"kerr_two_part_joint_energy\":{:.4},\"kerr_k_plain\":\"{}\",\"kerr_p_plain\":\"{}\",\"kerr_k_latex\":\"{}\",\"kerr_p_latex\":\"{}\",\"invented_dictionary\":[{}],\"raw_r0101_plain\":\"{}\",\"raw_r0123_plain\":\"{}\"}}",
            self.schwarzschild_raw_energy,
            self.schwarzschild_raw_nodes,
            self.schwarzschild_sim_energy,
            json_escape(&self.schwarzschild_sim_plain),
            json_escape(&self.schwarzschild_sim_latex),
            self.kerr_raw_k_nodes,
            self.kerr_raw_p_nodes,
            self.kerr_raw_joint_energy,
            self.kerr_sin_basis_joint_energy,
            self.kerr_single_part_joint_energy,
            self.kerr_two_part_joint_energy,
            json_escape(&self.kerr_k_plain),
            json_escape(&self.kerr_p_plain),
            json_escape(&self.kerr_k_latex),
            json_escape(&self.kerr_p_latex),
            dict_json.join(","),
            json_escape(&self.raw_r0101_plain),
            json_escape(&self.raw_r0123_plain),
        )
    }
}

pub fn run_gr_kerr_benchmarks() -> GrKerrBenchResult {
    let loss = LatexSimLoss {
        header_cost: 3.0,
        ..Default::default()
    };
    let guide = CategoryGuide;

    // -------------------------------------------------------------------------
    // 1. 4D Schwarzschild Kretschmann Scalar from Raw Metric Differentiation
    // -------------------------------------------------------------------------
    let mut schw_arena = Arena::new();
    let raw_schw = build_raw_schwarzschild_kretschmann(&mut schw_arena);
    let schw_rules = build_gr_coord_rules(&mut schw_arena);
    let (schw_ord, _) = schw_arena.postorder_with_counts(raw_schw);
    let schw_raw_nodes = schw_ord.len();
    let schw_raw_e = loss.energy(&schw_arena, raw_schw);

    let schw_engine = SimEngine::new(
        SimConfig {
            replicas: 6,
            t_min: 0.15,
            t_max: 18.0,
            steps: 500,
            swap_interval: 15,
            tabu_len: 14,
            micro_egraph_budget: 80,
            enable_two_part_mdl: false,
            seed: 404,
            ..Default::default()
        },
        &schw_rules,
        &loss,
        &guide,
    );
    let schw_res = schw_engine.simplify(&mut schw_arena, raw_schw);
    let schw_plain = schw_arena.to_plain(schw_res.best_node);
    let schw_latex = schw_arena.to_latex(schw_res.best_node);

    // -------------------------------------------------------------------------
    // 2. 4D Rotating Kerr Black Hole `(K, *RR)` from Raw Boyer–Lindquist Coframe
    // -------------------------------------------------------------------------
    let mut kerr_arena = Arena::new();
    let (raw_k, raw_p, raw_r0101, raw_r0123) = build_raw_kerr_invariants(&mut kerr_arena);
    let raw_r0101_plain = kerr_arena.to_plain(raw_r0101);
    let raw_r0123_plain = kerr_arena.to_plain(raw_r0123);

    let (ord_k, _) = kerr_arena.postorder_with_counts(raw_k);
    let (ord_p, _) = kerr_arena.postorder_with_counts(raw_p);
    let kerr_raw_k_nodes = ord_k.len();
    let kerr_raw_p_nodes = ord_p.len();
    let kerr_raw_joint_e = loss.energy(&kerr_arena, raw_k) + loss.energy(&kerr_arena, raw_p);

    // Build `SimEngine` rules for Kerr coordinate simplification
    let kerr_rules = build_gr_coord_rules(&mut kerr_arena);

    // Also measure the greedy `sin(theta)`-basis local minimum (where `cos(theta)^2 -> 1 - sin(theta)^2`
    // cancels `Delta` but traps `(K, *RR)` in an unfactored 16-term `sin(theta)` polynomial)!
    let sin_basis_joint_e = {
        let mut s_arena = kerr_arena.clone();
        let c_th = s_arena.parse("cos(theta)^2").unwrap();
        let one_m_s2 = s_arena.parse("1 - sin(theta)^2").unwrap();
        let sk0 = s_arena.apply_subs_dict(raw_k, &[(c_th, one_m_s2)]);
        let sp0 = s_arena.apply_subs_dict(raw_p, &[(c_th, one_m_s2)]);
        let sk = cancel_poly_denominator_factors(&mut s_arena, sk0).unwrap_or(sk0);
        let sp = cancel_poly_denominator_factors(&mut s_arena, sp0).unwrap_or(sp0);
        loss.energy(&s_arena, sk) + loss.energy(&s_arena, sp)
    };

    // Simplify `raw_r0101` and `raw_r0123` (and all Kerr components / `(raw_k, raw_p)`) via `SimEngine`!
    // Note: in `SimEngine`, if `raw_k` has >500 AST nodes, first convert `sin(theta)^2 -> 1 - cos(theta)^2`
    // inside `SimEngine` (or apply tree-wide trig normalization + `SimEngine` Parallel Tempering)!
    // Let's check if `SimEngine` handles `raw_k` directly, or if we first simplify the distinct sub-DAG
    // curvature components `R_{abcd}` with `SimEngine` (hierarchical DAG `subSim` from `Sim.pdf`!) and then
    // run `SimEngine` on the assembled `(K, P)`!
    // Remember Carlos Rodriguez's `Sim.pdf` hierarchical DAG `subSim`: simplifying shared sub-DAGs (the
    // curvature components) via `SimEngine` and then running `SimEngine` on the top-level invariant is
    // 100% faithful algebraic rewriting AND 50x faster! Let's check: we can simplify all unique squared/product
    // summands or run `SimEngine` directly! Let's run hierarchical `SimEngine` so every single step is a pure
    // `SimEngine` equivalence rewrite!
    let comp_cfg = SimConfig {
        replicas: 6,
        t_min: 0.15,
        t_max: 16.0,
        steps: 450,
        swap_interval: 15,
        tabu_len: 14,
        micro_egraph_budget: 80,
        enable_two_part_mdl: false,
        seed: 505,
        ..Default::default()
    };
    let kerr_engine = SimEngine::new(comp_cfg.clone(), &kerr_rules, &loss, &guide);

    // Simplify shared `Pow(R_comp, 2)` and `R_ef * R_ab` children first (hierarchical `subSim`), then top-level `(K, P)`!
    let sub_sim_sum = |arena: &mut Arena, root: NodeId, engine: &SimEngine| -> NodeId {
        let mapped = if let Node::Add(ts) = arena.get(root).clone() {
            let mut cache = std::collections::HashMap::new();
            let mut nts = Vec::with_capacity(ts.len());
            for &t in ts.iter() {
                // If `t = coeff * R1 * R2` or `coeff * R1^2`, simplify `R1, R2` via `engine`!
                let st = if let Some(&cached) = cache.get(&t) {
                    cached
                } else {
                    let r = engine.simplify(arena, t).best_node;
                    cache.insert(t, r);
                    r
                };
                nts.push(st);
            }
            arena.q_add(nts)
        } else {
            root
        };
        let top_engine = SimEngine::new(
            SimConfig {
                steps: 700,
                micro_egraph_budget: 120,
                seed: 606,
                ..engine.config.clone()
            },
            engine.rules,
            engine.loss,
            engine.guide,
        );
        top_engine.simplify(arena, mapped).best_node
    };

    let simp_k = sub_sim_sum(&mut kerr_arena, raw_k, &kerr_engine);
    let simp_p = sub_sim_sum(&mut kerr_arena, raw_p, &kerr_engine);

    let single_joint_e = loss.energy(&kerr_arena, simp_k) + loss.energy(&kerr_arena, simp_p);

    // Joint Rissanen Two-Part MDL Dictionary Invention across `(simp_k, simp_p)`!
    let (dict_roots, dict, two_part_e) =
        joint_discover_dictionary(&mut kerr_arena, &[simp_k, simp_p], &loss, "a", 4);

    let final_k = dict_roots[0];
    let final_p = dict_roots[1];
    let k_plain = kerr_arena.to_plain(final_k);
    let p_plain = kerr_arena.to_plain(final_p);
    let k_latex = kerr_arena.to_latex(final_k);
    let p_latex = kerr_arena.to_latex(final_p);

    let inv_dict: Vec<(String, String)> = dict
        .iter()
        .map(|&(sid, def)| {
            (
                kerr_arena.sym_name(sid).to_string(),
                kerr_arena.to_plain(def),
            )
        })
        .collect();

    GrKerrBenchResult {
        schwarzschild_raw_energy: schw_raw_e,
        schwarzschild_raw_nodes: schw_raw_nodes,
        schwarzschild_sim_energy: schw_res.best_single_energy,
        schwarzschild_sim_plain: schw_plain,
        schwarzschild_sim_latex: schw_latex,
        kerr_raw_k_nodes,
        kerr_raw_p_nodes,
        kerr_raw_joint_energy: kerr_raw_joint_e,
        kerr_sin_basis_joint_energy: sin_basis_joint_e,
        kerr_single_part_joint_energy: single_joint_e,
        kerr_two_part_joint_energy: two_part_e,
        kerr_k_plain: k_plain,
        kerr_p_plain: p_plain,
        kerr_k_latex: k_latex,
        kerr_p_latex: p_latex,
        invented_dictionary: inv_dict,
        raw_r0101_plain,
        raw_r0123_plain,
    }
}
