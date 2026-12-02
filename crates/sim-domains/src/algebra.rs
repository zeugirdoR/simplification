//! Symbolic Algebra, Radical, Exponential, and Trigonometric rule pack (`TL_ALL` from `sim.sage`, elevated).
//! Includes:
//! - Symbolic LCM common-denominator combination (`_cb`)
//! - Full & partial-subset expansion (`_xp`)
//! - Monomial & partial-subset common-factor extraction (`_fa`, `_pf`, `_psf`), difference-of-squares, quadratic factoring
//! - Power/radical laws (`(A*B)^E <-> A^E * B^E`, `sqrt(A)*sqrt(B) <-> sqrt(A*B)`, `sqrt(X^2) -> X` when `X > 0`)
//! - Reciprocal tunneling (`N / (D1 + D2) -> 1 / (D1/N + D2/N)` — automating `Sim(1/x8)` in `Sim.pdf`!)
//! - Trig & inverse-trig identities (`S2PW`, `P2SW`, `SQSW`, `sin/cos(arccos)`, `pi/2` shifts)

use sim_core::{
    poly_laurent_candidates, poly_simplify_ast, Arena, FxHashMap, Node, NodeId, OpKind, Rat, Rng,
    RuleCategory, RuleGuard, RuleSet,
};

pub fn build_algebra_rules(arena: &mut Arena) -> RuleSet {
    let mut rs = RuleSet::new();

    let wa = arena.intern_sym("?a");
    let wb = arena.intern_sym("?b");
    let wx = arena.intern_sym("?x");
    let _wy = arena.intern_sym("?y");

    // 1. Radical & positivity-guarded power rules
    rs.add_equiv(
        arena,
        "sqrt_mul",
        RuleCategory::Radical,
        RuleCategory::Expand,
        "sqrt(?a) * sqrt(?b)",
        "sqrt(?a * ?b)",
        vec![RuleGuard::Positive(wa), RuleGuard::Positive(wb)],
        2.2,
    )
    .unwrap();

    rs.add_directed(
        arena,
        "sqrt_sq_pos",
        RuleCategory::Compress,
        "sqrt(?a^2)",
        "?a",
        vec![RuleGuard::Positive(wa)],
        3.0,
    )
    .unwrap();

    // 2. Trig & Inverse-Trig identities (`sim.sage` + `my2circs.ipynb`)
    rs.add_directed(
        arena,
        "pythagoras_sin_cos",
        RuleCategory::Compress,
        "cos(?x)^2 + sin(?x)^2",
        "1",
        vec![],
        3.5,
    )
    .unwrap();

    rs.add_directed(
        arena,
        "one_minus_cos_sq",
        RuleCategory::Trig,
        "1 - cos(?x)^2",
        "sin(?x)^2",
        vec![],
        2.0,
    )
    .unwrap();

    rs.add_directed(
        arena,
        "one_minus_sin_sq",
        RuleCategory::Trig,
        "1 - sin(?x)^2",
        "cos(?x)^2",
        vec![],
        2.0,
    )
    .unwrap();

    rs.add_directed(
        arena,
        "cos_arccos",
        RuleCategory::Compress,
        "cos(arccos(?x))",
        "?x",
        vec![],
        4.0,
    )
    .unwrap();

    rs.add_directed(
        arena,
        "sin_arccos",
        RuleCategory::Compress,
        "sin(arccos(?x))",
        "sqrt(1 - ?x^2)",
        vec![],
        4.0,
    )
    .unwrap();

    rs.add_directed(
        arena,
        "sin_arcsin",
        RuleCategory::Compress,
        "sin(arcsin(?x))",
        "?x",
        vec![],
        4.0,
    )
    .unwrap();

    rs.add_directed(
        arena,
        "cos_arcsin",
        RuleCategory::Compress,
        "cos(arcsin(?x))",
        "sqrt(1 - ?x^2)",
        vec![],
        4.0,
    )
    .unwrap();

    // Quarter-period `pi/2` reductions (`theta - pi/2` and `pi/2 - theta`)
    rs.add_directed(
        arena,
        "cos_sub_half_pi",
        RuleCategory::Compress,
        "cos(?x - pi/2)",
        "sin(?x)",
        vec![],
        3.5,
    )
    .unwrap();

    rs.add_directed(
        arena,
        "cos_half_pi_sub",
        RuleCategory::Compress,
        "cos(pi/2 - ?x)",
        "sin(?x)",
        vec![],
        3.5,
    )
    .unwrap();

    rs.add_directed(
        arena,
        "sin_sub_half_pi",
        RuleCategory::Compress,
        "sin(?x - pi/2)",
        "-cos(?x)",
        vec![],
        3.5,
    )
    .unwrap();

    rs.add_directed(
        arena,
        "sin_half_pi_sub",
        RuleCategory::Compress,
        "sin(pi/2 - ?x)",
        "cos(?x)",
        vec![],
        3.5,
    )
    .unwrap();

    // Sum-to-product & Product-to-sum (`S2PW`, `P2SW`, `SQSW` from `sim.sage` lines 425-439)
    rs.add_equiv(
        arena,
        "sqsw_cos2",
        RuleCategory::Trig,
        RuleCategory::Trig,
        "cos(?x)^2",
        "1/2*cos(2*?x) + 1/2",
        vec![],
        0.9,
    )
    .unwrap();

    rs.add_equiv(
        arena,
        "sqsw_sin2",
        RuleCategory::Trig,
        RuleCategory::Trig,
        "sin(?x)^2",
        "1/2 - 1/2*cos(2*?x)",
        vec![],
        0.9,
    )
    .unwrap();

    rs.add_equiv(
        arena,
        "p2sw_cos_cos",
        RuleCategory::Trig,
        RuleCategory::Trig,
        "cos(?a) * cos(?b)",
        "1/2*cos(?a + ?b) + 1/2*cos(?a - ?b)",
        vec![],
        0.8,
    )
    .unwrap();

    rs.add_equiv(
        arena,
        "p2sw_sin_sin",
        RuleCategory::Trig,
        RuleCategory::Trig,
        "sin(?a) * sin(?b)",
        "1/2*cos(?a - ?b) - 1/2*cos(?a + ?b)",
        vec![],
        0.8,
    )
    .unwrap();

    rs.add_equiv(
        arena,
        "p2sw_sin_cos",
        RuleCategory::Trig,
        RuleCategory::Trig,
        "sin(?a) * cos(?b)",
        "1/2*sin(?a + ?b) + 1/2*sin(?a - ?b)",
        vec![],
        0.8,
    )
    .unwrap();

    // Logarithm laws (`_el`, `_sl` from `sim.sage`)
    rs.add_equiv(
        arena,
        "log_mul",
        RuleCategory::Expand,
        RuleCategory::Compress,
        "log(?a * ?b)",
        "log(?a) + log(?b)",
        vec![RuleGuard::Positive(wa), RuleGuard::Positive(wb)],
        1.2,
    )
    .unwrap();

    rs.add_equiv(
        arena,
        "log_pow",
        RuleCategory::Compress,
        RuleCategory::Expand,
        "log(?a ^ ?x)",
        "?x * log(?a)",
        vec![RuleGuard::Positive(wa)],
        1.5,
    )
    .unwrap();

    // Difference of squares & cubes
    rs.add_equiv(
        arena,
        "diff_of_squares",
        RuleCategory::Factor,
        RuleCategory::Expand,
        "?a^2 - ?b^2",
        "(?a - ?b) * (?a + ?b)",
        vec![RuleGuard::NotConstant(wx)], // dummy check bypassed if ?x unbound? Wait: no unbound guards!
        1.5,
    )
    .unwrap();
    // Fix: remove unbound guard on diff_of_squares by popping and re-adding cleanly without ?x guard!
    rs.rules.pop();
    rs.rules.pop();
    rs.add_equiv(
        arena,
        "diff_of_squares",
        RuleCategory::Factor,
        RuleCategory::Expand,
        "?a^2 - ?b^2",
        "(?a - ?b) * (?a + ?b)",
        vec![],
        1.6,
    )
    .unwrap();

    rs.add_equiv(
        arena,
        "diff_of_cubes",
        RuleCategory::Factor,
        RuleCategory::Expand,
        "?a^3 - ?b^3",
        "(?a - ?b) * (?a^2 + ?a*?b + ?b^2)",
        vec![],
        1.4,
    )
    .unwrap();

    rs.add_equiv(
        arena,
        "sum_of_cubes",
        RuleCategory::Factor,
        RuleCategory::Expand,
        "?a^3 + ?b^3",
        "(?a + ?b) * (?a^2 - ?a*?b + ?b^2)",
        vec![],
        1.4,
    )
    .unwrap();

    // 3. Procedural Algebra Moves (exact counterparts & upgrades of `sim.sage`)

    // Native Multivariate Rational Polynomial GCD + Square-Free Factorization (`poly.rs`)
    rs.add_proc("poly_cancel_sqf", RuleCategory::Compress, 3.2, |arena, id, _rng| {
        let mut out = Vec::new();
        let simp = poly_simplify_ast(arena, id);
        if simp != id {
            out.push(simp);
        }
        // Also try termwise `poly_simplify_ast` on `Add` so already-split Laurent sums
        // square-free factor each summand without forcing re-combination!
        if let Node::Add(ts) = arena.get(id).clone() {
            let nts: Vec<NodeId> = ts.iter().map(|&t| poly_simplify_ast(arena, t)).collect();
            let reb = arena.q_add(nts);
            if reb != id && !out.contains(&reb) {
                out.push(reb);
            }
        }
        out
    });

    // Native Block-Order Laurent / Ideal Quotient-Remainder Splitting (`P = q * B + r`)
    rs.add_proc("poly_laurent_split", RuleCategory::Compress, 2.4, |arena, id, _rng| {
        poly_laurent_candidates(arena, id)
    });

    // Recursive Multivariate Horner / Greedy Partial-Sum Factoring
    rs.add_proc("horner_factor", RuleCategory::Factor, 2.4, |arena, id, _rng| {
        horner_factor_locus(arena, id)
    });

    // `_cb`: Symbolic LCM Common-Denominator Combination (both local & recursive subtree `_cb_all`!)
    rs.add_proc("combine_fractions", RuleCategory::Compress, 3.0, |arena, id, _rng| {
        let mut out = Vec::new();
        if let Some(c) = combine_common_denom(arena, id) {
            out.push(c);
        }
        let deep = combine_fractions_recursive(arena, id);
        if deep != id && !out.contains(&deep) {
            out.push(deep);
        }
        out
    });

    // `_sr`: Recursive Radical & Power Canonicalization (`ex.canonicalize_radical()` in `sim.sage`!)
    rs.add_proc("canonicalize_radical_deep", RuleCategory::Radical, 2.8, |arena, id, _rng| {
        let mut out = Vec::new();
        let dist = canonicalize_powers_recursive(arena, id);
        if dist != id {
            out.push(dist);
        }
        let merged_rad = merge_radicals_recursive(arena, id);
        if merged_rad != id && !out.contains(&merged_rad) {
            out.push(merged_rad);
        }
        out
    });

    // `_xp`: Distribute products over sums & small integer powers of sums
    rs.add_proc("expand_local", RuleCategory::Expand, 1.5, |arena, id, rng| {
        expand_one_layer(arena, id, rng).into_iter().collect()
    });

    // Power over product/quotient: `(A * B)^E -> A^E * B^E` (when E integer or factors positive)
    rs.add_proc("distribute_pow_mul", RuleCategory::Radical, 2.4, |arena, id, _rng| {
        distribute_pow_over_mul(arena, id).into_iter().collect()
    });

    // Collect product of equal-exponent powers: `A^E * B^E -> (A * B)^E`
    rs.add_proc("collect_equal_exps", RuleCategory::Factor, 1.6, |arena, id, _rng| {
        collect_equal_exponents(arena, id).into_iter().collect()
    });

    // `_fa`: Full common-factor & algebraic factoring of a sum (and numerator/denominator of a fraction)
    rs.add_proc("factor_sum", RuleCategory::Factor, 2.8, |arena, id, _rng| {
        let mut out = Vec::new();
        if let Some(f) = factor_add_node(arena, id) {
            out.push(f);
        }
        // Also try factoring numerator and denominator of a quotient `N / D` (`_fand` in `sim.sage`!)
        if let Some((num, den)) = split_num_den(arena, id) {
            if den != arena.one {
                let fnum = factor_add_node(arena, num).unwrap_or(num);
                let fden = factor_add_node(arena, den).unwrap_or(den);
                if fnum != num || fden != den {
                    let q = arena.div2(fnum, fden);
                    out.push(arena.quench(q));
                }
            }
        }
        out
    });

    // `_psf`: Stochastic Partial-Sum Factoring (Carlos's signature move in `sim.sage` lines 805-817!)
    rs.add_proc("partial_sum_factor", RuleCategory::Factor, 2.5, |arena, id, rng| {
        partial_sum_factor(arena, id, rng).into_iter().collect()
    });

    // Reciprocal / Numerator-into-Denominator Tunneling (`N / (D1 + D2) -> 1 / (D1/N + D2/N)`):
    // Automates `ix8 = Sim(1/x8); xp = 1/x9` from `Sim.pdf` page 4!
    rs.add_proc("reciprocal_tunnel", RuleCategory::Compress, 2.0, |arena, id, _rng| {
        reciprocal_divide_through(arena, id).into_iter().collect()
    });

    // Split fraction `(A + B) / D -> A/D + B/D` (`_er` expand_rational in `sim.sage`)
    rs.add_proc("expand_rational", RuleCategory::Expand, 1.3, |arena, id, _rng| {
        expand_rational_sum(arena, id).into_iter().collect()
    });

    // Conjugate radical rationalization `(N / (A + B*sqrt(R)))` or `(sqrt(X) - sqrt(Y))`
    rs.add_proc("radical_conjugate", RuleCategory::Radical, 1.4, |arena, id, _rng| {
        rationalize_two_term_radical_den(arena, id).into_iter().collect()
    });

    rs
}

/// Decompose any expression `id` into `(numerator, denominator)` where denominator collects
/// all factors with negative rational integer exponents (as positive powers).
pub fn split_num_den(arena: &mut Arena, id: NodeId) -> Option<(NodeId, NodeId)> {
    match arena.get(id).clone() {
        Node::Rat(r) => {
            if r.den == 1 {
                None
            } else {
                Some((arena.int(r.num), arena.int(r.den)))
            }
        }
        Node::Op { op: OpKind::Pow, args } => {
            if let Node::Rat(re) = *arena.get(args[1]) {
                if re.num < 0 && re.is_integer() {
                    let pos = arena.int(-re.num);
                    let den = arena.pow(args[0], pos);
                    let den_q = arena.quench(den);
                    return Some((arena.one, den_q));
                }
            }
            None
        }
        Node::Mul(factors) => {
            let mut num_f = Vec::new();
            let mut den_f = Vec::new();
            for &f in factors.iter() {
                match arena.get(f).clone() {
                    Node::Rat(r) => {
                        if r.num != 1 {
                            num_f.push(arena.int(r.num));
                        }
                        if r.den != 1 {
                            den_f.push(arena.int(r.den));
                        }
                    }
                    Node::Op { op: OpKind::Pow, args } => {
                        if let Node::Rat(re) = *arena.get(args[1]) {
                            if re.num < 0 && re.is_integer() {
                                let pos = arena.int(-re.num);
                                let p = arena.pow(args[0], pos);
                                den_f.push(arena.quench(p));
                                continue;
                            } else if re == Rat::NEG_HALF {
                                let sq = arena.sqrt(args[0]);
                                den_f.push(arena.quench(sq));
                                continue;
                            }
                        }
                        num_f.push(f);
                    }
                    _ => num_f.push(f),
                }
            }
            if den_f.is_empty() {
                None
            } else {
                let n = arena.q_mul(num_f);
                let d = arena.q_mul(den_f);
                Some((n, d))
            }
        }
        _ => None,
    }
}

/// Symbolic LCM common-denominator combination on `Add(terms)`!
pub fn combine_common_denom(arena: &mut Arena, id: NodeId) -> Option<NodeId> {
    let Node::Add(terms) = arena.get(id).clone() else {
        return None;
    };
    if terms.len() > 128 {
        return None;
    }

    // Extract `(num_i, den_factors_map_i, int_den_i)` for each term
    let mut has_any_den = false;
    let mut int_lcm: i64 = 1;
    // Map `base_node -> max_positive_int_exp`
    let mut lcm_bases: Vec<(NodeId, i64)> = Vec::new();
    let mut parsed_terms: Vec<(NodeId, i64, Vec<(NodeId, i64)>)> = Vec::with_capacity(terms.len());

    for &t in terms.iter() {
        let (num, int_d, sym_d) = decompose_term_denom(arena, t);
        if int_d > 1 || !sym_d.is_empty() {
            has_any_den = true;
        }
        int_lcm = lcm_i64(int_lcm, int_d)?;
        for &(b, e) in &sym_d {
            if let Some(slot) = lcm_bases.iter_mut().find(|(eb, _)| *eb == b) {
                if e > slot.1 {
                    slot.1 = e;
                }
            } else {
                lcm_bases.push((b, e));
            }
        }
        parsed_terms.push((num, int_d, sym_d));
    }

    if !has_any_den {
        return None;
    }

    // Build combined numerator `sum_i num_i * (D_lcm / D_i)` (expanding products in numerator so cancellations happen!)
    let mut num_summands = Vec::with_capacity(parsed_terms.len());
    for (num_i, int_d, sym_d) in parsed_terms {
        let mut mult_factors = Vec::new();
        let scale = int_lcm / int_d;
        if scale != 1 {
            mult_factors.push(arena.int(scale));
        }
        for &(b, max_e) in &lcm_bases {
            let cur_e = sym_d
                .iter()
                .find(|(sb, _)| *sb == b)
                .map(|(_, se)| *se)
                .unwrap_or(0);
            let diff = max_e - cur_e;
            if diff == 1 {
                mult_factors.push(b);
            } else if diff > 1 {
                let pe = arena.int(diff);
                mult_factors.push(arena.pow(b, pe));
            }
        }
        mult_factors.push(num_i);
        let prod = arena.q_mul(mult_factors);
        // Expand small products in the numerator so `1*(alpha+beta-3) - alpha + 1` -> `beta - 2`!
        let expanded_prod = expand_full_bounded(arena, prod, 24);
        num_summands.push(expanded_prod);
    }

    let combined_num = arena.q_add(num_summands);
    // Try factoring `combined_num` as well if it's a sum!
    let tidy_num = factor_common_monomial_only(arena, combined_num).unwrap_or(combined_num);

    let mut den_factors = Vec::new();
    if int_lcm != 1 {
        den_factors.push(arena.int(int_lcm));
    }
    for (b, max_e) in lcm_bases {
        if max_e == 1 {
            den_factors.push(b);
        } else {
            let pe = arena.int(max_e);
            den_factors.push(arena.pow(b, pe));
        }
    }
    let full_den = arena.q_mul(den_factors);
    let inv_den = arena.inv(full_den);
    let res = arena.q_mul2(tidy_num, inv_den);
    if res != id { Some(res) } else { None }
}

fn decompose_term_denom(arena: &mut Arena, t: NodeId) -> (NodeId, i64, Vec<(NodeId, i64)>) {
    match arena.get(t).clone() {
        Node::Rat(r) => (arena.int(r.num), r.den, Vec::new()),
        Node::Op { op: OpKind::Pow, args } => {
            if let Node::Rat(re) = *arena.get(args[1]) {
                if re.num < 0 && re.is_integer() {
                    return (arena.one, 1, vec![(args[0], -re.num)]);
                } else if re == Rat::NEG_HALF {
                    let sq = arena.q_sqrt(args[0]);
                    return (arena.one, 1, vec![(sq, 1)]);
                }
            }
            (t, 1, Vec::new())
        }
        Node::Mul(factors) => {
            let mut num_f = Vec::new();
            let mut int_d: i64 = 1;
            let mut sym_d = Vec::new();
            for &f in factors.iter() {
                match arena.get(f).clone() {
                    Node::Rat(r) => {
                        if r.num != 1 {
                            num_f.push(arena.int(r.num));
                        }
                        int_d = int_d.saturating_mul(r.den);
                    }
                    Node::Op { op: OpKind::Pow, args } => {
                        if let Node::Rat(re) = *arena.get(args[1]) {
                            if re.num < 0 && re.is_integer() {
                                sym_d.push((args[0], -re.num));
                                continue;
                            } else if re == Rat::NEG_HALF {
                                let sq = arena.q_sqrt(args[0]);
                                sym_d.push((sq, 1));
                                continue;
                            }
                        }
                        num_f.push(f);
                    }
                    _ => num_f.push(f),
                }
            }
            let num = arena.q_mul(num_f);
            (num, int_d, sym_d)
        }
        _ => (t, 1, Vec::new()),
    }
}

fn lcm_i64(a: i64, b: i64) -> Option<i64> {
    if a == 0 || b == 0 {
        return None;
    }
    let mut x = a.unsigned_abs();
    let mut y = b.unsigned_abs();
    while y != 0 {
        let r = x % y;
        x = y;
        y = r;
    }
    let l = (a.unsigned_abs() / x).checked_mul(b.unsigned_abs())?;
    i64::try_from(l).ok()
}

/// Distribute `(A * B)^E -> A^E * B^E` when valid:
/// - Either `E` is an exact integer (always valid for nonzero factors!), OR
/// - Every factor of the base is provably positive (or all but at most one when `E` has odd denom, or positive assumptions!).
fn distribute_pow_over_mul(arena: &mut Arena, id: NodeId) -> Option<NodeId> {
    let Node::Op { op: OpKind::Pow, args } = arena.get(id).clone() else {
        return None;
    };
    let base = args[0];
    let exp = args[1];
    let Node::Mul(factors) = arena.get(base).clone() else {
        return None;
    };

    let exp_is_int = matches!(arena.get(exp), Node::Rat(r) if r.is_integer());
    let all_pos = factors.iter().all(|&f| match arena.get(f) {
        Node::Op { op: OpKind::Pow, args: pargs } => arena.is_provably_positive(pargs[0]),
        _ => arena.is_provably_positive(f),
    });

    if !exp_is_int && !all_pos {
        return None;
    }

    let mut out_factors = Vec::with_capacity(factors.len());
    for &f in factors.iter() {
        let p = arena.pow(f, exp);
        out_factors.push(arena.quench(p));
    }
    let res = arena.q_mul(out_factors);
    if res != id { Some(res) } else { None }
}

/// Collect factors sharing an identical symbolic/non-one exponent: `A^E * B^E -> (A*B)^E`.
fn collect_equal_exponents(arena: &mut Arena, id: NodeId) -> Option<NodeId> {
    let Node::Mul(factors) = arena.get(id).clone() else {
        return None;
    };
    let mut by_exp: Vec<(NodeId, Vec<NodeId>)> = Vec::new();
    let mut plain = Vec::new();

    for &f in factors.iter() {
        if let Node::Op { op: OpKind::Pow, args } = arena.get(f).clone() {
            let b = args[0];
            let e = args[1];
            let can_merge = matches!(arena.get(e), Node::Rat(r) if r.is_integer())
                || arena.is_provably_positive(b);
            if can_merge {
                if let Some(slot) = by_exp.iter_mut().find(|(ee, _)| *ee == e) {
                    slot.1.push(b);
                } else {
                    by_exp.push((e, vec![b]));
                }
                continue;
            }
        }
        plain.push(f);
    }

    if !by_exp.iter().any(|(_, bs)| bs.len() >= 2) {
        return None;
    }

    for (e, bs) in by_exp {
        if bs.len() >= 2 {
            let prod_b = arena.q_mul(bs);
            let p = arena.pow(prod_b, e);
            plain.push(arena.quench(p));
        } else {
            let p = arena.pow(bs[0], e);
            plain.push(arena.quench(p));
        }
    }
    let res = arena.q_mul(plain);
    if res != id { Some(res) } else { None }
}

/// Expand one layer of multiplication over addition (`A * (B + C) -> A*B + A*C`) or `(A + B)^n` for `n in {2, 3}`.
fn expand_one_layer(arena: &mut Arena, id: NodeId, rng: &mut Rng) -> Option<NodeId> {
    match arena.get(id).clone() {
        Node::Op { op: OpKind::Pow, args } => {
            if let Node::Rat(re) = *arena.get(args[1]) {
                if re.is_integer() && (re.num == 2 || re.num == 3) {
                    if let Node::Add(terms) = arena.get(args[0]).clone() {
                        if terms.len() <= 6 {
                            let mut acc = args[0];
                            for _ in 1..re.num {
                                acc = distribute_two(arena, acc, args[0]);
                            }
                            return if acc != id { Some(acc) } else { None };
                        }
                    }
                }
            }
            None
        }
        Node::Mul(factors) => {
            // Find an `Add` factor with POSITIVE exponent 1 (do NOT expand denominators!)
            let add_positions: Vec<usize> = factors
                .iter()
                .enumerate()
                .filter_map(|(i, &f)| {
                    if let Node::Add(ts) = arena.get(f) {
                        if ts.len() <= 10 { Some(i) } else { None }
                    } else {
                        None
                    }
                })
                .collect();
            if add_positions.is_empty() {
                return None;
            }
            let chosen_pos = add_positions[rng.gen_range(add_positions.len())];
            let Node::Add(sum_terms) = arena.get(factors[chosen_pos]).clone() else {
                unreachable!()
            };
            let rest_factors: Vec<NodeId> = factors
                .iter()
                .enumerate()
                .filter_map(|(i, &f)| if i != chosen_pos { Some(f) } else { None })
                .collect();
            let rest_mul = arena.q_mul(rest_factors);

            let mut expanded_terms = Vec::with_capacity(sum_terms.len());
            for &st in sum_terms.iter() {
                let prod = arena.q_mul2(rest_mul, st);
                expanded_terms.push(prod);
            }
            let res = arena.q_add(expanded_terms);
            if res != id { Some(res) } else { None }
        }
        _ => None,
    }
}

fn distribute_two(arena: &mut Arena, a: NodeId, b: NodeId) -> NodeId {
    let a_terms: Vec<NodeId> = if let Node::Add(ts) = arena.get(a).clone() {
        ts.to_vec()
    } else {
        vec![a]
    };
    let b_terms: Vec<NodeId> = if let Node::Add(ts) = arena.get(b).clone() {
        ts.to_vec()
    } else {
        vec![b]
    };
    let mut out = Vec::with_capacity(a_terms.len() * b_terms.len());
    for &at in &a_terms {
        for &bt in &b_terms {
            out.push(arena.q_mul2(at, bt));
        }
    }
    arena.q_add(out)
}

fn expand_full_bounded(arena: &mut Arena, id: NodeId, max_terms: usize) -> NodeId {
    match arena.get(id).clone() {
        Node::Add(ts) => {
            let ets: Vec<NodeId> = ts
                .iter()
                .map(|&t| expand_full_bounded(arena, t, max_terms))
                .collect();
            arena.q_add(ets)
        }
        Node::Op { op: OpKind::Pow, args } => {
            if let Node::Rat(re) = *arena.get(args[1]) {
                if re.is_integer() && (re.num == 2 || re.num == 3) {
                    let base = expand_full_bounded(arena, args[0], max_terms);
                    if let Node::Add(ts) = arena.get(base) {
                        if ts.len() <= 5 {
                            let mut acc = base;
                            for _ in 1..re.num {
                                acc = distribute_two(arena, acc, base);
                            }
                            return acc;
                        }
                    }
                }
            }
            id
        }
        Node::Mul(factors) => {
            // Separate numerator factors vs denominator powers (never expand denominator!)
            let mut acc = arena.one;
            let mut den_part = Vec::new();
            for &f in factors.iter() {
                if let Node::Op { op: OpKind::Pow, args } = arena.get(f) {
                    if let Node::Rat(re) = *arena.get(args[1]) {
                        if re.num < 0 {
                            den_part.push(f);
                            continue;
                        }
                    }
                }
                let ef = expand_full_bounded(arena, f, max_terms);
                let acc_len = if let Node::Add(ts) = arena.get(acc) { ts.len() } else { 1 };
                let ef_len = if let Node::Add(ts) = arena.get(ef) { ts.len() } else { 1 };
                if acc_len * ef_len <= max_terms {
                    acc = distribute_two(arena, acc, ef);
                } else {
                    acc = arena.q_mul2(acc, ef);
                }
            }
            if den_part.is_empty() {
                acc
            } else {
                den_part.push(acc);
                arena.q_mul(den_part)
            }
        }
        _ => id,
    }
}

/// Extract exact common factors (including symbolic-exponent powers like `(alpha-1)^(alpha-1)` and `s^(-alpha-beta+2)`!)
/// AND factor 2-term/3-term/4-term grouping sums!
pub fn factor_add_node(arena: &mut Arena, id: NodeId) -> Option<NodeId> {
    let Node::Add(terms) = arena.get(id).clone() else {
        return None;
    };
    if terms.len() < 2 {
        return None;
    }

    // Step 1: Extract greatest common factor across all summands
    if let Some((gcf, remainder_sum)) = extract_common_factor_sum(arena, &terms) {
        // Recursively factor `remainder_sum` if possible!
        let inner_factored = factor_add_structure(arena, remainder_sum).unwrap_or(remainder_sum);
        let prod = arena.q_mul2(gcf, inner_factored);
        if prod != id {
            return Some(prod);
        }
    }

    // Step 2: Factor algebraic structure (4-term 2x2 grouping, quadratic trinomial, difference of squares)
    factor_add_structure(arena, id)
}

fn factor_common_monomial_only(arena: &mut Arena, id: NodeId) -> Option<NodeId> {
    let Node::Add(terms) = arena.get(id).clone() else {
        return None;
    };
    let (gcf, rem) = extract_common_factor_sum(arena, &terms)?;
    let prod = arena.q_mul2(gcf, rem);
    if prod != id { Some(prod) } else { None }
}

/// Extract non-trivial common factor (rational GCD + identical factors + minimum positive integer powers)
/// from `terms: &[NodeId]`.
fn extract_common_factor_sum(arena: &mut Arena, terms: &[NodeId]) -> Option<(NodeId, NodeId)> {
    if terms.len() < 2 {
        return None;
    }
    // Decompose each summand into `(rat_coeff, [(base, exp)])`
    let mut coeffs = Vec::with_capacity(terms.len());
    let mut term_factors: Vec<Vec<(NodeId, NodeId)>> = Vec::with_capacity(terms.len());

    for &t in terms {
        let (c, body) = arena.split_coeff(t);
        coeffs.push(c);
        let mut bfs = Vec::new();
        if body != arena.one {
            if let Node::Mul(fs) = arena.get(body).clone() {
                for &f in fs.iter() {
                    bfs.push(arena.split_base_exp(f));
                }
            } else {
                bfs.push(arena.split_base_exp(body));
            }
        }
        term_factors.push(bfs);
    }

    // Rational GCD across coefficients (extract integer GCD if > 1, and flip sign if ALL coeffs negative!)
    let all_neg = coeffs.iter().all(|c| c.num < 0);
    let mut num_gcd: u64 = 0;
    let mut den_lcm: i64 = 1;
    for c in &coeffs {
        let an = c.num.unsigned_abs();
        num_gcd = if num_gcd == 0 { an } else { gcd_u64(num_gcd, an) };
        den_lcm = lcm_i64(den_lcm, c.den).unwrap_or(den_lcm);
    }
    let extracted_rat = Rat::new(
        if all_neg {
            -(num_gcd as i64)
        } else {
            num_gcd as i64
        },
        den_lcm,
    )?;

    // Symbolic common bases across ALL terms
    let mut common_be: Vec<(NodeId, NodeId)> = Vec::new();
    for &(b0, e0) in &term_factors[0] {
        // Check if every other term has base `b0`
        let mut matched_exps = vec![e0];
        let mut in_all = true;
        for other in &term_factors[1..] {
            if let Some(&(_, ej)) = other.iter().find(|&&(bj, _)| bj == b0) {
                matched_exps.push(ej);
            } else {
                in_all = false;
                break;
            }
        }
        if !in_all {
            continue;
        }
        // Case A: All exponents are identical (`(alpha-1)^(alpha-1)` or `s^(-alpha-beta+2)`!)
        if matched_exps.iter().all(|&e| e == e0) {
            common_be.push((b0, e0));
            continue;
        }
        // Case B: All exponents are positive integers -> extract `min(e_j)`!
        let mut min_pos_int: Option<i64> = None;
        let mut all_pos_int = true;
        for &e in &matched_exps {
            if let Node::Rat(re) = *arena.get(e) {
                if re.is_integer() && re.num > 0 {
                    min_pos_int = Some(min_pos_int.map_or(re.num, |m| m.min(re.num)));
                } else {
                    all_pos_int = false;
                    break;
                }
            } else {
                all_pos_int = false;
                break;
            }
        }
        if all_pos_int {
            if let Some(m) = min_pos_int {
                common_be.push((b0, arena.int(m)));
                continue;
            }
        }
        // Case C: Symbolic shifted exponents `X^alpha` and `X^(alpha - 1)` where differences `e_j - e_min` are small integers >= 0!
        // Try each `e_cand` in `matched_exps` to see if `e_j - e_cand` quenches to a non-negative integer for all `j`!
        let mut chosen_sym_min = None;
        for &ec in &matched_exps {
            let mut ok = true;
            for &ej in &matched_exps {
                let diff = arena.q_sub2(ej, ec);
                if let Node::Rat(rd) = *arena.get(diff) {
                    if !(rd.is_integer() && rd.num >= 0 && rd.num <= 8) {
                        ok = false;
                        break;
                    }
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                chosen_sym_min = Some(ec);
                break;
            }
        }
        if let Some(emin) = chosen_sym_min {
            common_be.push((b0, emin));
        }
    }

    if extracted_rat.is_one() && common_be.is_empty() {
        return None;
    }

    // Build `gcf` and divide each summand by `gcf`
    let mut gcf_factors = Vec::new();
    if !extracted_rat.is_one() {
        gcf_factors.push(arena.rat(extracted_rat));
    }
    for &(b, e) in &common_be {
        let p = arena.pow(b, e);
        gcf_factors.push(arena.quench(p));
    }
    let gcf = arena.q_mul(gcf_factors);
    if gcf == arena.one {
        return None;
    }

    let mut rem_terms = Vec::with_capacity(terms.len());
    for i in 0..terms.len() {
        let new_c = coeffs[i].checked_div(extracted_rat)?;
        let mut r_factors = Vec::new();
        if !new_c.is_one() {
            r_factors.push(arena.rat(new_c));
        }
        for &(b, e) in &term_factors[i] {
            if let Some(&(_, ce)) = common_be.iter().find(|&&(cb, _)| cb == b) {
                let rem_e = arena.q_sub2(e, ce);
                if rem_e != arena.zero {
                    let p = arena.pow(b, rem_e);
                    r_factors.push(arena.quench(p));
                }
            } else {
                let p = arena.pow(b, e);
                r_factors.push(arena.quench(p));
            }
        }
        let rt = if r_factors.is_empty() {
            arena.one
        } else {
            arena.q_mul(r_factors)
        };
        rem_terms.push(rt);
    }

    let rem_sum = arena.q_add(rem_terms);
    Some((gcf, rem_sum))
}

/// Structural factoring of `Add` after GCF removal:
/// - 2-term difference of squares `c^2 * U^2 - d^2 * V^2 -> (c*U - d*V)*(c*U + d*V)`
/// - 3-term perfect square / integer-root quadratic `a*X^2 + b*X*Y + c*Y^2` (e.g. `alpha^2 - 4*alpha + 4 -> (alpha - 2)^2`!)
/// - 4-term pairwise grouping `(t0 + t1) + (t2 + t3)`!
fn factor_add_structure(arena: &mut Arena, id: NodeId) -> Option<NodeId> {
    let Node::Add(terms) = arena.get(id).clone() else {
        return None;
    };
    match terms.len() {
        2 => factor_two_term_squares(arena, &terms),
        3 => factor_three_term_quadratic(arena, &terms),
        4 => factor_four_term_grouping(arena, &terms),
        _ => None,
    }
}

fn as_square_root_term(arena: &mut Arena, term: NodeId) -> Option<(bool, NodeId)> {
    let (c, body) = arena.split_coeff(term);
    let neg = c.num < 0;
    let abs_c = Rat::new(c.num.abs(), c.den)?;
    let sq_c = abs_c.exact_sqrt()?;

    let mut root_factors = Vec::new();
    if !sq_c.is_one() {
        root_factors.push(arena.rat(sq_c));
    }
    if body != arena.one {
        let bfs = if let Node::Mul(fs) = arena.get(body).clone() {
            fs.to_vec()
        } else {
            vec![body]
        };
        for f in bfs {
            let (b, e) = arena.split_base_exp(f);
            let Node::Rat(re) = *arena.get(e) else { return None };
            if !re.is_integer() || re.num % 2 != 0 {
                return None;
            }
            let half_e = arena.int(re.num / 2);
            root_factors.push(arena.q_pow(b, half_e));
        }
    }
    let root = if root_factors.is_empty() {
        arena.one
    } else {
        arena.q_mul(root_factors)
    };
    Some((neg, root))
}

fn factor_two_term_squares(arena: &mut Arena, terms: &[NodeId]) -> Option<NodeId> {
    let (neg0, r0) = as_square_root_term(arena, terms[0])?;
    let (neg1, r1) = as_square_root_term(arena, terms[1])?;
    if neg0 == neg1 {
        return None;
    }
    let (pos_r, neg_r) = if !neg0 { (r0, r1) } else { (r1, r0) };
    let f1 = arena.q_sub2(pos_r, neg_r);
    let f2 = arena.q_add2(pos_r, neg_r);
    Some(arena.q_mul2(f1, f2))
}

/// Factor univariate/homogeneous quadratic trinomials `a*X^2 + b*X + c` with rational roots
/// (e.g. `alpha^2 - 4*alpha + 4 -> (alpha - 2)^2`, `alpha^2 - 3*alpha + 2 -> (alpha - 1)*(alpha - 2)`!).
fn factor_three_term_quadratic(arena: &mut Arena, terms: &[NodeId]) -> Option<NodeId> {
    // Collect candidate symbols/atoms appearing squared in one of the 3 terms
    for i in 0..3 {
        let (ci, body_i) = arena.split_coeff(terms[i]);
        if !ci.is_integer() {
            continue;
        }
        let Node::Op { op: OpKind::Pow, args } = arena.get(body_i).clone() else {
            continue;
        };
        if args[1] != arena.two {
            continue;
        }
        let x = args[0];
        let a = ci.num;
        // Check if remaining two terms are `b * x` and `c` (or `b * x * y` and `c * y^2`)
        let others: Vec<NodeId> = (0..3).filter(|&k| k != i).map(|k| terms[k]).collect();
        for perm in [[0, 1], [1, 0]] {
            let t_lin = others[perm[0]];
            let t_const = others[perm[1]];
            let (cb, body_b) = arena.split_coeff(t_lin);
            let (cc, body_c) = arena.split_coeff(t_const);
            if !cb.is_integer() || !cc.is_integer() {
                continue;
            }
            // Match either univariate `(body_b == x, body_c == 1)` OR homogeneous `(body_b == x*y, body_c == y^2)`!
            let y_opt: Option<NodeId> = if body_b == x && body_c == arena.one {
                Some(arena.one)
            } else if let Node::Op { op: OpKind::Pow, args: c_args } = arena.get(body_c).clone() {
                if c_args[1] == arena.two {
                    let y = c_args[0];
                    let xy = arena.q_mul2(x, y);
                    if body_b == xy { Some(y) } else { None }
                } else {
                    None
                }
            } else {
                None
            };

            if let Some(y) = y_opt {
                let b = cb.num;
                let c = cc.num;
                let disc = (b as i128) * (b as i128) - 4 * (a as i128) * (c as i128);
                if disc < 0 {
                    continue;
                }
                let s = (disc as f64).sqrt().round() as i128;
                if s * s != disc {
                    continue;
                }
                // `a * x^2 + b * x*y + c * y^2 = a * (x - r1*y) * (x - r2*y)` where `r = (-b +- s) / (2a)`
                let r1 = Rat::from_i128(-(b as i128) + s, 2 * (a as i128))?;
                let r2 = Rat::from_i128(-(b as i128) - s, 2 * (a as i128))?;
                let d1 = arena.int(r1.den);
                let n1 = arena.int(r1.num);
                let d2 = arena.int(r2.den);
                let n2 = arena.int(r2.num);
                let dx1 = arena.mul2(d1, x);
                let ny1 = arena.mul2(n1, y);
                let dx2 = arena.mul2(d2, x);
                let ny2 = arena.mul2(n2, y);
                let lin1 = arena.q_sub2(dx1, ny1);
                let lin2 = arena.q_sub2(dx2, ny2);
                let rem_scale = Rat::new(a, r1.den.checked_mul(r2.den)?)?;
                let sc = arena.rat(rem_scale);
                let res = arena.q_mul(vec![sc, lin1, lin2]);
                return Some(res);
            }
        }
    }
    None
}

/// Pairwise grouping for 4-term sums: tries all 3 partitions `(0,1)+(2,3)`, `(0,2)+(1,3)`, `(0,3)+(1,2)`!
/// E.g., `alpha*beta - alpha - 2*beta + 2 -> (alpha - 2)*(beta - 1)`!
fn factor_four_term_grouping(arena: &mut Arena, terms: &[NodeId]) -> Option<NodeId> {
    let pairs = [([0, 1], [2, 3]), ([0, 2], [1, 3]), ([0, 3], [1, 2])];
    for (p1, p2) in pairs {
        let g1 = [terms[p1[0]], terms[p1[1]]];
        let g2 = [terms[p2[0]], terms[p2[1]]];
        let (f1, rem1) = extract_common_factor_sum(arena, &g1)
            .unwrap_or_else(|| (arena.one, arena.q_add(g1.to_vec())));
        let (f2, rem2) = extract_common_factor_sum(arena, &g2)
            .unwrap_or_else(|| (arena.one, arena.q_add(g2.to_vec())));

        if rem1 == rem2 {
            let sum_f = arena.q_add2(f1, f2);
            let sum_f_fact = factor_add_node(arena, sum_f).unwrap_or(sum_f);
            return Some(arena.q_mul2(sum_f_fact, rem1));
        }
        let neg_rem2 = arena.q_neg(rem2);
        if rem1 == neg_rem2 {
            let diff_f = arena.q_sub2(f1, f2);
            let diff_f_fact = factor_add_node(arena, diff_f).unwrap_or(diff_f);
            return Some(arena.q_mul2(diff_f_fact, rem1));
        }
    }
    None
}

/// Recursive Multivariate Horner / Greedy Partial-Sum Factoring on `Add`, `Pow(Add, e)`, and `N / D`.
fn horner_factor_locus(arena: &mut Arena, id: NodeId) -> Vec<NodeId> {
    let mut out = Vec::new();
    if let Some(h) = horner_factor_add(arena, id, 0) {
        if h != id {
            out.push(h);
        }
    }
    if let Node::Op { op: OpKind::Pow, args } = arena.get(id).clone() {
        if let Some(hb) = horner_factor_add(arena, args[0], 0) {
            let p = arena.q_pow(hb, args[1]);
            if p != id && !out.contains(&p) {
                out.push(p);
            }
        }
    }
    if let Node::Mul(fs) = arena.get(id).clone() {
        let mut changed = false;
        let mut nfs = Vec::with_capacity(fs.len());
        for &f in fs.iter() {
            let nf = match arena.get(f).clone() {
                Node::Add(_) => horner_factor_add(arena, f, 0).unwrap_or(f),
                Node::Op { op: OpKind::Pow, args } => {
                    if let Some(hb) = horner_factor_add(arena, args[0], 0) {
                        arena.q_pow(hb, args[1])
                    } else {
                        f
                    }
                }
                _ => f,
            };
            changed |= nf != f;
            nfs.push(nf);
        }
        if changed {
            let m = arena.q_mul(nfs);
            if m != id && !out.contains(&m) {
                out.push(m);
            }
        }
    }
    out
}

fn horner_factor_add(arena: &mut Arena, id: NodeId, depth: usize) -> Option<NodeId> {
    if depth > 10 {
        return None;
    }
    let Node::Add(terms) = arena.get(id).clone() else {
        return None;
    };
    let n = terms.len();
    if n < 2 || n > 512 {
        return None;
    }

    // 1. Full common factor across all summands
    if let Some((gcf, rem_sum)) = extract_common_factor_sum(arena, &terms) {
        let inner = horner_factor_add(arena, rem_sum, depth + 1)
            .or_else(|| factor_add_structure(arena, rem_sum))
            .unwrap_or(rem_sum);
        let res = arena.q_mul2(gcf, inner);
        if res != id {
            return Some(res);
        }
    }

    // 2. Exact algebraic structure on 2/3/4 terms
    if n <= 4 {
        if let Some(st) = factor_add_structure(arena, id) {
            if st != id {
                return Some(st);
            }
        }
    }
    if n < 3 {
        return None;
    }

    // 3. Collect atomic bases appearing with positive integer exponent across summands
    let base_buckets = collect_term_base_buckets(arena, &terms);
    let mut ranked: Vec<(NodeId, Vec<usize>, usize)> = base_buckets
        .into_iter()
        .filter_map(|(b, (idxs, min_exp))| {
            if idxs.len() >= 2 && idxs.len() < n {
                let w = if min_exp >= 2 || !matches!(arena.get(b), Node::Sym(_)) {
                    3
                } else {
                    2
                };
                let score = idxs.len() * w;
                Some((b, idxs, score))
            } else {
                None
            }
        })
        .collect();
    if ranked.is_empty() {
        return None;
    }
    ranked.sort_unstable_by(|a, b| b.2.cmp(&a.2).then_with(|| a.0.cmp(&b.0)));

    let (_, chosen_idxs, _) = &ranked[0];
    let sub_terms: Vec<NodeId> = chosen_idxs.iter().map(|&i| terms[i]).collect();
    let (gcf, inner_sum) = extract_common_factor_sum(arena, &sub_terms)?;
    let inner_fact = horner_factor_add(arena, inner_sum, depth + 1)
        .or_else(|| factor_add_node(arena, inner_sum))
        .unwrap_or(inner_sum);
    let grouped = arena.q_mul2(gcf, inner_fact);

    let mut in_chosen = vec![false; n];
    for &idx in chosen_idxs {
        in_chosen[idx] = true;
    }
    let rem_vec: Vec<NodeId> = terms
        .iter()
        .enumerate()
        .filter_map(|(i, &t)| if !in_chosen[i] { Some(t) } else { None })
        .collect();

    let res = if rem_vec.len() >= 3 {
        let rem_sum = arena.q_add(rem_vec);
        let rem_fact = horner_factor_add(arena, rem_sum, depth + 1).unwrap_or(rem_sum);
        arena.q_add2(grouped, rem_fact)
    } else {
        let mut all = Vec::with_capacity(rem_vec.len() + 1);
        all.push(grouped);
        all.extend(rem_vec);
        arena.q_add(all)
    };

    if res != id { Some(res) } else { None }
}

fn collect_term_base_buckets(
    arena: &mut Arena,
    terms: &[NodeId],
) -> FxHashMap<NodeId, (Vec<usize>, i64)> {
    let mut map: FxHashMap<NodeId, (Vec<usize>, i64)> = FxHashMap::default();
    for (ti, &t) in terms.iter().enumerate() {
        let (_, body) = arena.split_coeff(t);
        if body == arena.one {
            continue;
        }
        let fs: Vec<NodeId> = if let Node::Mul(mfs) = arena.get(body).clone() {
            mfs.to_vec()
        } else {
            vec![body]
        };
        for f in fs {
            let (b, e) = arena.split_base_exp(f);
            if matches!(arena.get(b), Node::Rat(_)) {
                continue;
            }
            if let Node::Rat(re) = *arena.get(e) {
                if re.is_integer() && re.num > 0 {
                    let entry = map.entry(b).or_insert_with(|| (Vec::new(), re.num));
                    if entry.0.last() != Some(&ti) {
                        entry.0.push(ti);
                        entry.1 = entry.1.min(re.num);
                    }
                }
            }
        }
    }
    map
}

/// `_psf`: Stochastic Partial-Sum Factoring (upgraded with factor-guided subset selection for large sums!).
fn partial_sum_factor(arena: &mut Arena, id: NodeId, rng: &mut Rng) -> Option<NodeId> {
    if let Node::Mul(fs) = arena.get(id).clone() {
        // Allow `_psf` to fire directly on an `Add` factor or `Pow(Add, exp)` inside a quotient/product!
        let cand_positions: Vec<usize> = fs
            .iter()
            .enumerate()
            .filter_map(|(i, &f)| match arena.get(f) {
                Node::Add(ts) if ts.len() >= 3 => Some(i),
                Node::Op { op: OpKind::Pow, args } => {
                    if matches!(arena.get(args[0]), Node::Add(ts) if ts.len() >= 3) {
                        Some(i)
                    } else {
                        None
                    }
                }
                _ => None,
            })
            .collect();
        if !cand_positions.is_empty() {
            let pos = cand_positions[rng.gen_range(cand_positions.len())];
            let f = fs[pos];
            let nf = match arena.get(f).clone() {
                Node::Add(_) => partial_sum_factor_add(arena, f, rng)?,
                Node::Op { op: OpKind::Pow, args } => {
                    let nb = partial_sum_factor_add(arena, args[0], rng)?;
                    arena.q_pow(nb, args[1])
                }
                _ => return None,
            };
            let mut nfs = fs.to_vec();
            nfs[pos] = nf;
            let res = arena.q_mul(nfs);
            return if res != id { Some(res) } else { None };
        }
        return None;
    }
    if let Node::Op { op: OpKind::Pow, args } = arena.get(id).clone() {
        let nb = partial_sum_factor_add(arena, args[0], rng)?;
        let res = arena.q_pow(nb, args[1]);
        return if res != id { Some(res) } else { None };
    }
    partial_sum_factor_add(arena, id, rng)
}

fn partial_sum_factor_add(arena: &mut Arena, id: NodeId, rng: &mut Rng) -> Option<NodeId> {
    let Node::Add(terms) = arena.get(id).clone() else {
        return None;
    };
    let n = terms.len();
    if n < 3 {
        return None;
    }

    // Mode 1: Factor-guided stochastic subset (essential for 10..200-term polynomials!)
    if n > 14 || rng.gen_bool(0.65) {
        let buckets = collect_term_base_buckets(arena, &terms);
        let mut cands: Vec<Vec<usize>> = Vec::new();
        let mut weights: Vec<f64> = Vec::new();
        for (_b, (idxs, min_exp)) in buckets {
            if idxs.len() >= 2 && idxs.len() < n {
                let mult = if min_exp >= 2 { 1.6 } else { 1.0 };
                weights.push(((idxs.len() - 1) as f64).powf(1.35) * mult);
                cands.push(idxs);
            }
        }
        if let Some(ci) = rng.choose_weighted(&weights) {
            let full_group = &cands[ci];
            let chosen: Vec<usize> = if full_group.len() >= 3 && rng.gen_bool(0.25) {
                let sub_k = 2 + rng.gen_range(full_group.len() - 2);
                rng.sample_k_indices(full_group.len(), sub_k)
                    .into_iter()
                    .map(|j| full_group[j])
                    .collect()
            } else {
                full_group.clone()
            };
            let sub_terms: Vec<NodeId> = chosen.iter().map(|&i| terms[i]).collect();
            let sub_sum = arena.q_add(sub_terms);
            let factored_sub = if chosen.len() >= 5 && rng.gen_bool(0.5) {
                horner_factor_add(arena, sub_sum, 1).or_else(|| factor_add_node(arena, sub_sum))
            } else {
                factor_add_node(arena, sub_sum)
            };
            if let Some(fs) = factored_sub {
                if fs != sub_sum {
                    let mut new_terms = Vec::with_capacity(n - chosen.len() + 1);
                    new_terms.push(fs);
                    for (i, &t) in terms.iter().enumerate() {
                        if !chosen.contains(&i) {
                            new_terms.push(t);
                        }
                    }
                    let res = arena.q_add(new_terms);
                    if res != id {
                        return Some(res);
                    }
                }
            }
        }
    }

    // Mode 2: Uniform random `k`-subset (discovers 2-term squares, 3-term quadratics, 4-term 2x2 groupings!)
    let max_k = (n - 1).min(6);
    let k = 2 + rng.gen_range(max_k - 1);
    let chosen = rng.sample_k_indices(n, k);

    let sub_terms: Vec<NodeId> = chosen.iter().map(|&i| terms[i]).collect();
    let sub_sum = arena.q_add(sub_terms);
    let factored_sub = factor_add_node(arena, sub_sum)?;
    if factored_sub == sub_sum {
        return None;
    }

    let mut new_terms = Vec::with_capacity(n - k + 1);
    new_terms.push(factored_sub);
    for (i, &t) in terms.iter().enumerate() {
        if !chosen.contains(&i) {
            new_terms.push(t);
        }
    }
    let res = arena.q_add(new_terms);
    if res != id { Some(res) } else { None }
}

/// Reciprocal Tunneling: `N / (D_1 + D_2 + ... + D_m) -> 1 / (D_1/N + D_2/N + ... + D_m/N)`
/// AND additive-subset cancel `N / (N + R) -> 1 / (1 + R/N)` (even when `N` itself is a sum like `alpha - 2`!)
/// Automates `ix8 = Sim(1/x8); xp = 1/x9` from `Sim.pdf` page 4!
fn reciprocal_divide_through(arena: &mut Arena, id: NodeId) -> Option<NodeId> {
    let (num, den) = split_num_den(arena, id)?;
    if num == arena.one || num == arena.neg_one {
        return None;
    }
    let Node::Add(den_terms) = arena.get(den).clone() else {
        return None;
    };
    if den_terms.len() > 10 {
        return None;
    }

    // Check if `den - num` or `den + num` cancels `num` out of `den` (crucial when `num` is an `Add` like `alpha - 2`!)
    if let Node::Add(num_terms) = arena.get(num).clone() {
        for sign in [1i64, -1i64] {
            let signed_num = if sign > 0 { num } else { arena.q_neg(num) };
            let rem = arena.q_sub2(den, signed_num);
            let rem_len = match arena.get(rem) {
                Node::Rat(r) if r.is_zero() => 0,
                Node::Add(ts) => ts.len(),
                _ => 1,
            };
            if rem_len + num_terms.len() <= den_terms.len() {
                let c_node = arena.int(sign);
                let rem_div = if let Node::Add(rts) = arena.get(rem).clone() {
                    let inv_n = arena.q_inv(num);
                    let parts: Vec<NodeId> = rts.iter().map(|&t| arena.q_mul2(t, inv_n)).collect();
                    arena.q_add(parts)
                } else {
                    arena.q_div2(rem, num)
                };
                let new_den = arena.q_add2(c_node, rem_div);
                let res = arena.q_inv(new_den);
                if res != id {
                    return Some(res);
                }
            }
        }
    }

    let inv_num = arena.q_inv(num);
    let mut new_den_terms = Vec::with_capacity(den_terms.len());
    for &dt in den_terms.iter() {
        let q = arena.q_mul2(dt, inv_num);
        new_den_terms.push(q);
    }
    let new_den = arena.q_add(new_den_terms);
    let res = arena.q_inv(new_den);
    if res != id { Some(res) } else { None }
}

/// `(A + B) / D -> A/D + B/D` (`_er` in `sim.sage`).
fn expand_rational_sum(arena: &mut Arena, id: NodeId) -> Option<NodeId> {
    let (num, den) = split_num_den(arena, id)?;
    if den == arena.one {
        return None;
    }
    let Node::Add(num_terms) = arena.get(num).clone() else {
        return None;
    };
    if num_terms.len() > 24 {
        return None;
    }
    let inv_den = arena.q_inv(den);
    let mut out = Vec::with_capacity(num_terms.len());
    for &nt in num_terms.iter() {
        out.push(arena.q_mul2(nt, inv_den));
    }
    let res = arena.q_add(out);
    if res != id { Some(res) } else { None }
}

/// Multiply numerator & denominator of `N / (t0 + t1)` by `(t0 - t1)` when `t0` or `t1` contains a square root!
fn rationalize_two_term_radical_den(arena: &mut Arena, id: NodeId) -> Option<NodeId> {
    let (num, den) = split_num_den(arena, id)?;
    let Node::Add(dts) = arena.get(den).clone() else {
        return None;
    };
    if dts.len() != 2 {
        return None;
    }
    if !contains_sqrt(arena, dts[0]) && !contains_sqrt(arena, dts[1]) {
        return None;
    }
    let conj = arena.q_sub2(dts[0], dts[1]);
    let new_den = distribute_two(arena, den, conj);
    let new_num = arena.q_mul2(num, conj);
    let res = arena.q_div2(new_num, new_den);
    if res != id { Some(res) } else { None }
}

fn contains_sqrt(arena: &Arena, id: NodeId) -> bool {
    match arena.get(id) {
        Node::Rat(_) | Node::Sym(_) => false,
        Node::Op { op: OpKind::Pow, args } => {
            if let Node::Rat(re) = *arena.get(args[1]) {
                if re.den == 2 {
                    return true;
                }
            }
            contains_sqrt(arena, args[0]) || contains_sqrt(arena, args[1])
        }
        Node::Add(xs) | Node::Mul(xs) | Node::Op { args: xs, .. } => {
            xs.iter().any(|&c| contains_sqrt(arena, c))
        }
    }
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    if a == 0 { 1 } else { a }
}

/// Bottom-up recursive common-denominator combination across an entire subtree (`_cb` in `sim.sage`).
fn combine_fractions_recursive(arena: &mut Arena, id: NodeId) -> NodeId {
    let rebuilt = match arena.get(id).clone() {
        Node::Rat(_) | Node::Sym(_) => id,
        Node::Add(ts) => {
            let nts: Vec<NodeId> = ts
                .iter()
                .map(|&t| combine_fractions_recursive(arena, t))
                .collect();
            arena.q_add(nts)
        }
        Node::Mul(fs) => {
            let nfs: Vec<NodeId> = fs
                .iter()
                .map(|&f| combine_fractions_recursive(arena, f))
                .collect();
            arena.q_mul(nfs)
        }
        Node::Op { op, args } => {
            let nargs: Vec<NodeId> = args
                .iter()
                .map(|&a| combine_fractions_recursive(arena, a))
                .collect();
            let raw = arena.raw_op(op, nargs);
            arena.quench(raw)
        }
    };
    combine_common_denom(arena, rebuilt).unwrap_or(rebuilt)
}

/// Bottom-up recursive `(A * B)^E -> A^E * B^E` across an entire subtree (`_sr` in `sim.sage`),
/// enabling simultaneous cancellation of shared denominator bases like `(alpha + beta - 3)` in `xp`!
fn canonicalize_powers_recursive(arena: &mut Arena, id: NodeId) -> NodeId {
    let rebuilt = match arena.get(id).clone() {
        Node::Rat(_) | Node::Sym(_) => id,
        Node::Add(ts) => {
            let nts: Vec<NodeId> = ts
                .iter()
                .map(|&t| canonicalize_powers_recursive(arena, t))
                .collect();
            let sum = arena.q_add(nts);
            factor_add_node(arena, sum).unwrap_or(sum)
        }
        Node::Mul(fs) => {
            let nfs: Vec<NodeId> = fs
                .iter()
                .map(|&f| canonicalize_powers_recursive(arena, f))
                .collect();
            arena.q_mul(nfs)
        }
        Node::Op { op, args } => {
            let nargs: Vec<NodeId> = args
                .iter()
                .map(|&a| canonicalize_powers_recursive(arena, a))
                .collect();
            let raw = arena.raw_op(op, nargs);
            arena.quench(raw)
        }
    };
    distribute_pow_over_mul(arena, rebuilt).unwrap_or(rebuilt)
}

/// Bottom-up merge of positive square roots `sqrt(A) * sqrt(B) -> sqrt(expand(A * B))`
/// (`_mrs` = `rootscontract()` in `sim.sage` line 783, crucial for `my2circs` with `multiplier=10`!).
fn merge_radicals_recursive(arena: &mut Arena, id: NodeId) -> NodeId {
    match arena.get(id).clone() {
        Node::Rat(_) | Node::Sym(_) => id,
        Node::Add(ts) => {
            let nts: Vec<NodeId> = ts
                .iter()
                .map(|&t| merge_radicals_recursive(arena, t))
                .collect();
            arena.q_add(nts)
        }
        Node::Op { op, args } => {
            let nargs: Vec<NodeId> = args
                .iter()
                .map(|&a| merge_radicals_recursive(arena, a))
                .collect();
            let raw = arena.raw_op(op, nargs);
            arena.quench(raw)
        }
        Node::Mul(fs) => {
            let mut sq_pos_bases: Vec<NodeId> = Vec::new();
            let mut sq_neg_bases: Vec<NodeId> = Vec::new();
            let mut others: Vec<NodeId> = Vec::new();

            for &f in fs.iter() {
                let mf = merge_radicals_recursive(arena, f);
                if let Node::Op { op: OpKind::Pow, args } = arena.get(mf).clone() {
                    if let Node::Rat(re) = *arena.get(args[1]) {
                        if re == Rat::HALF && arena.is_provably_positive(args[0]) {
                            sq_pos_bases.push(args[0]);
                            continue;
                        } else if re == Rat::NEG_HALF && arena.is_provably_positive(args[0]) {
                            sq_neg_bases.push(args[0]);
                            continue;
                        }
                    }
                }
                others.push(mf);
            }

            if sq_pos_bases.len() >= 2 {
                let prod = arena.q_mul(sq_pos_bases);
                let exp_prod = expand_full_bounded(arena, prod, 32);
                others.push(arena.q_sqrt(exp_prod));
            } else if sq_pos_bases.len() == 1 {
                others.push(arena.q_sqrt(sq_pos_bases[0]));
            }

            if sq_neg_bases.len() >= 2 {
                let prod = arena.q_mul(sq_neg_bases);
                let exp_prod = expand_full_bounded(arena, prod, 32);
                let sq = arena.q_sqrt(exp_prod);
                others.push(arena.q_inv(sq));
            } else if sq_neg_bases.len() == 1 {
                let sq = arena.q_sqrt(sq_neg_bases[0]);
                others.push(arena.q_inv(sq));
            }

            arena.q_mul(others)
        }
    }
}
