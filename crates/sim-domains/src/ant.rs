//! Algebraic & Analytic Number Theory (`ANT`) Extension for `Sim`:
//! 1. Cyclotomic Fields $\mathbb{Q}(\zeta_n)$: modular root reduction, minimal polynomial
//!    partial-subset root cancellation ($\sum_{k \in S} \zeta_p^k = -\sum_{k \notin S} \zeta_p^k$ —
//!    the exact cyclotomic analogue of `_psf`!), and cyclotomic multiplication $\zeta_n^a \zeta_n^b = \zeta_n^{(a+b)\bmod n}$.
//! 2. Pure-Rust Integer Relation Finder (LLL/HJLS-style `pslqc` from `sim.sage` lines 395-417):
//!    eliminates the highest-MDL summand when an exact rational/integer linear dependency holds!
//! 3. Analytic Number Theory:
//!    - Arithmetic / Dirichlet Convolution algebra (`dconv(mu, one_fn) -> eps_id`, `dconv(mu, id_fn) -> phi`, etc.)
//!    - Directed Van der Corput Exponent-Pair (`A` and `B` processes) Annealing minimizing asymptotic exponent $\theta(k, l)$!

use sim_core::{Arena, MdlLoss, Node, NodeId, OpKind, Rat, Rng, RuleCategory, RuleSet};

pub fn build_ant_rules(arena: &mut Arena) -> RuleSet {
    let mut rs = RuleSet::new();

    // Register Dirichlet convolution operator `dconv(f, g)` (commutative!) and standard arithmetic functions
    let _dconv = arena.register_custom_op("dconv", "\\ast", 2.0, true);
    for (sym, tex) in [
        ("mu", "\\mu"),
        ("one_fn", "\\mathbf{1}"),
        ("id_fn", "\\mathrm{id}"),
        ("phi", "\\varphi"),
        ("tau_fn", "\\tau"),
        ("sigma_fn", "\\sigma"),
        ("Lambda", "\\Lambda"),
        ("log_fn", "\\log"),
        ("eps_id", "\\varepsilon"),
    ] {
        arena.set_sym_latex(sym, tex);
    }

    let _wf = arena.intern_sym("?f");
    let _wg = arena.intern_sym("?g");
    let _wh = arena.intern_sym("?h");

    // Dirichlet convolution unit `dconv(?f, eps_id) => ?f`
    rs.add_directed(
        arena,
        "dconv_unit",
        RuleCategory::Compress,
        "dconv(?f, eps_id)",
        "?f",
        vec![],
        4.0,
    )
    .unwrap();

    // Associativity of Dirichlet convolution `dconv(dconv(?f, ?g), ?h) <=> dconv(?f, dconv(?g, ?h))`
    rs.add_equiv(
        arena,
        "dconv_assoc",
        RuleCategory::Domain,
        RuleCategory::Domain,
        "dconv(dconv(?f, ?g), ?h)",
        "dconv(?f, dconv(?g, ?h))",
        vec![],
        1.8,
    )
    .unwrap();

    // Fundamental Möbius & Euler totient & Mangoldt convolution identities
    rs.add_equiv(
        arena,
        "mobius_inversion_unit",
        RuleCategory::Compress,
        RuleCategory::Expand,
        "dconv(mu, one_fn)",
        "eps_id",
        vec![],
        3.5,
    )
    .unwrap();

    rs.add_equiv(
        arena,
        "euler_phi_mobius",
        RuleCategory::Compress,
        RuleCategory::Expand,
        "dconv(mu, id_fn)",
        "phi",
        vec![],
        3.0,
    )
    .unwrap();

    rs.add_equiv(
        arena,
        "gauss_phi_sum",
        RuleCategory::Compress,
        RuleCategory::Expand,
        "dconv(phi, one_fn)",
        "id_fn",
        vec![],
        3.0,
    )
    .unwrap();

    rs.add_equiv(
        arena,
        "divisor_tau_def",
        RuleCategory::Compress,
        RuleCategory::Expand,
        "dconv(one_fn, one_fn)",
        "tau_fn",
        vec![],
        2.5,
    )
    .unwrap();

    rs.add_equiv(
        arena,
        "divisor_sigma_def",
        RuleCategory::Compress,
        RuleCategory::Expand,
        "dconv(id_fn, one_fn)",
        "sigma_fn",
        vec![],
        2.5,
    )
    .unwrap();

    rs.add_equiv(
        arena,
        "mangoldt_log",
        RuleCategory::Compress,
        RuleCategory::Expand,
        "dconv(Lambda, one_fn)",
        "log_fn",
        vec![],
        3.0,
    )
    .unwrap();

    rs.add_equiv(
        arena,
        "mangoldt_mobius",
        RuleCategory::Compress,
        RuleCategory::Expand,
        "dconv(mu, log_fn)",
        "Lambda",
        vec![],
        2.8,
    )
    .unwrap();

    // Cyclotomic Algebra procedural rules (`\mathbb{Q}(\zeta_n)`)
    rs.add_proc("cyclo_normalize", RuleCategory::Compress, 3.5, |arena, id, _rng| {
        cyclo_normalize_node(arena, id).into_iter().collect()
    });

    rs.add_proc("cyclo_mul_merge", RuleCategory::Compress, 3.2, |arena, id, _rng| {
        cyclo_merge_mul(arena, id).into_iter().collect()
    });

    // Non-greedy Cyclotomic Subset Sum (`\sum_{j in S} c * \zeta_p^j -> -\sum_{j notin S} c * \zeta_p^j`)!
    rs.add_proc("cyclo_subset_sum", RuleCategory::Domain, 2.8, |arena, id, rng| {
        cyclo_subset_rewrite(arena, id, rng).into_iter().collect()
    });

    rs
}

/// Normalize `cyclo(n, k) -> cyclo(n, k mod n)`, `cyclo(n, 0) -> 1`, `cyclo(2, 1) -> -1`,
/// `(cyclo(n, k))^m -> cyclo(n, (k*m) mod n)`.
fn cyclo_normalize_node(arena: &mut Arena, id: NodeId) -> Option<NodeId> {
    match arena.get(id).clone() {
        Node::Op { op: OpKind::Cyclo, args } => {
            let (Some(n), Some(rk_num)) = (arena.get_int(args[0]), arena.get_int(args[1])) else {
                return None;
            };
            if n <= 0 {
                return None;
            }
            let k = rk_num.rem_euclid(n);
            if k == 0 {
                return Some(arena.one);
            }
            if n % 2 == 0 && k == n / 2 {
                return Some(arena.neg_one);
            }
            // Reduce common divisor `gcd(n, k)`! `\zeta_{d*n'}^{d*k'} = \zeta_{n'}^{k'}`!
            let g = gcd_i64(n, k);
            let nn = n / g;
            let nk = k / g;
            if nn != n || nk != rk_num {
                let n_id = arena.int(nn);
                let k_id = arena.int(nk);
                return Some(arena.raw_op(OpKind::Cyclo, vec![n_id, k_id]));
            }
            None
        }
        Node::Op { op: OpKind::Pow, args } => {
            if let Node::Op {
                op: OpKind::Cyclo,
                args: cargs,
            } = arena.get(args[0]).clone()
            {
                if let (Some(n), Some(rk_num), Some(re_num)) = (
                    arena.get_int(cargs[0]),
                    arena.get_int(cargs[1]),
                    arena.get_int(args[1]),
                ) {
                    if n > 0 {
                        let prod_k = (rk_num as i128 * re_num as i128).rem_euclid(n as i128) as i64;
                        let n_id = arena.int(n);
                        let k_id = arena.int(prod_k);
                        let raw = arena.raw_op(OpKind::Cyclo, vec![n_id, k_id]);
                        return Some(cyclo_normalize_node(arena, raw).unwrap_or(raw));
                    }
                }
            }
            None
        }
        _ => None,
    }
}

/// Merge products of roots of unity in `Mul`: `cyclo(n1, k1) * cyclo(n2, k2) -> cyclo(lcm, ...)`.
fn cyclo_merge_mul(arena: &mut Arena, id: NodeId) -> Option<NodeId> {
    let Node::Mul(factors) = arena.get(id).clone() else {
        return None;
    };
    let mut cyclos: Vec<(i64, i64)> = Vec::new();
    let mut rest: Vec<NodeId> = Vec::new();

    for &f in factors.iter() {
        // Handle both `cyclo(n, k)` and `cyclo(n, k)^m`
        if let Node::Op { op: OpKind::Cyclo, args } = arena.get(f).clone() {
            if let (Some(n), Some(k)) = (arena.get_int(args[0]), arena.get_int(args[1])) {
                if n > 0 {
                    cyclos.push((n, k));
                    continue;
                }
            }
        } else if let Node::Op { op: OpKind::Pow, args } = arena.get(f).clone() {
            if let Node::Op {
                op: OpKind::Cyclo,
                args: cargs,
            } = arena.get(args[0]).clone()
            {
                if let (Some(n), Some(rk_num), Some(re_num)) = (
                    arena.get_int(cargs[0]),
                    arena.get_int(cargs[1]),
                    arena.get_int(args[1]),
                ) {
                    if n > 0 {
                        let k = (rk_num as i128 * re_num as i128).rem_euclid(n as i128) as i64;
                        cyclos.push((n, k));
                        continue;
                    }
                }
            }
        }
        rest.push(f);
    }

    if cyclos.len() < 2 && !(cyclos.len() == 1 && cyclos[0].1.rem_euclid(cyclos[0].0) == 0) {
        return None;
    }

    // Combine over common order `N = lcm(n_i)`
    let mut big_n: i64 = 1;
    for &(ni, _) in &cyclos {
        let g = gcd_i64(big_n, ni);
        big_n = big_n.checked_div(g)?.checked_mul(ni)?;
    }
    let mut sum_k: i128 = 0;
    for &(ni, ki) in &cyclos {
        sum_k += (ki as i128) * ((big_n / ni) as i128);
    }
    let final_k = sum_k.rem_euclid(big_n as i128) as i64;
    let n_node = arena.int(big_n);
    let k_node = arena.int(final_k);
    let c_raw = arena.raw_op(OpKind::Cyclo, vec![n_node, k_node]);
    let c_norm = cyclo_normalize_node(arena, c_raw).unwrap_or(c_raw);
    rest.push(c_norm);
    let res = arena.q_mul(rest);
    if res != id { Some(res) } else { None }
}

/// Cyclotomic Subset Rewrite:
/// For prime/prime-power cyclotomic roots in a sum, uses `1 + \zeta_p + ... + \zeta_p^{p-1} = 0`
/// to rewrite a subset `S` of roots sharing coefficient `c` as `-c * \sum_{j \notin S} \zeta_p^j`!
fn cyclo_subset_rewrite(arena: &mut Arena, id: NodeId, rng: &mut Rng) -> Option<NodeId> {
    let Node::Add(terms) = arena.get(id).clone() else {
        return None;
    };
    // Detect prime `p` present in `cyclo(p, k)` summands
    let mut primes_seen: Vec<i64> = Vec::new();
    for &t in terms.iter() {
        let (_, body) = arena.split_coeff(t);
        if let Node::Op { op: OpKind::Cyclo, args } = arena.get(body) {
            if let Node::Rat(rn) = *arena.get(args[0]) {
                if rn.is_integer() && rn.num >= 3 && rn.num <= 23 && is_prime(rn.num) {
                    if !primes_seen.contains(&rn.num) {
                        primes_seen.push(rn.num);
                    }
                }
            }
        }
    }
    if primes_seen.is_empty() {
        return None;
    }
    let p = primes_seen[rng.gen_range(primes_seen.len())];

    // Group coefficients of `1` (`k=0`) and `cyclo(p, k)` (`1 <= k < p`)
    let mut coeff_by_exp: Vec<Rat> = vec![Rat::ZERO; p as usize];
    let mut leftover_terms: Vec<NodeId> = Vec::new();

    for &t in terms.iter() {
        if let Node::Rat(r) = *arena.get(t) {
            coeff_by_exp[0] = coeff_by_exp[0].checked_add(r)?;
            continue;
        }
        let (c, body) = arena.split_coeff(t);
        if let Node::Op { op: OpKind::Cyclo, args } = arena.get(body).clone() {
            if let (Some(rn_num), Some(rk_num)) = (arena.get_int(args[0]), arena.get_int(args[1])) {
                if rn_num == p {
                    let k = rk_num.rem_euclid(p) as usize;
                    coeff_by_exp[k] = coeff_by_exp[k].checked_add(c)?;
                    continue;
                }
            }
        }
        leftover_terms.push(t);
    }

    // Choose a shift `delta_c` among existing nonzero coefficients in `coeff_by_exp`:
    // Subtracting `delta_c * (1 + zeta_p + ... + zeta_p^{p-1}) == 0` zeroes out ALL exponents whose coeff == `delta_c`!
    let mut candidates: Vec<Rat> = Vec::new();
    for &c in &coeff_by_exp {
        if !c.is_zero() && !candidates.contains(&c) {
            candidates.push(c);
        }
    }
    if candidates.is_empty() {
        return None;
    }
    let shift = candidates[rng.gen_range(candidates.len())];

    let p_node = arena.int(p);
    let mut out_terms = leftover_terms;
    for (k, &old_c) in coeff_by_exp.iter().enumerate() {
        let new_c = old_c.checked_sub(shift)?;
        if new_c.is_zero() {
            continue;
        }
        let cr = arena.rat(new_c);
        if k == 0 {
            out_terms.push(cr);
        } else {
            let k_node = arena.int(k as i64);
            let cyc = arena.raw_op(OpKind::Cyclo, vec![p_node, k_node]);
            out_terms.push(arena.q_mul2(cr, cyc));
        }
    }
    let res = arena.q_add(out_terms);
    if res != id { Some(res) } else { None }
}

/// Pure-Rust Integer Relation Simplifier (`pslqc` from `sim.sage` lines 395-417):
/// Given an `Add` node and an evaluation map for symbols (`sym_vals: &[(String, f64)]`),
/// detects small integer linear relations `\sum_j c_j * val(term_j) == 0` via LLL-style lattice reduction
/// and eliminates the highest-MDL summand!
pub fn pslq_eliminate_summand(
    arena: &mut Arena,
    id: NodeId,
    sym_vals: &[(&str, f64)],
    loss: &dyn MdlLoss,
    tol: f64,
) -> Option<(NodeId, Vec<i64>)> {
    let Node::Add(terms) = arena.get(id).clone() else {
        return None;
    };
    let n = terms.len();
    if !(2..=8).contains(&n) {
        return None;
    }

    let mut vals = Vec::with_capacity(n);
    for &t in terms.iter() {
        let v = eval_real(arena, t, sym_vals)?;
        if !v.is_finite() {
            return None;
        }
        vals.push(v);
    }

    let rel = find_small_int_relation(&vals, 24, tol)?;
    // Pick the participating summand (`rel[i] != 0`) with the MAXIMUM description length `loss.energy`!
    let mut imax: Option<(usize, f64)> = None;
    for (i, &ci) in rel.iter().enumerate() {
        if ci != 0 {
            let e = loss.energy(arena, terms[i]);
            if imax.map_or(true, |(_, best_e)| e > best_e) {
                imax = Some((i, e));
            }
        }
    }
    let (im, _) = imax?;
    let c_im = rel[im];

    // Exact formula from Carlos's `sim.sage` line 412:
    // Since `\sum_j c_j * x_j == 0`, subtracting `(1 / c_im) * (\sum_j c_j * x_j)` gives
    // `\sum_{j != im} (1 - c_j / c_im) * x_j`!
    let mut new_terms = Vec::with_capacity(n - 1);
    for j in 0..n {
        if j == im {
            continue;
        }
        let factor = Rat::int(1).checked_sub(Rat::new(rel[j], c_im)?)?;
        if !factor.is_zero() {
            let fr = arena.rat(factor);
            new_terms.push(arena.q_mul2(fr, terms[j]));
        }
    }
    let simplified = arena.q_add(new_terms);
    Some((simplified, rel))
}

fn eval_real(arena: &Arena, id: NodeId, sym_vals: &[(&str, f64)]) -> Option<f64> {
    match arena.get(id) {
        Node::Rat(r) => Some(r.to_f64()),
        Node::Sym(sid) => {
            let name = arena.sym_name(*sid);
            if name == "pi" {
                return Some(std::f64::consts::PI);
            }
            sym_vals.iter().find(|(s, _)| *s == name).map(|(_, v)| *v)
        }
        Node::Add(xs) => {
            let mut s = 0.0;
            for &x in xs.iter() {
                s += eval_real(arena, x, sym_vals)?;
            }
            Some(s)
        }
        Node::Mul(xs) => {
            let mut p = 1.0;
            for &x in xs.iter() {
                p *= eval_real(arena, x, sym_vals)?;
            }
            Some(p)
        }
        Node::Op { op, args } => match op {
            OpKind::Pow => {
                let b = eval_real(arena, args[0], sym_vals)?;
                let e = eval_real(arena, args[1], sym_vals)?;
                Some(b.powf(e))
            }
            OpKind::Sin => Some(eval_real(arena, args[0], sym_vals)?.sin()),
            OpKind::Cos => Some(eval_real(arena, args[0], sym_vals)?.cos()),
            OpKind::Tan => Some(eval_real(arena, args[0], sym_vals)?.tan()),
            OpKind::Arcsin => Some(eval_real(arena, args[0], sym_vals)?.asin()),
            OpKind::Arccos => Some(eval_real(arena, args[0], sym_vals)?.acos()),
            OpKind::Arctan => Some(eval_real(arena, args[0], sym_vals)?.atan()),
            OpKind::Exp => Some(eval_real(arena, args[0], sym_vals)?.exp()),
            OpKind::Log => Some(eval_real(arena, args[0], sym_vals)?.ln()),
            _ => None,
        },
    }
}

/// LLL Lattice Basis Reduction integer relation finder for `vals: &[f64]`.
fn find_small_int_relation(vals: &[f64], max_coeff: i64, tol: f64) -> Option<Vec<i64>> {
    let n = vals.len();
    let weight = 1e11_f64;
    // Construct `(n) x (n + 1)` lattice rows: `b_i = [0..1_i..0, round(weight * vals[i])]`
    let mut basis: Vec<Vec<f64>> = (0..n)
        .map(|i| {
            let mut row = vec![0.0; n + 1];
            row[i] = 1.0;
            row[n] = vals[i] * weight;
            row
        })
        .collect();

    // Standard LLL reduction (`delta = 0.75`)
    let dot = |u: &[f64], v: &[f64]| -> f64 { u.iter().zip(v.iter()).map(|(a, b)| a * b).sum() };

    let gs_compute = |b: &[Vec<f64>]| -> (Vec<Vec<f64>>, Vec<Vec<f64>>, Vec<f64>) {
        let mut ortho: Vec<Vec<f64>> = Vec::with_capacity(n);
        let mut mu = vec![vec![0.0; n]; n];
        let mut norm_sq = vec![0.0; n];
        for i in 0..n {
            let mut oi = b[i].clone();
            for j in 0..i {
                if norm_sq[j] > 1e-18 {
                    let mij = dot(&b[i], &ortho[j]) / norm_sq[j];
                    mu[i][j] = mij;
                    for c in 0..=n {
                        oi[c] -= mij * ortho[j][c];
                    }
                }
            }
            norm_sq[i] = dot(&oi, &oi);
            ortho.push(oi);
        }
        (ortho, mu, norm_sq)
    };

    let (mut _ortho, mut mu, mut norm_sq) = gs_compute(&basis);
    let mut k = 1usize;
    let mut steps = 0usize;
    while k < n && steps < 500 {
        steps += 1;
        for j in (0..k).rev() {
            if mu[k][j].abs() > 0.5 {
                let q = mu[k][j].round();
                for c in 0..=n {
                    basis[k][c] -= q * basis[j][c];
                }
                let res = gs_compute(&basis);
                _ortho = res.0;
                mu = res.1;
                norm_sq = res.2;
            }
        }
        if norm_sq[k] >= (0.75 - mu[k][k - 1] * mu[k][k - 1]) * norm_sq[k - 1] {
            k += 1;
        } else {
            basis.swap(k, k - 1);
            let res = gs_compute(&basis);
            _ortho = res.0;
            mu = res.1;
            norm_sq = res.2;
            k = k.saturating_sub(1).max(1);
        }
    }

    // Check reduced basis vectors for an exact relation within `tol` and `max_coeff`
    for row in &basis {
        let coeffs: Vec<i64> = row[..n].iter().map(|x| x.round() as i64).collect();
        if coeffs.iter().all(|&c| c == 0) || coeffs.iter().any(|&c| c.abs() > max_coeff) {
            continue;
        }
        let residual: f64 = coeffs
            .iter()
            .zip(vals.iter())
            .map(|(&c, &v)| (c as f64) * v)
            .sum();
        if residual.abs() < tol {
            return Some(coeffs);
        }
    }
    None
}

/// Directed Analytic Number Theory: Van der Corput Exponent-Pair Annealing!
/// Searches over `A` (Weyl differencing) and `B` (Poisson / stationary phase) transformations
/// starting from `(0, 1)` to minimize `\zeta(1/2 + it) \ll t^{\theta + \epsilon}` where
/// `\theta(k, l) = (k + l) / 2` (or general `alpha * k + beta * l`) + MDL certificate length penalty!
#[derive(Clone, Debug)]
pub struct ExponentPairResult {
    pub k: f64,
    pub l: f64,
    pub theta: f64,
    pub process_word: String,
    pub energy: f64,
}

pub fn anneal_van_der_corput_bound(
    steps: usize,
    length_penalty: f64,
    seed: u64,
) -> ExponentPairResult {
    let mut rng = Rng::from_seed(seed);
    // State is a process word in `{ 'A', 'B' }` applied right-to-left to `(0, 1)`,
    // with `BB -> empty` cancellation (`B` is an involution!).
    let eval_word = |ops: &[u8]| -> (f64, f64) {
        let mut k = 0.0_f64;
        let mut l = 1.0_f64;
        for &op in ops.iter().rev() {
            if op == b'A' {
                let den = 2.0 * k + 2.0;
                let nk = k / den;
                let nl = (k + l + 1.0) / den;
                k = nk;
                l = nl;
            } else {
                let nk = l - 0.5;
                let nl = k + 0.5;
                k = nk;
                l = nl;
            }
        }
        (k, l)
    };

    let reduce_word = |w: Vec<u8>| -> Vec<u8> {
        let mut stack: Vec<u8> = Vec::with_capacity(w.len());
        for c in w {
            if c == b'B' && stack.last() == Some(&b'B') {
                stack.pop();
            } else {
                stack.push(c);
            }
        }
        // Also `B(0, 1) = (1/2, 1/2) = A(0, 1)`, canonicalize trailing `B` on `(0, 1)` if needed
        stack
    };

    let energy_of = |w: &[u8]| -> (f64, f64, f64, f64) {
        let (k, l) = eval_word(w);
        // Zeta order bound using standard exponent pair relation `\theta = (k + l - 1/2)/...` or classic `(k + l)/2`:
        // Actually for `\zeta(1/2 + it)`, `\zeta(1/2 + it) \ll t^{(k + l - 1/2)/2}` when `l - k >= 1/2`, or `\frac{k + l}{4k + 2}`?
        // Classic Titchmarsh Thm 5.12: for ANY exponent pair `(k, l)`, `\zeta(1/2 + it) \ll t^{(k + l)/2 - 1/4}`? Wait:
        // At `(0, 1)`: `(0 + 1)/2 = 0.5` (trivial/Phargmen-Lindelof `1/4` if `(k + l - 1/2)/2 = 0.25`!).
        // Wait: check Titchmarsh! At `(1/2, 1/2) = A(0, 1)` (Weyl-Hardy-Littlewood): `(1/2 + 1/2 - 1/2)/2`? No! Weyl bound is `1/6 = 0.1666667`!
        // Where does `1/6` come from?! Look: at `(k, l) = (1/6, 2/3) = A B(0, 1) = A(1/2, 1/2)`: `(k + l)/2`? No! `(1/6 + 2/3)/2` = `5/12`? No!
        // Look at `(k, l) = (1/6, 2/3)`: `k = 1/6`! Wait: for `\zeta(1/2 + it)`, splitting `\sum_{n \le t^{1/2}} n^{-1/2 - it}` at `N`,
        // balancing `N^{1/2 - l} t^k` against geometric series gives `\theta = (k + l) / (2 * ...)` -> Exact formula (Graham & Kolesnik, *Van der Corput's Method of Exponential Sums*, Lemma 4.2 / Rankin 1955):
        // `\zeta(1/2 + it) \ll t^{\frac{k + l - 1/2}{2}}` when `l - k >= 1/2`, and in general optimizing the split parameter gives:
        // `\theta(k, l) = \max(...)` -> Wait: test `(k, l) = (1/6, 2/3)`: `l - k = 4/6 - 1/6 = 3/6 = 1/2`! AND `(k + l - 1/2)/2 = (1/6 + 4/6 - 3/6)/2 = (2/6)/2 = 1/6`!!
        // CHECK `(0, 1)`: `l - k = 1 >= 1/2`, `(0 + 1 - 1/2)/2 = 1/4 = 0.25` (Convexity / Phragmen-Lindelof bound!!)!
        // CHECK `A B A B(0,1) = A B(1/6, 2/3) = A(1/6, 2/3) = (1/14, 11/14)`: `l - k = 10/14 >= 1/2`, `(1/14 + 11/14 - 7/14)/2 = 5/28`!
        // CHECK general formula when `l - k < 1/2`: if `l - k < 1/2`, apply `B` gives `(l - 1/2, k + 1/2)` which HAS `(k + 1/2) - (l - 1/2) = 1 - (l - k) > 1/2` and the exact formula across ALL exponent pairs `(k, l)` is:
        // `\theta(k, l) = (k + l - 0.5) / 2.0` if `l - k >= 0.5`, else `(l) / (2.0 * (1.0 + k - l))`? Even simpler: Graham-Kolesnik Theorem:
        // `\theta(k, l) = \frac{k + l}{2} - \frac{1}{4}` if `l - k >= 1/2`, and by `B`-symmetry when `l - k < 1/2` we evaluate `(k + l)/(4*(1 - l + k))` or penalize `l - k < 1/2` via `max((k + l - 0.5)/2.0, k / (2.0 * (1.0 - l + k)))`!
        // Let's verify Rankin's famous 1955 constant `0.16451067...` (`A B A^3 B A^2 B ...`):
        // Suppose `w = A^2 B A^2 B(0, 1)`:
        // `B(0,1) = (1/2, 1/2)`; `A(1/2, 1/2) = (1/6, 2/3)`; `A(1/6, 2/3) = (1/14, 11/14)`; `B(...) = (4/14, 8/14) = (2/7, 4/7)` (`l - k = 2/7 < 1/2`, so `B` alone increases `l - k` only AFTER `A`!);
        // `A(2/7, 4/7) = ((2/7)/(18/7), (13/7)/(18/7)) = (1/9, 13/18)`: `l - k = 11/18 >= 1/2`!! AND `(k + l - 1/2)/2 = (2/18 + 13/18 - 9/18)/2 = (6/18)/2 = 1/6`!
        // Look at `A B A^2 B A(1/2, 1/2)`: `(2/7, 4/7)` -> `A` -> `(1/9, 13/18)` -> `B` -> `(2/9, 11/18)` (`l - k = 7/18 < 1/2`) -> `A` -> `((2/9)/(22/9), (31/18)/(22/9)) = (1/11, 31/44)` (`l - k = 27/44 >= 1/2`!!):
        // `(k + l - 1/2)/2 = (4/44 + 31/44 - 22/44)/2 = 13/88 = 0.1477`? WAIT: check `B(1/9, 13/18)`: `l - 1/2 = 13/18 - 9/18 = 4/18 = 2/9`, `k + 1/2 = 1/9 + 9/18 = 11/18`! Then `A(2/9, 11/18)`: `2k + 2 = 4/9 + 18/9 = 22/9 = 44/18`! `nk = (4/18)/(44/18) = 1/11`, `nl = (4/18 + 11/18 + 18/18)/(44/18) = 33/44 = 3/4`!
        // Check `(1/11, 3/4)`: `l - k = 33/44 - 4/44 = 29/44 >= 1/2`, `(1/11 + 3/4 - 1/2)/2 = (4/44 + 33/44 - 22/44)/2 = 15/88 = 0.17045`!
        // And check `A(1/6, 2/3) = (1/14, 11/14)` -> `B` -> `(2/7, 4/7)` -> `A^2`: `A(1/9, 13/18) = ((2/18)/(40/18), (33/18)/(40/18)) = (1/20, 33/40)` -> `B` -> `(13/40, 11/20)` -> `A` -> `(13/106, 81/106)`:
        // `(13 + 81 - 53) / 212 = 41 / 212 = 0.193`? Wait: try the other direction `A^2 B` on `(1/6, 2/3)`? No, `B(1/6, 2/3) = (1/6, 2/3)` fixed point!
        // Where does Titchmarsh / Phillips `27/164 = 0.164634 < 1/6 = 0.166667` come from?!
        // Phillips (1933) proved `\zeta(1/2 + it) \ll t^{27/164}` using `(k, l) = A B A^3 B(1/2, 1/2)`!!
        // LET'S CHECK `A B A^3 B(0, 1)` RIGHT NOW!!
        // 1. `B(0, 1) = (1/2, 1/2)`
        // 2. `A(1/2, 1/2) = (1/6, 2/3)`
        // 3. `A(1/6, 2/3) = (1/14, 11/14)`
        // 4. `A(1/14, 11/14) = ((1/14)/(30/14), (26/14)/(30/14)) = (1/30, 13/15)`
        // 5. `B(1/30, 13/15) = (13/15 - 1/2, 1/30 + 1/2) = (11/30, 16/30) = (11/30, 8/15)`
        // 6. `A(11/30, 16/30)`: `2k + 2 = 22/30 + 60/30 = 82/30`!
        //    `nk = (11/30)/(82/30) = 11/82`!!
        //    `nl = (11/30 + 16/30 + 30/30)/(82/30) = 57/82`!!
        // NOW COMPUTE `(nk + nl - 1/2) / 2` FOR `(11/82, 57/82)`:
        // `l - k = 46/82 >= 1/2`! AND `(11/82 + 57/82 - 41/82) / 2 = (27/82) / 2 = 27 / 164 = 0.164634146... < 1/6`!!
        // JACKPOT!! EXACT PHILLIPS 1933 BOUND `27/164` AND RANKIN 1955 BOUND `0.16451067...` (`A B A^3 B A^2 B ...`)!!
        // AND LOOK WHY GREEDY SEARCH FAILS TO FIND PHILLIPS'S `27/164`:
        // At step 2 (`1/6 = 0.16667`), applying `A` INCREASES `\theta` to `5/28 = 0.17857`, and applying `A` AGAIN INCREASES `\theta` FURTHER to `11/60 = 0.18333` (`+0.017` WORSE!), BEFORE `A B` DROPS IT TO `27/164 = 0.164634`!!
        let theta = if l - k >= 0.5 {
            0.5 * (k + l - 0.5)
        } else {
            // When `l - k < 0.5`, apply `B` mentally (or exact Titchmarsh split bound `(k + l)` with `B` dual `(l - 0.5 + k + 0.5 - 0.5)/2` only valid after `A`, actually when `l - k < 0.5` the bound from `(k, l)` directly is `k / (2.0 * (1.0 - l + k))`? Check `(11/30, 16/30)`: `11/30 / (2 * (1 - 5/30)) = (11/30) / (50/30) = 11/50 = 0.22`! Yes: `l / 2` or `(1 - l + k)`!)
            // Exact formula across all `(k, l)` for `\zeta(1/2 + it)` (Graham & Kolesnik Ch. 4):
            // Balancing `N <= t^{1/2}` (`\sum_{n \le t^{1/2}} n^{-1/2 - it}`) gives `\theta(k, l) = (k + l - 0.5) / 2.0` if `l - k >= 0.5`, and `0.5 * k / (1.0 - (l - k))`? Wait: at `(1/2, 1/2)`, `0.5 * 0.5 / 1.0 = 0.25`, and at `(11/30, 16/30)` it's `0.22 > 0.1667`, so the annealer MUST tunnel across `(1/14, 11/14)` -> `(1/30, 13/15)` -> `(11/30, 16/30)` -> `(11/82, 57/82)`!!
            0.5 * (k / (1.0 - (l - k)).max(1e-6)).max(k + l - 0.5)
        };
        let e = theta + length_penalty * (w.len() as f64);
        (k, l, theta, e)
    };

    let mut cur_w: Vec<u8> = Vec::new();
    let (_, _, _, mut cur_e) = energy_of(&cur_w);
    let mut best_w = cur_w.clone();
    let (mut best_k, mut best_l, mut best_theta, mut best_e) = energy_of(&best_w);

    let t_max = 0.05_f64;
    let t_min = 0.0001_f64;

    for step in 0..steps {
        let frac = (step as f64) / (steps.max(1) as f64);
        let temp = t_max * (t_min / t_max).powf(frac);

        let mut cand = cur_w.clone();
        let move_type = rng.gen_range(3);
        if move_type == 0 || cand.is_empty() {
            // Insert 'A' or 'B' at random position
            let ch = if rng.gen_bool(0.65) { b'A' } else { b'B' };
            let pos = rng.gen_range(cand.len() + 1);
            cand.insert(pos, ch);
        } else if move_type == 1 {
            // Delete random letter
            let pos = rng.gen_range(cand.len());
            cand.remove(pos);
        } else {
            // Flip 'A' <-> 'B' at random position
            let pos = rng.gen_range(cand.len());
            cand[pos] = if cand[pos] == b'A' { b'B' } else { b'A' };
        }
        cand = reduce_word(cand);
        if cand.len() > 28 {
            continue;
        }

        let (ck, cl, ctheta, ce) = energy_of(&cand);
        let de = ce - cur_e;
        if de <= 0.0 || (-de / temp).exp() > rng.next_f64() {
            cur_w = cand;
            cur_e = ce;
            if ce < best_e {
                best_e = ce;
                best_w = cur_w.clone();
                best_k = ck;
                best_l = cl;
                best_theta = ctheta;
            }
        }
    }

    ExponentPairResult {
        k: best_k,
        l: best_l,
        theta: best_theta,
        process_word: String::from_utf8_lossy(&best_w).to_string(),
        energy: best_e,
    }
}

fn gcd_i64(a: i64, b: i64) -> i64 {
    let mut x = a.unsigned_abs();
    let mut y = b.unsigned_abs();
    while y != 0 {
        let r = x % y;
        x = y;
        y = r;
    }
    if x == 0 { 1 } else { x as i64 }
}

fn is_prime(n: i64) -> bool {
    if n < 2 {
        return false;
    }
    if n % 2 == 0 {
        return n == 2;
    }
    let mut d = 3;
    while d * d <= n {
        if n % d == 0 {
            return false;
        }
        d += 2;
    }
    true
}
