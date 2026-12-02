use sim_core::{
    Arena, CategoryGuide, LatexSimLoss, NodeId, RissanenUniversalLoss, SimConfig, SimEngine,
    SymAssumptions,
};
use sim_domains::{
    anneal_van_der_corput_bound, build_algebra_rules, build_ant_rules, pslq_eliminate_summand,
    Multivector,
};

fn eval_check(arena: &Arena, id: NodeId, vals: &[(&str, f64)]) -> f64 {
    use sim_core::{Node, OpKind};
    match arena.get(id) {
        Node::Rat(r) => r.to_f64(),
        Node::Sym(sid) => {
            let name = arena.sym_name(*sid);
            if name == "pi" {
                return std::f64::consts::PI;
            }
            vals.iter()
                .find(|(k, _)| *k == name)
                .map(|(_, v)| *v)
                .unwrap_or_else(|| panic!("Missing value for symbol '{}'", name))
        }
        Node::Add(xs) => xs.iter().map(|&x| eval_check(arena, x, vals)).sum(),
        Node::Mul(xs) => xs.iter().map(|&x| eval_check(arena, x, vals)).product(),
        Node::Op { op, args } => match op {
            OpKind::Pow => eval_check(arena, args[0], vals).powf(eval_check(arena, args[1], vals)),
            OpKind::Sin => eval_check(arena, args[0], vals).sin(),
            OpKind::Cos => eval_check(arena, args[0], vals).cos(),
            OpKind::Tan => eval_check(arena, args[0], vals).tan(),
            OpKind::Arcsin => eval_check(arena, args[0], vals).asin(),
            OpKind::Arccos => eval_check(arena, args[0], vals).acos(),
            OpKind::Arctan => eval_check(arena, args[0], vals).atan(),
            OpKind::Exp => eval_check(arena, args[0], vals).exp(),
            OpKind::Log => eval_check(arena, args[0], vals).ln(),
            other => panic!("Unsupported op in numerical check: {:?}", other),
        },
    }
}

#[test]
fn test_sim_docstring_cubic_radical() {
    let mut arena = Arena::new();
    let pos = SymAssumptions {
        positive: true,
        real: true,
        nonzero: true,
        ..Default::default()
    };
    arena.set_sym_assumptions("a", pos);
    arena.set_sym_assumptions("b", pos);

    let rules = build_algebra_rules(&mut arena);
    let e0 = arena.parse("sqrt((a^3 - b^3)/(a - b) + a*b)").unwrap();

    let loss = LatexSimLoss::default();
    let guide = CategoryGuide;
    let cfg = SimConfig {
        steps: 600,
        replicas: 5,
        ..Default::default()
    };
    let res = SimEngine::new(cfg, &rules, &loss, &guide).simplify(&mut arena, e0);

    let plain = arena.to_plain(res.best_node);
    println!(
        "[cubic_radical] {} (E={}) -> {} (E={})",
        arena.to_plain(e0),
        res.initial_energy,
        plain,
        res.best_single_energy
    );

    let vals = [("a", 3.7), ("b", 1.9)];
    assert!((eval_check(&arena, res.best_node, &vals) - 5.6).abs() < 1e-10);
    assert!(res.best_single_energy <= 4.0, "Expected `a + b`, got {}", plain);
}

#[test]
fn test_sim_pdf_beta_envelope_xp_autonomous_two_part_mdl() {
    let mut arena = Arena::new();
    // Exact domain condition from page 1 of `Sim.pdf`: `alpha > 2` and `beta > 2`!
    let gt2 = SymAssumptions {
        positive: true,
        real: true,
        nonzero: true,
        lower_bound: Some(2.05),
        upper_bound: None,
        ..Default::default()
    };
    arena.set_sym_assumptions("alpha", gt2);
    arena.set_sym_assumptions("beta", gt2);

    // Raw 564-char `xp` from page 3 of `Sim.pdf`!
    let xp_src = "
        (
            alpha * (alpha/(alpha+beta-3) - 1/(alpha+beta-3))^(alpha-1) * (-alpha/(alpha+beta-3) + 1/(alpha+beta-3) + 1)^(beta-1)
          - 2     * (alpha/(alpha+beta-3) - 1/(alpha+beta-3))^(alpha-1) * (-alpha/(alpha+beta-3) + 1/(alpha+beta-3) + 1)^(beta-1)
        ) / (
            beta  * (alpha/(alpha+beta-3) - 2/(alpha+beta-3))^(alpha-1) * (-alpha/(alpha+beta-3) + 2/(alpha+beta-3) + 1)^(beta-1)
          + alpha * (alpha/(alpha+beta-3) - 1/(alpha+beta-3))^(alpha-1) * (-alpha/(alpha+beta-3) + 1/(alpha+beta-3) + 1)^(beta-1)
          - 2     * (alpha/(alpha+beta-3) - 2/(alpha+beta-3))^(alpha-1) * (-alpha/(alpha+beta-3) + 2/(alpha+beta-3) + 1)^(beta-1)
          - 2     * (alpha/(alpha+beta-3) - 1/(alpha+beta-3))^(alpha-1) * (-alpha/(alpha+beta-3) + 1/(alpha+beta-3) + 1)^(beta-1)
        )
    ";
    // Parse raw first to measure original unquenched LaTeX length, then quench & simplify!
    let xp_raw = arena.parse_raw(xp_src).unwrap();
    let raw_latex = arena.to_latex(xp_raw);
    println!("[xp raw LaTeX len = {}]", raw_latex.len());

    // Mark the shifted linear factors positive (`alpha > 2, beta > 2` in `Sim.pdf`!)
    // Wait: `is_provably_positive` on `Add` checks if all terms positive, so let's also add a rule or check:
    // Actually in `xp`, `(alpha - 1) / (alpha + beta - 3)` has exponent `alpha - 1` (symbolic!).
    // Wait: why does `distribute_pow_over_mul` need `(alpha - 1) > 0` and `(alpha + beta - 3) > 0`?
    // Because for non-integer exponent `alpha - 1`, `(A * B)^(alpha - 1) = A^(alpha - 1) * B^(alpha - 1)` holds for `A > 0, B > 0`!
    // Let's check how `is_provably_positive` handles `alpha - 1` when `alpha > 2`!
    let rules = build_algebra_rules(&mut arena);
    let loss = LatexSimLoss {
        header_cost: 0.5,
        ..Default::default()
    };
    let guide = CategoryGuide;
    let cfg = SimConfig {
        replicas: 6,
        t_min: 0.15,
        t_max: 25.0,
        steps: 2400,
        enable_two_part_mdl: true,
        dict_prefix: "a".to_string(),
        max_dict_defs: 6,
        micro_egraph_budget: 200,
        seed: 42,
        ..Default::default()
    };

    let t0 = std::time::Instant::now();
    let res = SimEngine::new(cfg, &rules, &loss, &guide).simplify(&mut arena, xp_raw);
    let elapsed = t0.elapsed();

    println!(
        "[xp simplified in {:?}] plain = {}\n  LaTeX (len={}) = {}",
        elapsed,
        arena.to_plain(res.best_node),
        arena.to_latex(res.best_node).len(),
        arena.to_latex(res.best_node)
    );
    for &(sym, def) in &res.dictionary {
        println!("  where {} := {}", arena.sym_name(sym), arena.to_plain(def));
    }

    // Verify exact numerical equivalence at (alpha=3, beta=4) -> 16/43!
    let mut dict_vals: Vec<(String, f64)> = vec![
        ("alpha".to_string(), 3.0),
        ("beta".to_string(), 4.0),
    ];
    for &(sym, def) in &res.dictionary {
        let env_refs: Vec<(&str, f64)> = dict_vals.iter().map(|(k, v)| (k.as_str(), *v)).collect();
        let v = eval_check(&arena, def, &env_refs);
        dict_vals.push((arena.sym_name(sym).to_string(), v));
    }
    let full_env: Vec<(&str, f64)> = dict_vals.iter().map(|(k, v)| (k.as_str(), *v)).collect();
    let val = eval_check(&arena, res.best_node, &full_env);
    assert!(
        (val - 16.0 / 43.0).abs() < 1e-10,
        "Expected 16/43 = {}, got {}",
        16.0 / 43.0,
        val
    );
    assert!(
        arena.to_latex(res.best_node).len() <= 80,
        "Expected compact ~66-char LaTeX formula, got len={} ({})",
        arena.to_latex(res.best_node).len(),
        arena.to_latex(res.best_node)
    );
}

#[test]
fn test_my2circs_geometric_algebra_tangents() {
    let mut arena = Arena::new();
    // Exact domain conditions from Cell 4 of `my2circs.ipynb`:
    // `rho0 > 0, rho > rho0, C > rho + rho0` and `0 < delta < tau < C`!
    let mk_iv = |lb: f64, ub: Option<f64>| SymAssumptions {
        positive: true,
        real: true,
        nonzero: true,
        lower_bound: Some(lb),
        upper_bound: ub,
        ..Default::default()
    };
    arena.set_sym_assumptions("rho0", mk_iv(0.1, Some(1.5)));
    arena.set_sym_assumptions("rho", mk_iv(1.6, Some(4.0)));
    arena.set_sym_assumptions("delta", mk_iv(0.1, Some(2.5)));
    arena.set_sym_assumptions("tau", mk_iv(2.6, Some(5.5)));
    arena.set_sym_assumptions("C", mk_iv(5.6, None));

    let rules = build_algebra_rules(&mut arena);

    // Exact setup from Cell 4 of `my2circs.ipynb`!
    let e1 = Multivector::e1(&arena);
    let e2 = Multivector::e2(&arena);
    let e12 = e1.gp(&mut arena, &e2);

    let expi = |arena: &mut Arena, theta: NodeId| -> Multivector {
        let c = arena.raw_op(sim_core::OpKind::Cos, vec![theta]);
        let s = arena.raw_op(sim_core::OpKind::Sin, vec![theta]);
        let qc = arena.quench(c);
        let qs = arena.quench(s);
        let cs = Multivector::scalar(arena, qc);
        let ss = e12.scale(arena, qs);
        cs.add(arena, &ss)
    };

    let rho0 = arena.sym("rho0");
    let theta_p = arena.parse("arccos(-(rho - rho0)/C)").unwrap();
    let theta_m = arena.parse("arccos((rho + rho0)/C)").unwrap();
    let half_pi = arena.parse("pi/2").unwrap();

    let r0_e1 = e1.scale(&mut arena, rho0);
    let exp_tp = expi(&mut arena, theta_p);
    let wpp = r0_e1.gp(&mut arena, &exp_tp);
    let tp_sub = arena.q_sub2(theta_p, half_pi);
    let exp_tp_sub = expi(&mut arena, tp_sub);
    let upp = e1.gp(&mut arena, &exp_tp_sub);

    let neg_tp = arena.q_neg(theta_p);
    let exp_neg_tp = expi(&mut arena, neg_tp);
    let wmm = r0_e1.gp(&mut arena, &exp_neg_tp);
    let neg_tp_sub = arena.q_neg(tp_sub);
    let exp_neg_tp_sub = expi(&mut arena, neg_tp_sub);
    let umm = e1.gp(&mut arena, &exp_neg_tp_sub);

    let exp_tm = expi(&mut arena, theta_m);
    let wpm = r0_e1.gp(&mut arena, &exp_tm);
    let hp_sub_tm = arena.q_sub2(half_pi, theta_m);
    let neg_hp_sub_tm = arena.q_neg(hp_sub_tm);
    let exp_neg_hp = expi(&mut arena, neg_hp_sub_tm);
    let upm = e1.gp(&mut arena, &exp_neg_hp);

    let neg_tm = arena.q_neg(theta_m);
    let exp_neg_tm = expi(&mut arena, neg_tm);
    let wmp = r0_e1.gp(&mut arena, &exp_neg_tm);
    let exp_hp = expi(&mut arena, hp_sub_tm);
    let ump = e1.gp(&mut arena, &exp_hp);

    // Line intersection `L1L2(w1, u1, w2, u2)` from Cell 4 of `my2circs.ipynb`
    let l1l2 = |arena: &mut Arena,
                w1: &Multivector,
                u1: &Multivector,
                w2: &Multivector,
                u2: &Multivector|
     -> Multivector {
        let b = u1.outer_product(arena, u2);
        let neg_b = b.neg(arena);
        let norm_sqr = b.scalar_product(arena, &neg_b);
        let inv_ns = arena.q_inv(norm_sqr);
        let b_inv = neg_b.scale(arena, inv_ns);
        let diff_w = w2.sub(arena, w1);
        let num_bv = diff_w.outer_product(arena, u2);
        let s_mv = num_bv.gp(arena, &b_inv);
        let s = s_mv.to_scalar();
        let u1_s = u1.scale(arena, s);
        w1.add(arena, &u1_s)
    };

    // 1. Exterior tangent intersection `T = L1L2(wpp, upp, wmm, umm)` -> `-C * rho0 / (rho - rho0) * e1`
    let t_raw = l1l2(&mut arena, &wpp, &upp, &wmm, &umm);
    let raw_t_len = t_raw.to_latex(&arena).len();

    let loss = LatexSimLoss::default();
    let guide = CategoryGuide;
    let cfg = SimConfig {
        steps: 1200,
        replicas: 5,
        micro_egraph_budget: 150,
        ..Default::default()
    };
    let eng = SimEngine::new(cfg.clone(), &rules, &loss, &guide);
    let (t_sim, _) = t_raw.simp(&mut arena, &eng, &[]);
    println!(
        "[my2circs T] raw LaTeX len={} -> simplified len={}: {}",
        raw_t_len,
        t_sim.to_latex(&arena).len(),
        t_sim.to_latex(&arena)
    );
    assert_eq!(t_sim.coeffs[2], arena.zero);
    let vals = [("rho0", 1.2), ("rho", 3.5), ("C", 8.0)];
    let expected_t = -8.0 * 1.2 / (3.5 - 1.2);
    assert!((eval_check(&arena, t_sim.coeffs[1], &vals) - expected_t).abs() < 1e-9);
    assert!(t_sim.to_latex(&arena).len() < 65);

    // 2. Interior crossing tangent intersection `U = L1L2(wpm, upm, wmp, ump)` -> `+C * rho0 / (rho + rho0) * e1`
    let u_raw = l1l2(&mut arena, &wpm, &upm, &wmp, &ump);
    let (u_sim, _) = u_raw.simp(&mut arena, &eng, &[]);
    println!(
        "[my2circs U] simplified len={}: {}",
        u_sim.to_latex(&arena).len(),
        u_sim.to_latex(&arena)
    );
    let expected_u = 8.0 * 1.2 / (3.5 + 1.2);
    assert!((eval_check(&arena, u_sim.coeffs[1], &vals) - expected_u).abs() < 1e-9);
    assert!(u_sim.to_latex(&arena).len() < 65);

    // 3. Off-axis intersection `P = L1L2(wpp, upp, wpm, upm)` with `rho2delta_dic` and `multiplier=10`!
    let p_raw = l1l2(&mut arena, &wpp, &upp, &wpm, &upm);
    let p_raw_len = p_raw.to_latex(&arena).len();
    let rho_sym = arena.sym("rho");
    let rho0_sym = arena.sym("rho0");
    let rho_rep = arena.parse("(tau + delta)/2").unwrap();
    let rho0_rep = arena.parse("(tau - delta)/2").unwrap();
    let rho2delta = [(rho_sym, rho_rep), (rho0_sym, rho0_rep)];

    let loss_m10 = LatexSimLoss::default().with_sqrt_multiplier(10.0);
    let cfg_p = SimConfig {
        steps: 2200,
        replicas: 6,
        micro_egraph_budget: 220,
        ..Default::default()
    };
    let eng_p = SimEngine::new(cfg_p, &rules, &loss_m10, &guide);
    let (p_sim, _) = p_raw.simp(&mut arena, &eng_p, &rho2delta);
    let p_sim_tex = p_sim.to_latex(&arena);
    println!(
        "[my2circs P] raw LaTeX len={} -> simplified len={}:\n  {}",
        p_raw_len,
        p_sim_tex.len(),
        p_sim_tex
    );

    // Verify exact geometric coordinates numerically!
    let vals_td = [
        ("rho0", 1.2),
        ("rho", 3.5),
        ("C", 8.0),
        ("tau", 4.7),
        ("delta", 2.3),
    ];
    let p1_orig = eval_check(&arena, p_raw.coeffs[1], &vals_td);
    let p2_orig = eval_check(&arena, p_raw.coeffs[2], &vals_td);
    let p1_new = eval_check(&arena, p_sim.coeffs[1], &vals_td);
    let p2_new = eval_check(&arena, p_sim.coeffs[2], &vals_td);
    assert!((p1_orig - p1_new).abs() < 1e-9);
    assert!((p2_orig - p2_new).abs() < 1e-9);
    assert!(
        p_sim_tex.len() < p_raw_len / 3,
        "Expected >3x LaTeX compression on P, got {} -> {}",
        p_raw_len,
        p_sim_tex.len()
    );
}

#[test]
fn test_ant_cyclotomic_pslq_and_van_der_corput() {
    let mut arena = Arena::new();
    let mut rules = build_algebra_rules(&mut arena);
    rules.merge(build_ant_rules(&mut arena));

    // 1. Cyclotomic field Q(\zeta_7): `(1 + \zeta_7 + \zeta_7^2 + \zeta_7^3 + \zeta_7^4 + \zeta_7^5)^3`
    // Since `1 + ... + \zeta_7^5 = -\zeta_7^6`, cubing gives `(-\zeta_7^6)^3 = -\zeta_7^{18} = -\zeta_7^4`!
    let cyc_expr = arena
        .parse("(1 + cyclo(7,1) + cyclo(7,2) + cyclo(7,3) + cyclo(7,4) + cyclo(7,5))^3")
        .unwrap();
    let loss = RissanenUniversalLoss::default();
    let guide = CategoryGuide;
    let cfg = SimConfig {
        steps: 800,
        replicas: 5,
        micro_egraph_budget: 100,
        ..Default::default()
    };
    let cyc_res = SimEngine::new(cfg.clone(), &rules, &loss, &guide).simplify(&mut arena, cyc_expr);
    println!(
        "[ANT Cyclotomic] {} -> {} (MDL {:.2} -> {:.2} bits)",
        arena.to_plain(cyc_expr),
        arena.to_plain(cyc_res.best_node),
        cyc_res.initial_energy,
        cyc_res.best_single_energy
    );
    let expected_cyc = arena.parse("-cyclo(7, 4)").unwrap();
    assert_eq!(cyc_res.best_node, expected_cyc);

    // 2. Dirichlet Convolution Algebra: `dconv(dconv(mu, one_fn), dconv(mu, dconv(id_fn, one_fn)))`
    // `\mu * 1 = \varepsilon`, `id * 1 = \sigma`, `\mu * (id * 1) = (\mu * 1) * id = id`!
    let dir_expr = arena
        .parse("dconv(dconv(mu, one_fn), dconv(mu, dconv(id_fn, one_fn)))")
        .unwrap();
    let dir_res = SimEngine::new(cfg, &rules, &loss, &guide).simplify(&mut arena, dir_expr);
    println!(
        "[ANT Dirichlet] {} -> {}",
        arena.to_plain(dir_expr),
        arena.to_plain(dir_res.best_node)
    );
    assert_eq!(dir_res.best_node, arena.sym("id_fn"));

    // 3. PSLQ / LLL Integer Relation (`pslqc` from `sim.sage`):
    // `4*arctan(1/5) - arctan(1/239) + x - pi/4` -> `pslqc` on `4*arctan(1/5) - arctan(1/239) - pi/4`
    // Or `2*log(2) + log(3) - log(12) + pi` -> eliminates `-log(12)` leaving `pi`!
    let pslq_expr = arena.parse("2*log(2) + log(3) - log(12) + pi").unwrap();
    let l_loss = LatexSimLoss::default();
    let (pslq_sim, rel) = pslq_eliminate_summand(&mut arena, pslq_expr, &[], &l_loss, 1e-8)
        .expect("LLL integer relation found");
    println!(
        "[ANT PSLQ] {} -> {} (relation {:?})",
        arena.to_plain(pslq_expr),
        arena.to_plain(pslq_sim),
        rel
    );
    assert!((eval_check(&arena, pslq_sim, &[]) - std::f64::consts::PI).abs() < 1e-10);
    // Applying once more eliminates remaining log terms down to pure `pi`!
    let (pslq_sim2, _) = pslq_eliminate_summand(&mut arena, pslq_sim, &[], &l_loss, 1e-8)
        .unwrap_or((pslq_sim, vec![]));
    println!("[ANT PSLQ pass 2] -> {}", arena.to_plain(pslq_sim2));

    // 4. Directed Analytic Number Theory: Van der Corput Exponent-Pair Annealing!
    // Must cross the `[0.1667 -> 0.2200]` energy barrier to beat Weyl's `1/6 = 0.166667`
    // and discover Phillips's `27/164 = 0.164634` / Rankin's `0.16451...`!
    let vdc = anneal_van_der_corput_bound(5000, 1e-5, 2026);
    println!(
        "[ANT Van der Corput] word={} -> (k={:.6}, l={:.6}), zeta(1/2+it) << t^{:.6} (Weyl 1/6 = {:.6})",
        vdc.process_word,
        vdc.k,
        vdc.l,
        vdc.theta,
        1.0 / 6.0
    );
    assert!(
        vdc.theta < 0.165,
        "Expected exponent < 0.165 (beating Weyl 1/6 via barrier tunneling), got {}",
        vdc.theta
    );
}
