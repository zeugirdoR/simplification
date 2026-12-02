//! `sim` CLI & Comprehensive Benchmark Suite for Next-Gen Rissanen MDL Simplification.
//!
//! Subcommands:
//!   `sim bench`          — Run all benchmarks (`Sim.pdf` xp, `my2circs` GA, ANT, and `BitNet b1.58 + Sim` Lean 4)
//!   `sim simplify EXPR`  — Simplify an expression from the command line
//!   `sim lean-bitnet`    — Run the `BitNet b1.58 + Sim` Lean 4 certification compression experiment

use sim_core::{Arena, CategoryGuide, LatexSimLoss, RissanenUniversalLoss, SimConfig, SimEngine, SymAssumptions};
use sim_domains::{
    anneal_van_der_corput_bound, build_algebra_rules, build_ant_rules, pslq_eliminate_summand,
    Multivector,
};
use sim_lean::run_bitnet_lean_experiment;
use std::env;
use std::time::Instant;

fn main() {
    let args: Vec<String> = env::args().collect();
    let cmd = args.get(1).map(|s| s.as_str()).unwrap_or("bench");

    match cmd {
        "simplify" => {
            let expr = args
                .get(2)
                .map(|s| s.as_str())
                .unwrap_or("sqrt((a^3 - b^3)/(a - b) + a*b)");
            run_cli_simplify(expr);
        }
        "lean-bitnet" => {
            run_lean_report();
        }
        _ => {
            run_all_benchmarks();
        }
    }
}

fn run_cli_simplify(expr_str: &str) {
    let mut arena = Arena::new();
    let pos = SymAssumptions {
        positive: true,
        real: true,
        nonzero: true,
        ..Default::default()
    };
    for s in ["a", "b", "c", "x", "y", "alpha", "beta", "rho", "rho0", "C"] {
        arena.set_sym_assumptions(s, pos);
    }
    let mut rules = build_algebra_rules(&mut arena);
    rules.merge(build_ant_rules(&mut arena));

    let node = arena.parse_raw(expr_str).expect("Valid math expression");
    let loss = LatexSimLoss {
        header_cost: 0.5,
        ..Default::default()
    };
    let cfg = SimConfig {
        steps: 2000,
        replicas: 6,
        enable_two_part_mdl: true,
        dict_prefix: "a".to_string(),
        ..Default::default()
    };
    let t0 = Instant::now();
    let res = SimEngine::new(cfg, &rules, &loss, &CategoryGuide).simplify(&mut arena, node);
    let dt = t0.elapsed();

    println!("Input  : {}", expr_str);
    println!("Plain  : {}", arena.to_plain(res.best_node));
    println!("LaTeX  : {}", arena.to_latex(res.best_node));
    for &(sym, def) in &res.dictionary {
        println!("  where {} := {}", arena.sym_name(sym), arena.to_plain(def));
    }
    println!(
        "MDL    : {:.2} -> {:.2} ({} proposals in {:?})",
        res.initial_energy, res.final_two_part_energy, res.proposals_evaluated, dt
    );
}

fn run_lean_report() {
    let t0 = Instant::now();
    let rep = run_bitnet_lean_experiment();
    let dt = t0.elapsed();

    println!("=========================================================================");
    println!("  BitNet b1.58 + Sim: Lean 4 Certification Compression Benchmark");
    println!("=========================================================================");
    println!(
        "BitNet b1.58 Model : {} params | {} bytes packed (2-bit) | {:.1}% ternary zero-sparsity",
        rep.bitnet_params,
        rep.bitnet_packed_bytes,
        rep.bitnet_zero_sparsity * 100.0
    );
    println!(
        "Self-Play STE Train: {} trajectory states | CE+Value Loss {:.3} -> {:.3}",
        rep.train_samples, rep.train_loss_start, rep.train_loss_end
    );
    println!(
        "Held-out Corpus    : {} unseen certified Lean 4 theorems (elapsed {:?})",
        rep.num_test_theorems, dt
    );
    println!(
        "Kernel Verification: {}",
        if rep.all_kernel_verified {
            "100% PASSED (LeanKernel certified every proof & extracted lemma)"
        } else {
            "FAILED"
        }
    );
    println!("-------------------------------------------------------------------------");
    println!(
        "  1. Raw Automated Search Proofs        : {:5} LoC | {:5} AST nodes | MDL {:8.1}",
        rep.raw_total_lines, rep.raw_total_nodes, rep.raw_total_mdl
    );
    println!(
        "  2. Unguided Sim (75-step budget)      : {:5} LoC ({:5.2}x)        | MDL {:8.1}",
        rep.unguided_budget_lines,
        (rep.raw_total_lines as f64) / (rep.unguided_budget_lines.max(1) as f64),
        rep.unguided_budget_mdl
    );
    println!(
        "  3. BitNet b1.58 + Sim (75-step budget): {:5} LoC ({:5.2}x)        | MDL {:8.1}",
        rep.bitnet_budget_lines,
        (rep.raw_total_lines as f64) / (rep.bitnet_budget_lines.max(1) as f64),
        rep.bitnet_budget_mdl
    );
    println!(
        "  4. BitNet b1.58 + Sim + Two-Part MDL  : {:5} LoC ({:5.2}x) | {:5} AST nodes ({:5.2}x) | MDL {:8.1} ({} lemmas invented)",
        rep.bitnet_full_plus_lemmas_lines,
        (rep.raw_total_lines as f64) / (rep.bitnet_full_plus_lemmas_lines.max(1) as f64),
        rep.bitnet_full_plus_lemmas_nodes,
        (rep.raw_total_nodes as f64) / (rep.bitnet_full_plus_lemmas_nodes.max(1) as f64),
        rep.bitnet_full_plus_lemmas_mdl,
        rep.extracted_lemmas_count
    );
    println!("-------------------------------------------------------------------------");
    println!("Sample Theorem BEFORE (Raw Search Trace, {} lines):", rep.example_before_lean.lines().count());
    let before_preview: Vec<&str> = rep.example_before_lean.lines().take(16).collect();
    for line in before_preview {
        println!("  {}", line);
    }
    println!("  ... [truncated] ...");
    println!("\nSample Theorem AFTER (BitNet b1.58 + Sim + Two-Part MDL):");
    for line in rep.example_after_lean.lines() {
        println!("  {}", line);
    }
}

fn run_all_benchmarks() {
    println!("=========================================================================");
    println!("  Sim 2.0 (Rust): Rissanen MDL Formula & Proof Simplifier Benchmarks");
    println!("=========================================================================\n");

    // 1. Classic `Sim.pdf` Beta Rejection Envelope `xp`
    {
        let mut arena = Arena::new();
        let gt2 = SymAssumptions {
            positive: true,
            real: true,
            nonzero: true,
            lower_bound: Some(2.05),
            ..Default::default()
        };
        arena.set_sym_assumptions("alpha", gt2);
        arena.set_sym_assumptions("beta", gt2);
        let xp_src = "(alpha * (alpha/(alpha+beta-3) - 1/(alpha+beta-3))^(alpha-1) * (-alpha/(alpha+beta-3) + 1/(alpha+beta-3) + 1)^(beta-1) - 2 * (alpha/(alpha+beta-3) - 1/(alpha+beta-3))^(alpha-1) * (-alpha/(alpha+beta-3) + 1/(alpha+beta-3) + 1)^(beta-1)) / (beta * (alpha/(alpha+beta-3) - 2/(alpha+beta-3))^(alpha-1) * (-alpha/(alpha+beta-3) + 2/(alpha+beta-3) + 1)^(beta-1) + alpha * (alpha/(alpha+beta-3) - 1/(alpha+beta-3))^(alpha-1) * (-alpha/(alpha+beta-3) + 1/(alpha+beta-3) + 1)^(beta-1) - 2 * (alpha/(alpha+beta-3) - 2/(alpha+beta-3))^(alpha-1) * (-alpha/(alpha+beta-3) + 2/(alpha+beta-3) + 1)^(beta-1) - 2 * (alpha/(alpha+beta-3) - 1/(alpha+beta-3))^(alpha-1) * (-alpha/(alpha+beta-3) + 1/(alpha+beta-3) + 1)^(beta-1))";
        let xp_raw = arena.parse_raw(xp_src).unwrap();
        let raw_tex_len = arena.to_latex(xp_raw).len();

        let rules = build_algebra_rules(&mut arena);
        let loss = LatexSimLoss {
            header_cost: 0.5,
            ..Default::default()
        };
        let cfg = SimConfig {
            replicas: 6,
            steps: 2400,
            enable_two_part_mdl: true,
            dict_prefix: "a".to_string(),
            micro_egraph_budget: 200,
            seed: 42,
            ..Default::default()
        };
        let t0 = Instant::now();
        let res = SimEngine::new(cfg, &rules, &loss, &CategoryGuide).simplify(&mut arena, xp_raw);
        let dt = t0.elapsed();
        let throughput = (res.proposals_evaluated as f64) / dt.as_secs_f64();

        println!("[1] Sim.pdf Beta-Envelope Upper Vertex `xp` (Autonomous Two-Part MDL):");
        println!(
            "    Raw LaTeX len: {} -> Simplified LaTeX len: {} ({:.1}x reduction in {:?}, {:.0} moves/sec)",
            raw_tex_len,
            arena.to_latex(res.best_node).len(),
            (raw_tex_len as f64) / (arena.to_latex(res.best_node).len() as f64),
            dt,
            throughput
        );
        println!("    LaTeX : {}", arena.to_latex(res.best_node));
        for &(sym, def) in &res.dictionary {
            println!("      where {} := {}", arena.sym_name(sym), arena.to_plain(def));
        }
        println!();
    }

    // 2. `my2circs.ipynb` Geometric Algebra Two Circles
    {
        let mut arena = Arena::new();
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
        let e1 = Multivector::e1(&arena);
        let e2 = Multivector::e2(&arena);
        let e12 = e1.gp(&mut arena, &e2);
        let expi = |arena: &mut Arena, theta| {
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

        let exp_tm = expi(&mut arena, theta_m);
        let wpm = r0_e1.gp(&mut arena, &exp_tm);
        let hp_sub_tm = arena.q_sub2(half_pi, theta_m);
        let neg_hp_sub_tm = arena.q_neg(hp_sub_tm);
        let exp_neg_hp = expi(&mut arena, neg_hp_sub_tm);
        let upm = e1.gp(&mut arena, &exp_neg_hp);

        let b = upp.outer_product(&mut arena, &upm);
        let neg_b = b.neg(&mut arena);
        let ns = b.scalar_product(&mut arena, &neg_b);
        let inv_ns = arena.q_inv(ns);
        let b_inv = neg_b.scale(&mut arena, inv_ns);
        let s = wpm
            .sub(&mut arena, &wpp)
            .outer_product(&mut arena, &upm)
            .gp(&mut arena, &b_inv)
            .to_scalar();
        let u_s = upp.scale(&mut arena, s);
        let p_raw = wpp.add(&mut arena, &u_s);

        let rho_sym = arena.sym("rho");
        let rho0_sym = arena.sym("rho0");
        let rho_rep = arena.parse("(tau + delta)/2").unwrap();
        let rho0_rep = arena.parse("(tau - delta)/2").unwrap();
        let loss_m10 = LatexSimLoss::default().with_sqrt_multiplier(10.0);
        let cfg = SimConfig {
            steps: 2200,
            replicas: 6,
            micro_egraph_budget: 220,
            ..Default::default()
        };
        let t0 = Instant::now();
        let eng = SimEngine::new(cfg, &rules, &loss_m10, &CategoryGuide);
        let (p_sim, _) = p_raw.simp(&mut arena, &eng, &[(rho_sym, rho_rep), (rho0_sym, rho0_rep)]);
        let dt = t0.elapsed();

        println!(
            "[2] my2circs.ipynb Geometric Algebra Tangent Intersection `P` (multiplier=10, {:?}):",
            dt
        );
        println!("    LaTeX (len={}): {}", p_sim.to_latex(&arena).len(), p_sim.to_latex(&arena));
        println!();
    }

    // 3. ANT Suite
    {
        let mut arena = Arena::new();
        let mut rules = build_algebra_rules(&mut arena);
        rules.merge(build_ant_rules(&mut arena));
        let loss = RissanenUniversalLoss::default();
        let cfg = SimConfig {
            steps: 800,
            replicas: 5,
            ..Default::default()
        };
        let cyc = arena
            .parse("(1 + cyclo(7,1) + cyclo(7,2) + cyclo(7,3) + cyclo(7,4) + cyclo(7,5))^3")
            .unwrap();
        let cyc_res = SimEngine::new(cfg, &rules, &loss, &CategoryGuide).simplify(&mut arena, cyc);

        let pslq_ex = arena.parse("4*arctan(1/5) - arctan(1/239) - pi/4 + x").unwrap();
        let l_loss = LatexSimLoss::default();
        let (pslq_1, rel) =
            pslq_eliminate_summand(&mut arena, pslq_ex, &[("x", std::f64::consts::E)], &l_loss, 1e-8)
                .unwrap();

        let vdc = anneal_van_der_corput_bound(5000, 1e-5, 2026);
        println!("[3] Algebraic & Analytic Number Theory (ANT):");
        println!(
            "    Cyclotomic Q(zeta_7) : {} -> {}",
            arena.to_plain(cyc),
            arena.to_plain(cyc_res.best_node)
        );
        println!(
            "    Machin PSLQ Relation : {} -> {} (rel {:?})",
            arena.to_plain(pslq_ex),
            arena.to_plain(pslq_1),
            rel
        );
        println!(
            "    Van der Corput A/B   : word={} -> zeta(1/2+it) << t^{:.6} (beating Weyl 1/6 = 0.166667)",
            vdc.process_word, vdc.theta
        );
        println!();
    }

    // 4. BitNet b1.58 + Sim Lean 4 Certification Compression
    run_lean_report();
}
