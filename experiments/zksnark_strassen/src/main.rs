mod bilinear;
mod json;
mod r1cs;
mod rng;

use std::fs;
use std::time::Instant;

use bilinear::{
    build_bilinear_problems, build_schonhage_strassen_problems, format_signed_linform,
    optimize_bilinear_parallel_tempering, BilinearProblem, BilinearState, CoeffDomain,
    LinearCseProgram, WireMetric,
};
use json::JsonVal;
use r1cs::{
    build_zk_gadgets, compile_cse_r1cs, compile_naive_r1cs, optimize_r1cs_parallel_tempering,
    R1csSystem,
};
use rng::{Fp, SplitMix64, MOD_P};

fn r1cs_to_json(sys: &R1csSystem, runtime_ms: f64) -> JsonVal {
    let encode_matrix = |rows: &[Vec<(usize, Fp)>]| -> JsonVal {
        JsonVal::arr(
            rows.iter()
                .map(|r| {
                    JsonVal::arr(
                        r.iter()
                            .map(|&(col, coeff)| {
                                JsonVal::arr(vec![JsonVal::usize(col), JsonVal::str(&coeff.0.to_string())])
                            })
                            .collect(),
                    )
                })
                .collect(),
        )
    };

    JsonVal::obj_pretty(
        vec![
            ("num_constraints", JsonVal::usize(sys.num_constraints())),
            ("num_witness", JsonVal::usize(sys.num_witness)),
            ("r1cs_nnz", JsonVal::usize(sys.nnz())),
            ("mdl_cost", JsonVal::float(sys.mdl_cost)),
            ("runtime_ms", JsonVal::float(runtime_ms)),
            (
                "witness_names",
                JsonVal::arr(sys.witness_names.iter().map(|s| JsonVal::str(s)).collect()),
            ),
            (
                "output_cols",
                JsonVal::arr(sys.output_cols.iter().map(|&c| JsonVal::usize(c)).collect()),
            ),
            (
                "solve_col",
                JsonVal::arr(sys.solve_col.iter().map(|&c| JsonVal::usize(c)).collect()),
            ),
            ("A", encode_matrix(&sys.a_rows)),
            ("B", encode_matrix(&sys.b_rows)),
            ("C", encode_matrix(&sys.c_rows)),
            (
                "formulas",
                JsonVal::arr(sys.formulas_human.iter().map(|s| JsonVal::str(s)).collect()),
            ),
        ],
        6,
    )
}

fn cse_prog_to_json(prog: &LinearCseProgram) -> JsonVal {
    let steps = JsonVal::arr(
        prog.steps
            .iter()
            .map(|st| {
                JsonVal::obj(vec![
                    ("out", JsonVal::str(&st.out_name)),
                    ("lhs", JsonVal::str(&st.lhs_name)),
                    ("lhs_sign", JsonVal::int(st.lhs_sign as i64)),
                    ("rhs", JsonVal::str(&st.rhs_name)),
                    ("rhs_sign", JsonVal::int(st.rhs_sign as i64)),
                ])
            })
            .collect(),
    );
    let outs = JsonVal::arr(
        prog.row_exprs
            .iter()
            .map(|opt| match opt {
                None => JsonVal::obj(vec![("wire", JsonVal::str("0")), ("sign", JsonVal::int(0))]),
                Some((name, sign)) => JsonVal::obj(vec![
                    ("wire", JsonVal::str(name)),
                    ("sign", JsonVal::int(*sign as i64)),
                ]),
            })
            .collect(),
    );
    JsonVal::obj(vec![
        ("num_additions", JsonVal::usize(prog.steps.len())),
        ("steps", steps),
        ("row_outputs", outs),
    ])
}

fn bilinear_result_to_json(
    prob: &BilinearProblem,
    init: &BilinearState,
    best: &BilinearState,
    runtime_ms: f64,
) -> JsonVal {
    let active_slots: Vec<usize> = (0..best.max_slots())
        .filter(|&r| best.is_active(r))
        .collect();
    let m_names: Vec<String> = (0..active_slots.len())
        .map(|i| format!("m{}", i + 1))
        .collect();

    let w_denom: i64 = if prob.domain == CoeffDomain::DyadicQuarterInt {
        4
    } else {
        1
    };

    let products_json: Vec<JsonVal> = active_slots
        .iter()
        .enumerate()
        .map(|(idx, &r)| {
            let lhs = format_signed_linform(&best.u[r], &prob.a_names, prob.domain);
            let rhs = format_signed_linform(&best.v[r], &prob.b_names, prob.domain);
            JsonVal::obj(vec![
                ("name", JsonVal::str(&m_names[idx])),
                (
                    "u",
                    JsonVal::arr(best.u[r].iter().map(|&x| JsonVal::int(x as i64)).collect()),
                ),
                (
                    "v",
                    JsonVal::arr(best.v[r].iter().map(|&x| JsonVal::int(x as i64)).collect()),
                ),
                (
                    "w",
                    JsonVal::arr(best.w[r].iter().map(|&x| JsonVal::int(x as i64)).collect()),
                ),
                (
                    "formula",
                    JsonVal::str(&format!("{} = ({}) * ({})", m_names[idx], lhs, rhs)),
                ),
            ])
        })
        .collect();

    let mut recon_formulas = Vec::new();
    for k in 0..prob.p {
        let wk: Vec<i8> = active_slots.iter().map(|&r| best.w[r][k]).collect();
        let rhs = format_signed_linform(&wk, &m_names, prob.domain);
        if w_denom == 4 {
            recon_formulas.push(format!("{} = (1/4) * ({})", prob.f_names[k], rhs));
        } else if prob.domain == CoeffDomain::Fermat17Shift {
            recon_formulas.push(format!("{} ≡ {} (mod 17)", prob.f_names[k], rhs));
        } else {
            recon_formulas.push(format!("{} = {}", prob.f_names[k], rhs));
        }
    }

    let (iu, iv, iw) = init.raw_nnz();
    let (bu, bv, bw) = best.raw_nnz();
    let (u_cse, v_cse, w_cse) = best.synthesize_cse_programs(prob);
    let total_cse_adds = u_cse.steps.len() + v_cse.steps.len() + w_cse.steps.len();

    JsonVal::obj_pretty(
        vec![
            ("name", JsonVal::str(prob.name)),
            ("description", JsonVal::str(prob.description)),
            (
                "domain",
                JsonVal::str(match prob.domain {
                    CoeffDomain::TernaryInt => "Z",
                    CoeffDomain::Gf2 => "GF2",
                    CoeffDomain::DyadicQuarterInt => "Dyadic4",
                    CoeffDomain::Fermat17Shift => "Fermat17",
                }),
            ),
            ("w_scale_denominator", JsonVal::int(w_denom)),
            (
                "wire_metric",
                JsonVal::str(match prob.wire_metric {
                    WireMetric::RawNonzeros => "raw_nonzeros",
                    WireMetric::HierarchicalLinearCse => "hierarchical_linear_cse",
                }),
            ),
            ("m", JsonVal::usize(prob.m)),
            ("n", JsonVal::usize(prob.n)),
            ("p", JsonVal::usize(prob.p)),
            (
                "a_names",
                JsonVal::arr(prob.a_names.iter().map(|s| JsonVal::str(s)).collect()),
            ),
            (
                "b_names",
                JsonVal::arr(prob.b_names.iter().map(|s| JsonVal::str(s)).collect()),
            ),
            (
                "f_names",
                JsonVal::arr(prob.f_names.iter().map(|s| JsonVal::str(s)).collect()),
            ),
            (
                "target_tensor",
                JsonVal::arr(prob.target.iter().map(|&x| JsonVal::int(x as i64)).collect()),
            ),
            ("initial_rank", JsonVal::usize(init.active_rank())),
            ("initial_raw_nnz", JsonVal::usize(iu + iv + iw)),
            ("initial_naive_additions", JsonVal::usize(init.naive_additions(prob.p))),
            ("initial_cse_additions", JsonVal::usize(init.cse_additions(prob))),
            ("initial_mdl", JsonVal::float(init.mdl_energy(prob))),
            ("discovered_rank", JsonVal::usize(best.active_rank())),
            ("discovered_raw_nnz", JsonVal::usize(bu + bv + bw)),
            ("discovered_u_nnz", JsonVal::usize(bu)),
            ("discovered_v_nnz", JsonVal::usize(bv)),
            ("discovered_w_nnz", JsonVal::usize(bw)),
            ("discovered_naive_additions", JsonVal::usize(best.naive_additions(prob.p))),
            ("discovered_cse_additions", JsonVal::usize(total_cse_adds)),
            ("discovered_u_cse_adds", JsonVal::usize(u_cse.steps.len())),
            ("discovered_v_cse_adds", JsonVal::usize(v_cse.steps.len())),
            ("discovered_w_cse_adds", JsonVal::usize(w_cse.steps.len())),
            ("discovered_mdl", JsonVal::float(best.mdl_energy(prob))),
            ("residual_l1", JsonVal::usize(best.residual_l1(prob))),
            ("runtime_ms", JsonVal::float(runtime_ms)),
            ("products", JsonVal::arr_pretty(products_json, 6)),
            (
                "reconstructions",
                JsonVal::arr(recon_formulas.iter().map(|s| JsonVal::str(s)).collect()),
            ),
            (
                "linear_cse_circuit",
                JsonVal::obj(vec![
                    ("total_additions", JsonVal::usize(total_cse_adds)),
                    ("u_pre_additions", cse_prog_to_json(&u_cse)),
                    ("v_pre_additions", cse_prog_to_json(&v_cse)),
                    ("w_post_additions", cse_prog_to_json(&w_cse)),
                ]),
            ),
        ],
        4,
    )
}

fn run_bilinear_suite(
    specs: &[(BilinearProblem, bool, usize)],
    base_seed: u64,
) -> Vec<JsonVal> {
    let mut entries = Vec::new();
    for (b_idx, (prob, split_terms, steps)) in specs.iter().enumerate() {
        let t0 = Instant::now();
        let (init_st, best_st) = optimize_bilinear_parallel_tempering(
            prob,
            *split_terms,
            16, // R = 16 coupled replicas
            *steps,
            base_seed + (b_idx as u64) * 7919,
        );
        let ms = t0.elapsed().as_secs_f64() * 1000.0;

        let res_err = best_st.residual_l1(prob);
        assert_eq!(res_err, 0, "Residual L1 must be 0 on {}", prob.name);

        let (iu, iv, iw) = init_st.raw_nnz();
        let (bu, bv, bw) = best_st.raw_nnz();
        let init_cse_adds = init_st.cse_additions(prob);
        let (u_cse, v_cse, w_cse) = best_st.synthesize_cse_programs(prob);
        let best_cse_adds = u_cse.steps.len() + v_cse.steps.len() + w_cse.steps.len();

        println!(
            "{:<34} | {:>2} -> {:>2} | {:>3} -> {:>2} | {:>2}->{:>2} ({}/{}/{}) | {:>8.2}",
            prob.name,
            init_st.active_rank(),
            best_st.active_rank(),
            iu + iv + iw,
            bu + bv + bw,
            init_cse_adds,
            best_cse_adds,
            u_cse.steps.len(),
            v_cse.steps.len(),
            w_cse.steps.len(),
            ms
        );

        let active_slots: Vec<usize> = (0..best_st.max_slots())
            .filter(|&r| best_st.is_active(r))
            .collect();
        let m_names: Vec<String> = (0..active_slots.len())
            .map(|i| format!("m{}", i + 1))
            .collect();
        for (idx, &r) in active_slots.iter().enumerate() {
            println!(
                "    {} = ({}) * ({})",
                m_names[idx],
                format_signed_linform(&best_st.u[r], &prob.a_names, prob.domain),
                format_signed_linform(&best_st.v[r], &prob.b_names, prob.domain)
            );
        }
        for k in 0..prob.p {
            let wk: Vec<i8> = active_slots.iter().map(|&r| best_st.w[r][k]).collect();
            let rhs = format_signed_linform(&wk, &m_names, prob.domain);
            if prob.domain == CoeffDomain::DyadicQuarterInt {
                println!("    {} = (1/4) * ({})", prob.f_names[k], rhs);
            } else if prob.domain == CoeffDomain::Fermat17Shift {
                println!("    {} ≡ {} (mod 17)", prob.f_names[k], rhs);
            } else {
                println!("    {} = {}", prob.f_names[k], rhs);
            }
        }

        entries.push(bilinear_result_to_json(prob, &init_st, &best_st, ms));
    }
    entries
}

fn main() {
    println!("==================================================================================");
    println!("  Sim Algebraic Circuit, Bilinear Rank & Schönhage–Strassen NTT Compressor (Rust) ");
    println!("==================================================================================");

    let total_t0 = Instant::now();

    // ------------------------------------------------------------------------
    // PART 1: ZK-SNARK (R1CS Quadratic Constraint Minimization over F_p)
    // ------------------------------------------------------------------------
    println!("\n[Part 1] ZK-SNARK R1CS Constraint Minimization over F_p (p = 2^61 - 1):");
    println!(
        "{:<26} | {:>9} | {:>9} | {:>9} | {:>10} | {:>8}",
        "Gadget", "Naive", "CSE", "Sim(MDL)", "Sim MDL", "Time(ms)"
    );
    println!("{}", "-".repeat(86));

    let gadgets = build_zk_gadgets();
    let mut zk_json_entries = Vec::new();

    for (g_idx, g) in gadgets.iter().enumerate() {
        let num_in = g.input_names.len();
        let t_naive = Instant::now();
        let sys_naive = compile_naive_r1cs(num_in, &g.input_names, &g.output_names, &g.asts);
        let ms_naive = t_naive.elapsed().as_secs_f64() * 1000.0;

        let t_cse = Instant::now();
        let sys_cse = compile_cse_r1cs(num_in, &g.input_names, &g.output_names, &g.asts);
        let ms_cse = t_cse.elapsed().as_secs_f64() * 1000.0;

        let t_sim = Instant::now();
        let sys_sim = optimize_r1cs_parallel_tempering(
            num_in,
            &g.input_names,
            &g.output_names,
            &g.asts,
            12,
            3_500,
            0x51A7_0001_u64 + (g_idx as u64) * 1337,
        );
        let ms_sim = t_sim.elapsed().as_secs_f64() * 1000.0;

        let mut vrng = SplitMix64::new(0x9999_0000 + g_idx as u64);
        for _ in 0..50 {
            let inputs: Vec<Fp> = (0..num_in).map(|_| vrng.gen_fp_nonzero()).collect();
            let expected: Vec<Fp> = g.asts.iter().map(|a| a.eval(&inputs)).collect();
            let out_naive = sys_naive.execute_and_verify(&inputs).expect("naive R1CS valid");
            let out_cse = sys_cse.execute_and_verify(&inputs).expect("CSE R1CS valid");
            let out_sim = sys_sim.execute_and_verify(&inputs).expect("Sim R1CS valid");
            assert_eq!(out_naive, expected, "naive mismatch on {}", g.name);
            assert_eq!(out_cse, expected, "CSE mismatch on {}", g.name);
            assert_eq!(out_sim, expected, "Sim mismatch on {}", g.name);
        }

        println!(
            "{:<26} | {:>4} ({:>2}) | {:>4} ({:>2}) | {:>4} ({:>2}) | {:>10.2} | {:>8.2}",
            g.name,
            sys_naive.num_constraints(),
            sys_naive.nnz(),
            sys_cse.num_constraints(),
            sys_cse.nnz(),
            sys_sim.num_constraints(),
            sys_sim.nnz(),
            sys_sim.mdl_cost,
            ms_sim
        );

        zk_json_entries.push(JsonVal::obj_pretty(
            vec![
                ("name", JsonVal::str(g.name)),
                ("description", JsonVal::str(g.description)),
                (
                    "input_names",
                    JsonVal::arr(g.input_names.iter().map(|s| JsonVal::str(s)).collect()),
                ),
                (
                    "output_names",
                    JsonVal::arr(g.output_names.iter().map(|s| JsonVal::str(s)).collect()),
                ),
                ("naive", r1cs_to_json(&sys_naive, ms_naive)),
                ("cse", r1cs_to_json(&sys_cse, ms_cse)),
                ("sim", r1cs_to_json(&sys_sim, ms_sim)),
            ],
            4,
        ));
    }

    // ------------------------------------------------------------------------
    // PART 2: Bilinear Complexity — Karatsuba, Skew, Poly-Deg2, & Strassen-Winograd
    // ------------------------------------------------------------------------
    println!("\n[Part 2] Bilinear Tensor-Rank Compression (R = 16 Coupled Replicas, Zero Prior Formulas):");
    println!(
        "{:<34} | {:>8} | {:>9} | {:>16} | {:>8}",
        "Benchmark", "Rank", "Raw NNZ", "CSE Adds (U/V/W)", "Time(ms)"
    );
    println!("{}", "-".repeat(86));
    let bilinear_specs = build_bilinear_problems();
    let bilinear_json_entries = run_bilinear_suite(&bilinear_specs, 0xB171_EA20_u64);

    // ------------------------------------------------------------------------
    // PART 3: Polynomial Convolution & Fermat-Ring Schönhage–Strassen Discovery
    // ------------------------------------------------------------------------
    println!("\n[Part 3] Polynomial Convolution & Fermat-Ring (Z/17Z) Schönhage–Strassen Discovery:");
    println!(
        "{:<34} | {:>8} | {:>9} | {:>16} | {:>8}",
        "Benchmark", "Rank", "Raw NNZ", "CSE Adds (U/V/W)", "Time(ms)"
    );
    println!("{}", "-".repeat(86));
    let ss_specs = build_schonhage_strassen_problems();
    let ss_json_entries = run_bilinear_suite(&ss_specs, 0x5517_FF70_u64);

    let total_ms = total_t0.elapsed().as_secs_f64() * 1000.0;
    println!("\nTotal suite wall-clock time: {:.2} ms", total_ms);

    let root_json = JsonVal::obj_pretty(
        vec![
            ("prime_modulus_str", JsonVal::str(&MOD_P.to_string())),
            ("total_runtime_ms", JsonVal::float(total_ms)),
            ("zk_snark_r1cs_gadgets", JsonVal::arr_pretty(zk_json_entries, 2)),
            ("bilinear_complexity", JsonVal::arr_pretty(bilinear_json_entries, 2)),
            (
                "polynomial_convolution_schonhage_strassen",
                JsonVal::arr_pretty(ss_json_entries, 2),
            ),
        ],
        0,
    );

    fs::write("results.json", format!("{}\n", root_json.0)).expect("write results.json");
    println!("Wrote results.json successfully.");
}
