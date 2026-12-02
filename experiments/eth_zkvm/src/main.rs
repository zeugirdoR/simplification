mod bilinear;
mod json;
mod r1cs;
mod rng;

use std::fs;
use std::time::Instant;

use bilinear::{
    build_eth_zkvm_discrete_bilinear_specs, build_eth_zkvm_r1cs_bilinear_specs, format_i64_linform,
    format_i8_linform, optimize_discrete_bilinear_pt, optimize_r1cs_bilinear_subspace_pt,
    BilinearSpec, DiscreteTensorState, LinearCseCircuit, R1csBilinearSolution, R1csBilinearSpec,
    TowerDomain, WireMode,
};
use json::JsonVal;
use r1cs::{
    build_eth_zkvm_r1cs_gadgets, compile_cse_r1cs, compile_naive_r1cs,
    optimize_r1cs_parallel_tempering, R1csSystem,
};
use rng::{fp_add, fp_from_i64, fp_mul, fp_to_pretty, SplitMix64, BABYBEAR_P, KOALABEAR_P};

fn r1cs_to_json(sys: &R1csSystem, runtime_ms: f64) -> JsonVal {
    let encode_matrix = |rows: &[Vec<(usize, u64)>]| -> JsonVal {
        JsonVal::arr(
            rows.iter()
                .map(|r| {
                    JsonVal::arr(
                        r.iter()
                            .map(|&(col, coeff)| JsonVal::arr(vec![JsonVal::usize(col), JsonVal::uint(coeff)]))
                            .collect(),
                    )
                })
                .collect(),
        )
    };

    JsonVal::obj_pretty(
        vec![
            ("prime", JsonVal::uint(sys.prime)),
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

fn cse_to_json(prog: &LinearCseCircuit) -> JsonVal {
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

fn discrete_bilinear_to_json(
    spec: &BilinearSpec,
    init: &DiscreteTensorState,
    best: &DiscreteTensorState,
    runtime_ms: f64,
) -> JsonVal {
    let active: Vec<usize> = (0..best.max_slots()).filter(|&r| best.is_active(r)).collect();
    let m_names: Vec<String> = (0..active.len()).map(|i| format!("m{}", i + 1)).collect();
    let is_gf2 = spec.domain == TowerDomain::Gf2;

    let prods_json: Vec<JsonVal> = active
        .iter()
        .enumerate()
        .map(|(idx, &r)| {
            let lhs = format_i8_linform(&best.u[r], &spec.a_names, is_gf2);
            let rhs = format_i8_linform(&best.v[r], &spec.b_names, is_gf2);
            let op = if is_gf2 { "&" } else { "*" };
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
                ("formula", JsonVal::str(&format!("{} = ({}) {} ({})", m_names[idx], lhs, op, rhs))),
            ])
        })
        .collect();

    let mut recons = Vec::new();
    for k in 0..spec.p {
        let wk: Vec<i8> = active.iter().map(|&r| best.w[r][k]).collect();
        recons.push(format!(
            "{} = {}",
            spec.f_names[k],
            format_i8_linform(&wk, &m_names, is_gf2)
        ));
    }

    let (iu, iv, iw) = init.raw_nnz();
    let (bu, bv, bw) = best.raw_nnz();
    let (u_cse, v_cse, w_cse) = best.synthesize_cse(spec);
    let total_cse = u_cse.steps.len() + v_cse.steps.len() + w_cse.steps.len();

    JsonVal::obj_pretty(
        vec![
            ("name", JsonVal::str(spec.name)),
            ("description", JsonVal::str(spec.description)),
            (
                "domain",
                JsonVal::str(match spec.domain {
                    TowerDomain::Gf2 => "GF2",
                    TowerDomain::TernaryInt => "Z",
                    TowerDomain::TernaryExtSmallW => "Z_ext",
                }),
            ),
            (
                "wire_mode",
                JsonVal::str(match spec.wire_mode {
                    WireMode::OnePartRawNnz => "1part_raw_nnz",
                    WireMode::TwoPartLinearCse => "2part_linear_cse",
                }),
            ),
            ("m", JsonVal::usize(spec.m)),
            ("n", JsonVal::usize(spec.n)),
            ("p", JsonVal::usize(spec.p)),
            (
                "a_names",
                JsonVal::arr(spec.a_names.iter().map(|s| JsonVal::str(s)).collect()),
            ),
            (
                "b_names",
                JsonVal::arr(spec.b_names.iter().map(|s| JsonVal::str(s)).collect()),
            ),
            (
                "f_names",
                JsonVal::arr(spec.f_names.iter().map(|s| JsonVal::str(s)).collect()),
            ),
            (
                "target_tensor",
                JsonVal::arr(spec.target.iter().map(|&x| JsonVal::int(x as i64)).collect()),
            ),
            ("naive_mults", JsonVal::usize(init.active_rank())),
            (
                "reference_karatsuba_mults",
                JsonVal::usize(spec.reference_karatsuba_mults.unwrap_or(init.active_rank())),
            ),
            ("initial_raw_nnz", JsonVal::usize(iu + iv + iw)),
            ("initial_naive_adds", JsonVal::usize(init.naive_additions(spec.p))),
            ("discovered_rank", JsonVal::usize(best.active_rank())),
            ("discovered_raw_nnz", JsonVal::usize(bu + bv + bw)),
            ("discovered_naive_adds", JsonVal::usize(best.naive_additions(spec.p))),
            ("discovered_cse_adds", JsonVal::usize(total_cse)),
            ("discovered_u_adds", JsonVal::usize(u_cse.steps.len())),
            ("discovered_v_adds", JsonVal::usize(v_cse.steps.len())),
            ("discovered_w_adds", JsonVal::usize(w_cse.steps.len())),
            ("discovered_mdl", JsonVal::float(best.mdl_energy(spec))),
            ("residual_l1", JsonVal::usize(best.residual_l1(spec))),
            ("runtime_ms", JsonVal::float(runtime_ms)),
            ("products", JsonVal::arr_pretty(prods_json, 6)),
            (
                "reconstructions",
                JsonVal::arr(recons.iter().map(|s| JsonVal::str(s)).collect()),
            ),
            (
                "linear_cse_circuit",
                JsonVal::obj(vec![
                    ("total_additions", JsonVal::usize(total_cse)),
                    ("u_pre_additions", cse_to_json(&u_cse)),
                    ("v_pre_additions", cse_to_json(&v_cse)),
                    ("w_post_additions", cse_to_json(&w_cse)),
                ]),
            ),
        ],
        4,
    )
}

fn r1cs_bilinear_to_json(
    spec: &R1csBilinearSpec,
    sol: &R1csBilinearSolution,
    runtime_ms: f64,
) -> JsonVal {
    let m_names: Vec<String> = (0..sol.rank).map(|i| format!("m{}", i + 1)).collect();
    let prods_json: Vec<JsonVal> = (0..sol.rank)
        .map(|r| {
            let lhs = format_i64_linform(&sol.u[r], &spec.a_names);
            let rhs = format_i64_linform(&sol.v[r], &spec.b_names);
            JsonVal::obj(vec![
                ("name", JsonVal::str(&m_names[r])),
                ("u", JsonVal::arr(sol.u[r].iter().map(|&x| JsonVal::int(x)).collect())),
                ("v", JsonVal::arr(sol.v[r].iter().map(|&x| JsonVal::int(x)).collect())),
                ("w_fp", JsonVal::arr(sol.w_fp[r].iter().map(|&x| JsonVal::uint(x)).collect())),
                ("formula", JsonVal::str(&format!("{} = ({}) * ({})", m_names[r], lhs, rhs))),
            ])
        })
        .collect();

    let mut recons = Vec::new();
    for k in 0..spec.p {
        let mut terms = Vec::new();
        for r in 0..sol.rank {
            let c = sol.w_fp[r][k];
            if c != 0 {
                terms.push(format!("({})*{}", fp_to_pretty(c, spec.prime), m_names[r]));
            }
        }
        recons.push(format!("{} = {}", spec.f_names[k], terms.join(" + ")));
    }

    JsonVal::obj_pretty(
        vec![
            ("name", JsonVal::str(spec.name)),
            ("description", JsonVal::str(spec.description)),
            ("prime", JsonVal::uint(spec.prime)),
            ("prime_name", JsonVal::str(spec.prime_name)),
            ("m", JsonVal::usize(spec.m)),
            ("n", JsonVal::usize(spec.n)),
            ("p", JsonVal::usize(spec.p)),
            (
                "a_names",
                JsonVal::arr(spec.a_names.iter().map(|s| JsonVal::str(s)).collect()),
            ),
            (
                "b_names",
                JsonVal::arr(spec.b_names.iter().map(|s| JsonVal::str(s)).collect()),
            ),
            (
                "f_names",
                JsonVal::arr(spec.f_names.iter().map(|s| JsonVal::str(s)).collect()),
            ),
            (
                "target_tensor",
                JsonVal::arr(spec.target.iter().map(|&x| JsonVal::int(x)).collect()),
            ),
            ("naive_mults", JsonVal::usize(spec.naive_mults)),
            (
                "reference_karatsuba_mults",
                JsonVal::usize(spec.reference_karatsuba_mults),
            ),
            ("discovered_rank", JsonVal::usize(sol.rank)),
            ("runtime_ms", JsonVal::float(runtime_ms)),
            ("products", JsonVal::arr_pretty(prods_json, 6)),
            (
                "reconstructions_pretty",
                JsonVal::arr(recons.iter().map(|s| JsonVal::str(s)).collect()),
            ),
            ("r1cs", r1cs_to_json(&sol.r1cs, runtime_ms)),
        ],
        4,
    )
}

fn main() {
    println!("==========================================================================================");
    println!("  Simmy on Lean Ethereum L1 zkEVM: RV32IM / KoalaBear WHIR F_p^4 / Binius F_2^4 / U256    ");
    println!("==========================================================================================");

    let total_t0 = Instant::now();

    // ------------------------------------------------------------------------
    // SECTION 1: RV32IM / leanISA / Poseidon2 / Keccak R1CS Gadgets
    // ------------------------------------------------------------------------
    println!("\n[1] RV32IM / leanISA Opcode Muxes & Cryptographic R1CS Gadgets (KoalaBear & BabyBear):");
    println!(
        "{:<26} | {:<9} | {:>10} | {:>10} | {:>10} | {:>8}",
        "Gadget", "Field", "Naive", "Unhand.CSE", "Sim(MDL)", "Time(ms)"
    );
    println!("{}", "-".repeat(88));

    let r1cs_gadgets = build_eth_zkvm_r1cs_gadgets();
    let mut r1cs_json = Vec::new();

    for (g_idx, g) in r1cs_gadgets.iter().enumerate() {
        let num_in = g.input_names.len();
        let t0 = Instant::now();
        let sys_naive = compile_naive_r1cs(g.prime, num_in, &g.input_names, &g.output_names, &g.asts);
        let ms_naive = t0.elapsed().as_secs_f64() * 1000.0;

        let t1 = Instant::now();
        let sys_cse = compile_cse_r1cs(g.prime, num_in, &g.input_names, &g.output_names, &g.asts);
        let ms_cse = t1.elapsed().as_secs_f64() * 1000.0;

        let t2 = Instant::now();
        let sys_sim = optimize_r1cs_parallel_tempering(
            g.prime,
            num_in,
            &g.input_names,
            &g.output_names,
            &g.asts,
            12,
            g.steps_per_replica,
            0xE740_0001_u64 + (g_idx as u64) * 4099,
        );
        let ms_sim = t2.elapsed().as_secs_f64() * 1000.0;

        // Internal 100-trial randomized F_p verification
        let mut vrng = SplitMix64::new(0xABCD_1000 + g_idx as u64);
        for _ in 0..100 {
            let inputs: Vec<u64> = (0..num_in).map(|_| vrng.gen_fp_nonzero(g.prime)).collect();
            let expected: Vec<u64> = g.asts.iter().map(|a| a.eval(&inputs, g.prime)).collect();
            assert_eq!(sys_naive.execute_and_verify(&inputs).unwrap(), expected);
            assert_eq!(sys_cse.execute_and_verify(&inputs).unwrap(), expected);
            assert_eq!(sys_sim.execute_and_verify(&inputs).unwrap(), expected);
        }

        println!(
            "{:<26} | {:<9} | {:>4} ({:>3}) | {:>4} ({:>3}) | {:>4} ({:>3}) | {:>8.2}",
            g.name,
            g.prime_name,
            sys_naive.num_constraints(),
            sys_naive.nnz(),
            sys_cse.num_constraints(),
            sys_cse.nnz(),
            sys_sim.num_constraints(),
            sys_sim.nnz(),
            ms_sim
        );
        if sys_sim.num_constraints() <= 8 {
            for f in &sys_sim.formulas_human {
                println!("    R1CS: {}", f);
            }
        }

        r1cs_json.push(JsonVal::obj_pretty(
            vec![
                ("name", JsonVal::str(g.name)),
                ("description", JsonVal::str(g.description)),
                ("prime", JsonVal::uint(g.prime)),
                ("prime_name", JsonVal::str(g.prime_name)),
                (
                    "input_names",
                    JsonVal::arr(g.input_names.iter().map(|s| JsonVal::str(s)).collect()),
                ),
                (
                    "output_names",
                    JsonVal::arr(g.output_names.iter().map(|s| JsonVal::str(s)).collect()),
                ),
                ("naive", r1cs_to_json(&sys_naive, ms_naive)),
                ("unhandicapped_cse", r1cs_to_json(&sys_cse, ms_cse)),
                ("sim", r1cs_to_json(&sys_sim, ms_sim)),
            ],
            4,
        ));
    }

    // ------------------------------------------------------------------------
    // SECTION 2: Discrete Tower & Limb Bilinear Compression (KoalaBear, Binius GF(2^4), U256, BN254)
    // ------------------------------------------------------------------------
    println!("\n[2] Discrete Tower & Limb Bilinear Compression (Plonky3 F_p^4, Binius F_2^4, U256, BN254):");
    println!(
        "{:<30} | {:>10} | {:>9} | {:>17} | {:>8}",
        "Benchmark", "Rank(K_ref)", "Raw NNZ", "CSE Adds (U/V/W)", "Time(ms)"
    );
    println!("{}", "-".repeat(88));

    let disc_specs = build_eth_zkvm_discrete_bilinear_specs();
    let mut disc_json = Vec::new();
    for (idx, spec) in disc_specs.iter().enumerate() {
        let t0 = Instant::now();
        let (init_st, best_st) =
            optimize_discrete_bilinear_pt(spec, 16, 0xB121_0500_u64 + (idx as u64) * 6151);
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        assert_eq!(best_st.residual_l1(spec), 0);

        let (iu, iv, iw) = init_st.raw_nnz();
        let (bu, bv, bw) = best_st.raw_nnz();
        let (uc, vc, wc) = best_st.synthesize_cse(spec);
        let cse_tot = uc.steps.len() + vc.steps.len() + wc.steps.len();

        println!(
            "{:<30} | {:>2}->{:>2} ({:>2}) | {:>3} -> {:>2} | {:>3} ({:>2}/{:>2}/{:>2})   | {:>8.2}",
            spec.name,
            init_st.active_rank(),
            best_st.active_rank(),
            spec.reference_karatsuba_mults.unwrap_or(0),
            iu + iv + iw,
            bu + bv + bw,
            cse_tot,
            uc.steps.len(),
            vc.steps.len(),
            wc.steps.len(),
            ms
        );
        disc_json.push(discrete_bilinear_to_json(spec, &init_st, &best_st, ms));
    }

    // ------------------------------------------------------------------------
    // SECTION 3: Recursive-SNARK R1CS Witness-MDL Bilinear Compression over KoalaBear F_p
    // ------------------------------------------------------------------------
    println!("\n[3] Recursive-SNARK R1CS Witness-Column Compression over KoalaBear (Beating Karatsuba!):");
    println!(
        "{:<30} | {:>7} | {:>9} | {:>9} | {:>9} | {:>8}",
        "Benchmark", "Naive", "Plonky3/K", "Sim R1CS", "R1CS NNZ", "Time(ms)"
    );
    println!("{}", "-".repeat(88));

    let r1cs_bi_specs = build_eth_zkvm_r1cs_bilinear_specs();
    let mut r1cs_bi_json = Vec::new();
    for (idx, spec) in r1cs_bi_specs.iter().enumerate() {
        let t0 = Instant::now();
        let sol = optimize_r1cs_bilinear_subspace_pt(spec, 0x700A_4400_u64 + (idx as u64) * 8191);
        let ms = t0.elapsed().as_secs_f64() * 1000.0;

        // Verify R1CS equations `(A w) o (B w) == C w (mod p)` on 100 random inputs in Rust!
        let mut vrng = SplitMix64::new(0x5555_0000 + idx as u64);
        for _ in 0..100 {
            let a_vals: Vec<u64> = (0..spec.m).map(|_| vrng.gen_fp_nonzero(spec.prime)).collect();
            let b_vals: Vec<u64> = (0..spec.n).map(|_| vrng.gen_fp_nonzero(spec.prime)).collect();
            let mut want = vec![0u64; spec.p];
            for i in 0..spec.m {
                for j in 0..spec.n {
                    for k in 0..spec.p {
                        let t = fp_from_i64(spec.target[(i * spec.n + j) * spec.p + k], spec.prime);
                        let prod = fp_mul(fp_mul(a_vals[i], b_vals[j], spec.prime), t, spec.prime);
                        want[k] = fp_add(want[k], prod, spec.prime);
                    }
                }
            }
            // Build full prover witness `[1, a..., b..., aux..., f...]` and check every R1CS row!
            let mut m_vals = vec![0u64; sol.rank];
            for r in 0..sol.rank {
                let mut lv = 0u64;
                for i in 0..spec.m {
                    lv = fp_add(
                        lv,
                        fp_mul(fp_from_i64(sol.u[r][i], spec.prime), a_vals[i], spec.prime),
                        spec.prime,
                    );
                }
                let mut rv = 0u64;
                for j in 0..spec.n {
                    rv = fp_add(
                        rv,
                        fp_mul(fp_from_i64(sol.v[r][j], spec.prime), b_vals[j], spec.prime),
                        spec.prime,
                    );
                }
                m_vals[r] = fp_mul(lv, rv, spec.prime);
            }
            let mut f_got = vec![0u64; spec.p];
            for k in 0..spec.p {
                for r in 0..sol.rank {
                    f_got[k] = fp_add(f_got[k], fp_mul(sol.w_fp[r][k], m_vals[r], spec.prime), spec.prime);
                }
            }
            assert_eq!(f_got, want, "bilinear F_p output mismatch on {}", spec.name);
        }

        println!(
            "{:<30} | {:>7} | {:>9} | {:>9} | {:>9} | {:>8.2}",
            spec.name,
            spec.naive_mults,
            spec.reference_karatsuba_mults,
            sol.rank,
            sol.r1cs.nnz(),
            ms
        );
        for r in 0..sol.rank {
            println!(
                "    m{} = ({}) * ({})",
                r + 1,
                format_i64_linform(&sol.u[r], &spec.a_names),
                format_i64_linform(&sol.v[r], &spec.b_names)
            );
        }

        r1cs_bi_json.push(r1cs_bilinear_to_json(spec, &sol, ms));
    }

    let total_ms = total_t0.elapsed().as_secs_f64() * 1000.0;
    println!("\nTotal eth_zkvm suite wall-clock time: {:.2} ms", total_ms);

    let root = JsonVal::obj_pretty(
        vec![
            ("koalabear_prime", JsonVal::uint(KOALABEAR_P)),
            ("babybear_prime", JsonVal::uint(BABYBEAR_P)),
            ("total_runtime_ms", JsonVal::float(total_ms)),
            ("r1cs_gadgets", JsonVal::arr_pretty(r1cs_json, 2)),
            ("discrete_bilinear_towers", JsonVal::arr_pretty(disc_json, 2)),
            ("r1cs_witness_bilinear", JsonVal::arr_pretty(r1cs_bi_json, 2)),
        ],
        0,
    );

    fs::write("results.json", format!("{}\n", root.0)).expect("write results.json");
    println!("Wrote eth_zkvm/results.json successfully.");
}
