//! Main Experiment Runner for `verilog_bio_mcsp`:
//! Executes Domains A, B, and C, emits synthesizable `.v` RTL files in `verilog_out/`,
//! and writes structured `results.json` for independent verification & analysis.

mod benchmarks;
mod circuit;
mod greedy_cut;
mod mdl;
mod rng;
mod sim_engine;
mod tt;

use std::fs;
use std::path::Path;
use std::time::Instant;

use benchmarks::{
    analyze_grn_attractors, build_bitnet_mac_benchmark, build_gf16_sbox_benchmark,
    build_maj5_benchmark, build_mod3_6bit_benchmark, build_parity6_demorgan_benchmark,
    build_popcount5_benchmark, domain_a_benchmarks,
};
use greedy_cut::{greedy_cut_rewrite, greedy_cut_rewrite_with_mode, CutLibrary};
use mdl::{MdlObjective, SynthesisBasis};
use sim_engine::{run_sim_synthesis, SimSynthConfig};

fn main() {
    let t_start = Instant::now();
    let out_dir = Path::new("verilog_out");
    fs::create_dir_all(out_dir).expect("Failed to create verilog_out/");

    println!("==========================================================================");
    println!("  Sim Boolean / RTL / Living-DNA / MCSP Circuit Synthesis Benchmark Suite ");
    println!("==========================================================================");

    // Precompute exact k=3 subcircuit libraries across bases
    let t_lib = Instant::now();
    let lib_cello = CutLibrary::build(MdlObjective::cello_nor());
    let lib_area = CutLibrary::build(MdlObjective::digital_area(false));
    let lib_area_mux = CutLibrary::build(MdlObjective::digital_area(true));
    let lib_crypto = CutLibrary::build(MdlObjective::crypto_mc());
    let lib_dm_dag = CutLibrary::build(MdlObjective::demorgan_dag());
    let lib_dm_form = CutLibrary::build(MdlObjective::demorgan_formula());
    let lib_area_form = CutLibrary::build(MdlObjective::single_part_formula(
        SynthesisBasis::DigitalArea,
    ));
    let lib_crypto_form =
        CutLibrary::build(MdlObjective::single_part_formula(SynthesisBasis::CryptoMC));
    println!(
        "[Init] Built 8 exact k=3 CutLibraries (256 truth tables each) in {:.1} ms\n",
        t_lib.elapsed().as_secs_f64() * 1000.0
    );

    let mut domain_a_json = Vec::new();
    let mut domain_b_json = Vec::new();
    let mut domain_c_json = Vec::new();

    // =========================================================================
    // DOMAIN A: Synthetic Biology — Cello `{NOR2, NOT}` + Boolean GRN Compression
    // =========================================================================
    println!("--- DOMAIN A: Living E. coli Cello {{NOR2, NOT}} Genetic Circuits ---");
    for (idx, bench) in domain_a_benchmarks().into_iter().enumerate() {
        let orig = &bench.initial_net;
        let greedy_strash = greedy_cut_rewrite_with_mode(orig, &lib_cello, &bench.target_tts, false);
        let greedy = greedy_cut_rewrite(orig, &lib_cello, &bench.target_tts);
        let cfg = SimSynthConfig {
            replicas: 8,
            t_min: 0.06,
            t_max: 4.5,
            steps: 3600,
            swap_interval: 20,
            seed: 1000 + (idx as u64) * 137,
        };
        let sim_res = run_sim_synthesis(orig, &lib_cello, &bench.target_tts, &cfg);
        let sim = &sim_res.best_net;

        // Assert strict {NOR2, NOT} compliance & 100% LEC
        for (tag, c) in [
            ("orig", orig),
            ("greedy_strash", &greedy_strash),
            ("greedy_fraig", &greedy),
            ("sim", sim),
        ] {
            assert!(c.verify_lec(&bench.target_tts), "LEC failed on {} {}", bench.id, tag);
            let cm = c.metrics();
            assert_eq!(
                cm.and_count + cm.or_count + cm.xor_count + cm.mux_count,
                0,
                "Illegal non-NOR/NOT gate in Cello circuit {} {}",
                bench.id,
                tag
            );
        }

        let mo = orig.metrics();
        let mgs = greedy_strash.metrics();
        let mg = greedy.metrics();
        let ms = sim.metrics();

        let grn_extra_json = if bench.id == "grn_lac_cellcycle" {
            let attr_orig = analyze_grn_attractors(orig);
            let attr_greedy = analyze_grn_attractors(&greedy);
            let attr_sim = analyze_grn_attractors(sim);
            assert_eq!(
                attr_orig, attr_sim,
                "GRN attractors changed after Sim compression!"
            );
            assert_eq!(
                attr_orig, attr_greedy,
                "GRN attractors changed after Greedy compression!"
            );
            let fp_strs: Vec<String> = attr_sim
                .fixed_points
                .iter()
                .map(|&(st, basin)| format!("{{\"state\": {}, \"bits\": \"{:06b}\", \"basin\": {}}}", st, st, basin))
                .collect();
            let cyc_strs: Vec<String> = attr_sim
                .limit_cycles
                .iter()
                .map(|(cyc, basin)| format!("{{\"cycle\": {:?}, \"basin\": {}}}", cyc, basin))
                .collect();
            println!(
                "  [GRN Attractors] 100% preserved across {} states: {} fixed points {:?}, {} limit cycles",
                attr_sim.num_states,
                attr_sim.fixed_points.len(),
                attr_sim.fixed_points,
                attr_sim.limit_cycles.len()
            );
            format!(
                ",\n      \"grn_attractors\": {{\"num_states\": {}, \"fixed_points\": [{}], \"limit_cycles\": [{}], \"exact_match\": true}}",
                attr_sim.num_states,
                fp_strs.join(", "),
                cyc_strs.join(", ")
            )
        } else {
            String::new()
        };

        let (ld, lfd, lsp) = MdlObjective::cello_nor().rissanen_bit_breakdown(sim);
        println!(
            "  {:24} | Repressors: Orig {:2} -> Greedy(strash) {:2} -> Greedy+FRAIG {:2} -> Sim {:2} (NOR2={}, NOT={}, depth={}, shared={}) | Viable(<=12): Greedy+FRAIG={} Sim={}",
            bench.id,
            mo.total_gates,
            mgs.total_gates,
            mg.total_gates,
            ms.total_gates,
            ms.nor_count,
            ms.not_count,
            ms.depth,
            ms.shared_wires,
            if mg.total_gates <= 12 { "YES" } else { "NO " },
            if ms.total_gates <= 12 { "YES" } else { "NO " }
        );

        domain_a_json.push(format!(
            "    {{\n\
               \"id\": \"{}\",\n\
               \"description\": \"{}\",\n\
               \"ecoli_viable_orig\": {},\n\
               \"ecoli_viable_greedy_strash\": {},\n\
               \"ecoli_viable_greedy\": {},\n\
               \"ecoli_viable_sim\": {},\n\
               \"rissanen_bits\": {{\"L_D\": {:.2}, \"L_F_given_D\": {:.2}, \"L_two_part\": {:.2}, \"L_single_part\": {:.2}}},\n\
               \"sim_stats\": {{\"accepted\": {}, \"uphill\": {}, \"swaps\": {}}},\n\
               \"orig\": {},\n\
               \"greedy_strash\": {},\n\
               \"greedy\": {},\n\
               \"sim\": {}{}\n\
             }}",
            bench.id,
            bench.description,
            mo.total_gates <= 12,
            mgs.total_gates <= 12,
            mg.total_gates <= 12,
            ms.total_gates <= 12,
            ld,
            lfd,
            ld + lfd,
            lsp,
            sim_res.accepted_moves,
            sim_res.uphill_accepted,
            sim_res.replica_swaps,
            orig.to_json(),
            greedy_strash.to_json(),
            greedy.to_json(),
            sim.to_json(),
            grn_extra_json
        ));
    }

    // =========================================================================
    // DOMAIN B: Digital Chip Design — Synthesizable Verilog `.v` RTL
    // =========================================================================
    println!("\n--- DOMAIN B: Digital Chip Design (Verilog .v Area-MDL & Crypto-MC) ---");
    let b_sbox_area = build_gf16_sbox_benchmark();
    let b_sbox_mc = build_gf16_sbox_benchmark();
    let b_maj5 = build_maj5_benchmark();
    let b_pop5 = build_popcount5_benchmark();
    let b_mod3 = build_mod3_6bit_benchmark();
    let b_bitnet = build_bitnet_mac_benchmark();

    struct DomainBJob<'a> {
        tag: &'a str,
        mode_label: &'a str,
        spec: benchmarks::BenchmarkSpec,
        lib: &'a CutLibrary,
        steps: usize,
        t_max: f64,
        seed: u64,
    }

    let jobs_b = vec![
        DomainBJob {
            tag: "gf16_sbox_area",
            mode_label: "Area-MDL ({AND,OR,XOR,NOT})",
            spec: b_sbox_area,
            lib: &lib_area,
            steps: 4000,
            t_max: 5.5,
            seed: 2101,
        },
        DomainBJob {
            tag: "gf16_sbox_crypto_mc",
            mode_label: "Crypto-MC (AND=10, XOR/NOT=1)",
            spec: b_sbox_mc,
            lib: &lib_crypto,
            steps: 3200,
            t_max: 12.0,
            seed: 2202,
        },
        DomainBJob {
            tag: "maj5",
            mode_label: "Area-MDL ({AND,OR,XOR,NOT})",
            spec: b_maj5,
            lib: &lib_area,
            steps: 5600,
            t_max: 5.5,
            seed: 3257,
        },
        DomainBJob {
            tag: "popcount5",
            mode_label: "Area-MDL ({AND,OR,XOR,NOT})",
            spec: b_pop5,
            lib: &lib_area,
            steps: 4800,
            t_max: 5.5,
            seed: 2404,
        },
        DomainBJob {
            tag: "mod3_6bit",
            mode_label: "Area-MDL ({AND,OR,XOR,NOT})",
            spec: b_mod3,
            lib: &lib_area,
            steps: 5200,
            t_max: 6.0,
            seed: 2505,
        },
        DomainBJob {
            tag: "bitnet_mac_slice",
            mode_label: "Area-MDL ({AND,OR,XOR,NOT,MUX})",
            spec: b_bitnet,
            lib: &lib_area_mux,
            steps: 5200,
            t_max: 6.0,
            seed: 2606,
        },
    ];

    for job in jobs_b {
        let orig = &job.spec.initial_net;
        let greedy_strash =
            greedy_cut_rewrite_with_mode(orig, job.lib, &job.spec.target_tts, false);
        let greedy = greedy_cut_rewrite(orig, job.lib, &job.spec.target_tts);
        let cfg = SimSynthConfig {
            replicas: 8,
            t_min: 0.08,
            t_max: job.t_max,
            steps: job.steps,
            swap_interval: 20,
            seed: job.seed,
        };
        let sim_res = run_sim_synthesis(orig, job.lib, &job.spec.target_tts, &cfg);
        let sim = &sim_res.best_net;

        // Write `orig_<tag>.v`, `greedy_<tag>.v` (now full Greedy + FRAIG!), `sim_<tag>.v`
        let f_orig = format!("verilog_out/orig_{}.v", job.tag);
        let f_greedy = format!("verilog_out/greedy_{}.v", job.tag);
        let f_sim = format!("verilog_out/sim_{}.v", job.tag);

        fs::write(&f_orig, orig.to_verilog(&format!("orig_{}", job.tag))).unwrap();
        fs::write(&f_greedy, greedy.to_verilog(&format!("greedy_{}", job.tag))).unwrap();
        fs::write(&f_sim, sim.to_verilog(&format!("sim_{}", job.tag))).unwrap();

        let mo = orig.metrics();
        let mgs = greedy_strash.metrics();
        let mg = greedy.metrics();
        let ms = sim.metrics();
        let (ld, lfd, lsp) = job.lib.objective.rissanen_bit_breakdown(sim);

        println!(
            "  {:20} [{}] | 2-in: {:3} -> strash {:2} -> FRAIG {:2} -> Sim {:2} | Total: {:3} -> {:2} -> {:2} -> {:2} | AND: {:2} -> {:2} -> {:2} -> {:2} | XOR: {:2} | d={} sh={}",
            job.tag,
            job.mode_label,
            mo.two_input_equiv_gates,
            mgs.two_input_equiv_gates,
            mg.two_input_equiv_gates,
            ms.two_input_equiv_gates,
            mo.total_gates,
            mgs.total_gates,
            mg.total_gates,
            ms.total_gates,
            mo.and_count,
            mgs.and_count,
            mg.and_count,
            ms.and_count,
            ms.xor_count,
            ms.depth,
            ms.shared_wires
        );

        domain_b_json.push(format!(
            "    {{\n\
               \"id\": \"{}\",\n\
               \"mode\": \"{}\",\n\
               \"description\": \"{}\",\n\
               \"verilog_files\": {{\"orig\": \"{}\", \"greedy\": \"{}\", \"sim\": \"{}\"}},\n\
               \"rissanen_bits\": {{\"L_D\": {:.2}, \"L_F_given_D\": {:.2}, \"L_two_part\": {:.2}, \"L_single_part\": {:.2}}},\n\
               \"sim_stats\": {{\"accepted\": {}, \"uphill\": {}, \"swaps\": {}}},\n\
               \"orig\": {},\n\
               \"greedy_strash\": {},\n\
               \"greedy\": {},\n\
               \"sim\": {}\n\
             }}",
            job.tag,
            job.mode_label,
            job.spec.description,
            f_orig,
            f_greedy,
            f_sim,
            ld,
            lfd,
            ld + lfd,
            lsp,
            sim_res.accepted_moves,
            sim_res.uphill_accepted,
            sim_res.replica_swaps,
            orig.to_json(),
            greedy_strash.to_json(),
            greedy.to_json(),
            sim.to_json()
        ));
    }

    // =========================================================================
    // DOMAIN C: Computational Complexity (`MCSP` Formula `NC^1` vs. DAG `P/poly`)
    // =========================================================================
    println!("\n--- DOMAIN C: MCSP Complexity Separation (Single-Part Formula NC^1 vs. Two-Part DAG P/poly) ---");
    struct DomainCJob<'a> {
        tag: &'a str,
        spec: benchmarks::BenchmarkSpec,
        lib_formula: &'a CutLibrary,
        lib_dag: &'a CutLibrary,
        steps: usize,
        seed: u64,
    }

    let jobs_c = vec![
        DomainCJob {
            tag: "mcsp_parity6_demorgan",
            spec: build_parity6_demorgan_benchmark(),
            lib_formula: &lib_dm_form,
            lib_dag: &lib_dm_dag,
            steps: 4800,
            seed: 3101,
        },
        DomainCJob {
            tag: "mcsp_maj5",
            spec: build_maj5_benchmark(),
            lib_formula: &lib_area_form,
            lib_dag: &lib_area,
            steps: 4400,
            seed: 3202,
        },
        DomainCJob {
            tag: "mcsp_gf16_sbox",
            spec: build_gf16_sbox_benchmark(),
            lib_formula: &lib_crypto_form,
            lib_dag: &lib_crypto,
            steps: 4400,
            seed: 3303,
        },
    ];

    for job in jobs_c {
        let orig_tree = job.spec.initial_net.unroll_to_tree_formula();
        assert!(orig_tree.verify_lec(&job.spec.target_tts));

        let cfg_form = SimSynthConfig {
            replicas: 8,
            t_min: 0.08,
            t_max: 6.5,
            steps: job.steps,
            swap_interval: 20,
            seed: job.seed,
        };
        let res_form = run_sim_synthesis(&orig_tree, job.lib_formula, &job.spec.target_tts, &cfg_form);
        let sim_formula = &res_form.best_net;

        let cfg_dag = SimSynthConfig {
            replicas: 8,
            t_min: 0.08,
            t_max: if matches!(job.lib_dag.objective.basis, SynthesisBasis::CryptoMC) {
                12.0
            } else {
                6.0
            },
            steps: job.steps,
            swap_interval: 20,
            seed: job.seed + 55,
        };
        let res_dag =
            run_sim_synthesis(&job.spec.initial_net, job.lib_dag, &job.spec.target_tts, &cfg_dag);
        let sim_dag = &res_dag.best_net;

        let mf_orig = orig_tree.metrics();
        let mf = sim_formula.metrics();
        let md = sim_dag.metrics();
        assert!(
            mf.max_internal_fanout <= 1,
            "Single-Part Formula violated fanout == 1 on {} (got {})!",
            job.tag,
            mf.max_internal_fanout
        );

        let khrapchenko = if job.spec.target_tts.len() == 1 {
            job.spec.target_tts[0].khrapchenko_bound()
        } else {
            0.0
        };
        if job.tag == "mcsp_parity6_demorgan" {
            assert!(
                (mf.formula_leaves as f64) >= khrapchenko - 1e-9,
                "Impossible violation of Khrapchenko's theorem!"
            );
        }

        let f_orig_v = format!("verilog_out/orig_{}.v", job.tag);
        let f_form_v = format!("verilog_out/sim_formula_{}.v", job.tag);
        let f_dag_v = format!("verilog_out/sim_dag_{}.v", job.tag);
        fs::write(&f_orig_v, orig_tree.to_verilog(&format!("orig_{}", job.tag))).unwrap();
        fs::write(
            &f_form_v,
            sim_formula.to_verilog(&format!("sim_formula_{}", job.tag)),
        )
        .unwrap();
        fs::write(&f_dag_v, sim_dag.to_verilog(&format!("sim_dag_{}", job.tag))).unwrap();

        println!(
            "  {:22} | OrigLeaves={:3} | Formula(fanout=1): Leaves={:2}, BinGates={:2}, TotalOps={:2} (Khrapchenko>={:.0}) | Two-Part DAG: BinGates={:2}, Total={:2}, Shared={:2}",
            job.tag,
            mf_orig.formula_leaves,
            mf.formula_leaves,
            mf.binary_gates,
            mf.total_gates,
            khrapchenko,
            md.binary_gates,
            md.total_gates,
            md.shared_wires
        );

        domain_c_json.push(format!(
            "    {{\n\
               \"id\": \"{}\",\n\
               \"description\": \"{}\",\n\
               \"khrapchenko_lower_bound_leaves\": {:.2},\n\
               \"verilog_files\": {{\"orig\": \"{}\", \"sim_formula\": \"{}\", \"sim_dag\": \"{}\"}},\n\
               \"orig_formula\": {},\n\
               \"sim_single_part_formula\": {},\n\
               \"sim_two_part_dag\": {}\n\
             }}",
            job.tag,
            job.spec.description,
            khrapchenko,
            f_orig_v,
            f_form_v,
            f_dag_v,
            orig_tree.to_json(),
            sim_formula.to_json(),
            sim_dag.to_json()
        ));
    }

    let elapsed_s = t_start.elapsed().as_secs_f64();
    let full_json = format!(
        "{{\n\
           \"engine\": \"Sim Boolean/RTL/Bio-DNA/MCSP Synthesis Engine (R=8 Coupled Parallel Tempering + Rissanen Two-Part MDL)\",\n\
           \"runtime_seconds\": {:.3},\n\
           \"domain_a_cello_dna\": [\n{}\n  ],\n\
           \"domain_b_verilog_rtl\": [\n{}\n  ],\n\
           \"domain_c_mcsp_complexity\": [\n{}\n  ]\n\
         }}\n",
        elapsed_s,
        domain_a_json.join(",\n"),
        domain_b_json.join(",\n"),
        domain_c_json.join(",\n")
    );
    fs::write("results.json", full_json).expect("Failed to write results.json");

    println!(
        "\n[Done] Wrote results.json & {} Verilog (.v) files in {:.2}s!",
        27, elapsed_s
    );
}
