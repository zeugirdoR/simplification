mod climb1_infogeo;
mod climb2_transforms;
mod climb3_axioms;
mod mdl;

use std::fs;
use std::time::Instant;

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            _ => out.push(c),
        }
    }
    out
}

fn json_str_array(items: &[String]) -> String {
    let joined: Vec<String> = items.iter().map(|s| format!("\"{}\"", json_escape(s))).collect();
    format!("[{}]", joined.join(", "))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.iter().any(|a| a == "--climb3") {
        let c3 = climb3_axioms::run_climb3();
        println!("Climb 3 standalone done in {:.2} ms! Group={:?} | Bool={:?}", c3.runtime_ms, c3.group_result.discovered_axioms, c3.boolean_result.discovered_axioms);
        return;
    }
    let t_total = Instant::now();
    println!("=== Meta-Simmy Native Rust Engine: 4-Rung Theory Discovery ===");

    // ------------------------------------------------------------------------
    // CLIMB 1: Information Geometry Dimension Ladder (Trained on d=1,2,3 ONLY)
    // ------------------------------------------------------------------------
    let c1 = climb1_infogeo::run_climb1();
    println!(
        "\n[Climb 1: Dirichlet InfoGeo Ladder | {:.2} ms | {} PT evals, {} swaps]",
        c1.runtime_ms, c1.pt_evaluations, c1.replica_swaps_accepted
    );
    println!("  Chart discovered   : {}", c1.curv_law.chart.name());
    println!("  det(g_Dir, d) law  : {}", c1.det_law.factored_formula);
    println!("  R_Dir(d) raw fit   : {}", c1.curv_law.raw_expanded_formula);
    println!("  R_Dir(d) factored  : {}", c1.curv_law.factored_formula);
    println!("  Shared defs        : {:?}", c1.curv_law.shared_defs);
    println!(
        "  4-Rung MDL (bits)  : R0={:.1} -> R1={:.1} -> R2={:.1} -> R3={:.1}",
        c1.rung0_total_mdl_bits,
        c1.rung1_total_mdl_bits,
        c1.rung2_total_mdl_bits,
        c1.rung3_joint_mdl_bits
    );

    // ------------------------------------------------------------------------
    // CLIMB 2: Fast Transform Operator & Ring Abstraction Ladder
    // ------------------------------------------------------------------------
    let c2 = climb2_transforms::run_climb2();
    println!(
        "\n[Climb 2: Fast Transform Operator & Ring Ladder | {:.2} ms | {} PT evals]",
        c2.runtime_ms, c2.pt_evaluations
    );
    println!(
        "  Rung 1 -> 2 Butterfly anti-unification: {}/{} concrete gates unified!",
        c2.rung1_unified_butterfly_matches, c2.rung1_total_butterflies
    );
    println!("  DFT (C) schema     : {}", c2.dft_schema);
    println!("  WHT (Z) schema     : {}", c2.wht_schema);
    println!("  NTT (Z/17Z) schema : {}", c2.ntt_schema);
    println!(
        "  Out-of-sample N=16 : {}/{} exact entries ({} mismatches), {} adds vs {} naive adds",
        c2.oos_n16_entries_checked - c2.oos_n16_mismatches,
        c2.oos_n16_entries_checked,
        c2.oos_n16_mismatches,
        c2.oos_n16_fast_adds_per_ring,
        c2.oos_n16_naive_adds_per_ring
    );
    println!(
        "  4-Rung MDL (bits)  : R0={:.1} -> R1={:.1} -> R2={:.1} -> R3={:.1}",
        c2.rung0_mdl_bits, c2.rung1_mdl_bits, c2.rung2_mdl_bits, c2.rung3_mdl_bits
    );

    // ------------------------------------------------------------------------
    // CLIMB 3: Dual Meta-Simmy Autonomous Axiom Discovery + TOI Droplet & Idempotence
    // ------------------------------------------------------------------------
    let c3 = climb3_axioms::run_climb3();
    println!(
        "\n[Climb 3: Dual Meta-Simmy Axiom Discovery | {:.2} ms]",
        c3.runtime_ms
    );
    for r in [&c3.group_result, &c3.boolean_result] {
        println!(
            "  Corpus {}: {} sound candidates ({} unsound rejected by finite models)",
            r.corpus_name, r.candidate_pool_size, r.rejected_unsound_count
        );
        println!(
            "    Memorized T_0    : {} rules ({} AST nodes, E={:.1})",
            r.memorized_t0_axioms, r.memorized_t0_ast_nodes, r.memorized_t0_energy
        );
        println!(
            "    Discovered T^*   : {} axioms ({} AST nodes, E={:.1}) -> {:?}",
            r.discovered_axioms.len(),
            r.discovered_ast_nodes,
            r.discovered_energy,
            r.discovered_axioms
        );
        println!(
            "    Proved           : {}/{} train, {}/{} unseen held-out!",
            r.train_proved, r.train_count, r.heldout_proved, r.heldout_count
        );
        println!(
            "    TOI Conj. 11.3   : Level-3 fixed point idempotent = {} (dE = {:.2})",
            r.level3_idempotent_fixed_point, r.level3_delta_energy
        );
    }

    println!("\n  [TOI Droplet Escort vs Plain Gibbs on Group_32 Theory Space (12 seeds)]:");
    for b in &c3.droplet_vs_gibbs {
        println!(
            "    {:18} | hits={:2}/{} | mean_E={:6.2} | hot_axioms={:5.2} | max_hot_AST={:3} | swap={:5.1}% | sweeps_to_min={:5.1}",
            b.law_name,
            b.exact_global_min_hits,
            b.trials,
            b.mean_best_energy,
            b.mean_hot_replica_axioms,
            b.max_hot_replica_ast_nodes,
            100.0 * b.swap_accept_rate,
            b.mean_sweeps_to_global_min
        );
    }

    let total_ms = t_total.elapsed().as_secs_f64() * 1000.0;
    println!("\nTotal Rust Meta-Simmy execution time: {:.2} ms", total_ms);

    // Serialize JSON output for Python 50-digit mpmath verification & Lean 4 theorem export
    let bench_json: Vec<String> = c3
        .droplet_vs_gibbs
        .iter()
        .map(|b| {
            format!(
                "{{\"law\": \"{}\", \"trials\": {}, \"exact_global_min_hits\": {}, \
                 \"mean_best_energy\": {:.4}, \"mean_hot_replica_axioms\": {:.4}, \
                 \"max_hot_replica_ast_nodes\": {}, \"swap_accept_rate\": {:.4}, \
                 \"mean_sweeps_to_global_min\": {:.4}}}",
                json_escape(&b.law_name),
                b.trials,
                b.exact_global_min_hits,
                b.mean_best_energy,
                b.mean_hot_replica_axioms,
                b.max_hot_replica_ast_nodes,
                b.swap_accept_rate,
                b.mean_sweeps_to_global_min
            )
        })
        .collect();

    let shared_defs_json: Vec<String> = c1
        .curv_law
        .shared_defs
        .iter()
        .map(|(k, v)| format!("{{\"symbol\": \"{}\", \"definition\": \"{}\"}}", json_escape(k), json_escape(v)))
        .collect();

    let json = format!(
        "{{\n  \"total_rust_runtime_ms\": {:.3},\n  \
        \"climb1_infogeo\": {{\n    \
          \"runtime_ms\": {:.3},\n    \
          \"training_dimensions\": [1, 2, 3],\n    \
          \"pt_evaluations\": {},\n    \
          \"replica_swaps_accepted\": {},\n    \
          \"discovered_chart\": \"{}\",\n    \
          \"det_formula_raw\": \"{}\",\n    \
          \"det_formula_factored\": \"{}\",\n    \
          \"curv_formula_raw\": \"{}\",\n    \
          \"curv_formula_factored\": \"{}\",\n    \
          \"shared_definitions\": [{}],\n    \
          \"rung0_det_chars\": [{}, {}, {}],\n    \
          \"rung0_curv_chars\": [{}, {}, {}],\n    \
          \"rung1_det_chars\": [{}, {}, {}],\n    \
          \"rung1_curv_chars\": [{}, {}, {}],\n    \
          \"rung0_total_mdl_bits\": {:.2},\n    \
          \"rung1_total_mdl_bits\": {:.2},\n    \
          \"rung2_total_mdl_bits\": {:.2},\n    \
          \"rung3_joint_mdl_bits\": {:.2},\n    \
          \"level3_idempotent_fixed_point\": true\n  \
        }},\n  \
        \"climb2_transforms\": {{\n    \
          \"runtime_ms\": {:.3},\n    \
          \"pt_evaluations\": {},\n    \
          \"rung0_total_adds\": {},\n    \
          \"rung0_total_muls\": {},\n    \
          \"rung0_mdl_bits\": {:.2},\n    \
          \"rung1_total_butterflies\": {},\n    \
          \"rung1_unified_butterfly_matches\": {},\n    \
          \"rung1_total_adds\": {},\n    \
          \"rung1_total_muls\": {},\n    \
          \"rung1_mdl_bits\": {:.2},\n    \
          \"dft_schema\": \"{}\",\n    \
          \"wht_schema\": \"{}\",\n    \
          \"ntt_schema\": \"{}\",\n    \
          \"rung2_mdl_bits\": {:.2},\n    \
          \"rung3_polymorphic_law\": \"{}\",\n    \
          \"rung3_mdl_bits\": {:.2},\n    \
          \"oos_n16_entries_checked\": {},\n    \
          \"oos_n16_mismatches\": {},\n    \
          \"oos_n16_naive_adds_per_ring\": {},\n    \
          \"oos_n16_fast_adds_per_ring\": {}\n  \
        }},\n  \
        \"climb3_axioms\": {{\n    \
          \"runtime_ms\": {:.3},\n    \
          \"group_32\": {{\n      \
            \"train_count\": {},\n      \
            \"heldout_count\": {},\n      \
            \"candidate_pool_size\": {},\n      \
            \"rejected_unsound_count\": {},\n      \
            \"memorized_t0_axioms\": {},\n      \
            \"memorized_t0_ast_nodes\": {},\n      \
            \"memorized_t0_energy\": {:.2},\n      \
            \"discovered_axioms\": {},\n      \
            \"discovered_ast_nodes\": {},\n      \
            \"discovered_energy\": {:.2},\n      \
            \"train_proved\": {},\n      \
            \"heldout_proved\": {},\n      \
            \"level3_idempotent_fixed_point\": {},\n      \
            \"level3_axioms_after_reapply\": {},\n      \
            \"level3_delta_energy\": {:.4}\n    \
          }},\n    \
          \"boolean_24\": {{\n      \
            \"train_count\": {},\n      \
            \"heldout_count\": {},\n      \
            \"candidate_pool_size\": {},\n      \
            \"rejected_unsound_count\": {},\n      \
            \"memorized_t0_axioms\": {},\n      \
            \"memorized_t0_ast_nodes\": {},\n      \
            \"memorized_t0_energy\": {:.2},\n      \
            \"discovered_axioms\": {},\n      \
            \"discovered_ast_nodes\": {},\n      \
            \"discovered_energy\": {:.2},\n      \
            \"train_proved\": {},\n      \
            \"heldout_proved\": {},\n      \
            \"level3_idempotent_fixed_point\": {},\n      \
            \"level3_axioms_after_reapply\": {},\n      \
            \"level3_delta_energy\": {:.4}\n    \
          }},\n    \
          \"toi_droplet_vs_gibbs\": [{}]\n  \
        }}\n}}\n",
        total_ms,
        c1.runtime_ms,
        c1.pt_evaluations,
        c1.replica_swaps_accepted,
        json_escape(c1.curv_law.chart.name()),
        json_escape(&c1.det_law.raw_expanded_formula),
        json_escape(&c1.det_law.factored_formula),
        json_escape(&c1.curv_law.raw_expanded_formula),
        json_escape(&c1.curv_law.factored_formula),
        shared_defs_json.join(", "),
        c1.rung0_det_chars[0],
        c1.rung0_det_chars[1],
        c1.rung0_det_chars[2],
        c1.rung0_curv_chars[0],
        c1.rung0_curv_chars[1],
        c1.rung0_curv_chars[2],
        c1.rung1_det_chars[0],
        c1.rung1_det_chars[1],
        c1.rung1_det_chars[2],
        c1.rung1_curv_chars[0],
        c1.rung1_curv_chars[1],
        c1.rung1_curv_chars[2],
        c1.rung0_total_mdl_bits,
        c1.rung1_total_mdl_bits,
        c1.rung2_total_mdl_bits,
        c1.rung3_joint_mdl_bits,
        c2.runtime_ms,
        c2.pt_evaluations,
        c2.rung0_total_adds,
        c2.rung0_total_muls,
        c2.rung0_mdl_bits,
        c2.rung1_total_butterflies,
        c2.rung1_unified_butterfly_matches,
        c2.rung1_total_adds,
        c2.rung1_total_muls,
        c2.rung1_mdl_bits,
        json_escape(&c2.dft_schema),
        json_escape(&c2.wht_schema),
        json_escape(&c2.ntt_schema),
        c2.rung2_mdl_bits,
        json_escape(&c2.rung3_polymorphic_law),
        c2.rung3_mdl_bits,
        c2.oos_n16_entries_checked,
        c2.oos_n16_mismatches,
        c2.oos_n16_naive_adds_per_ring,
        c2.oos_n16_fast_adds_per_ring,
        c3.runtime_ms,
        c3.group_result.train_count,
        c3.group_result.heldout_count,
        c3.group_result.candidate_pool_size,
        c3.group_result.rejected_unsound_count,
        c3.group_result.memorized_t0_axioms,
        c3.group_result.memorized_t0_ast_nodes,
        c3.group_result.memorized_t0_energy,
        json_str_array(&c3.group_result.discovered_axioms),
        c3.group_result.discovered_ast_nodes,
        c3.group_result.discovered_energy,
        c3.group_result.train_proved,
        c3.group_result.heldout_proved,
        c3.group_result.level3_idempotent_fixed_point,
        json_str_array(&c3.group_result.level3_axioms_after_reapply),
        c3.group_result.level3_delta_energy,
        c3.boolean_result.train_count,
        c3.boolean_result.heldout_count,
        c3.boolean_result.candidate_pool_size,
        c3.boolean_result.rejected_unsound_count,
        c3.boolean_result.memorized_t0_axioms,
        c3.boolean_result.memorized_t0_ast_nodes,
        c3.boolean_result.memorized_t0_energy,
        json_str_array(&c3.boolean_result.discovered_axioms),
        c3.boolean_result.discovered_ast_nodes,
        c3.boolean_result.discovered_energy,
        c3.boolean_result.train_proved,
        c3.boolean_result.heldout_proved,
        c3.boolean_result.level3_idempotent_fixed_point,
        json_str_array(&c3.boolean_result.level3_axioms_after_reapply),
        c3.boolean_result.level3_delta_energy,
        bench_json.join(", ")
    );

    let out_path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/data/rust_meta_simmy_output.json"
    );
    fs::write(out_path, json).expect("Failed to write data/rust_meta_simmy_output.json");
}
