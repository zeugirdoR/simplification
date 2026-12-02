use sim_lean::run_bitnet_lean_experiment;

#[test]
fn test_bitnet_lean_kernel_compression_orders_of_magnitude() {
    let rep = run_bitnet_lean_experiment();
    println!(
        "[Lean BitNet Report] verified={} | train_loss: {:.4} -> {:.4} ({} samples) | raw: {} nodes, {:.1} MDL | unguided(75): {} lines, {:.1} MDL | bitnet(75): {} lines, {:.1} MDL | full+lemmas({}): {} nodes, {:.1} MDL",
        rep.all_kernel_verified,
        rep.train_loss_start,
        rep.train_loss_end,
        rep.train_samples,
        rep.raw_total_nodes,
        rep.raw_total_mdl,
        rep.unguided_budget_lines,
        rep.unguided_budget_mdl,
        rep.bitnet_budget_lines,
        rep.bitnet_budget_mdl,
        rep.extracted_lemmas_count,
        rep.bitnet_full_plus_lemmas_nodes,
        rep.bitnet_full_plus_lemmas_mdl,
    );
    assert!(rep.all_kernel_verified, "Every simplified proof and extracted lemma must pass LeanKernel!");
    assert!(rep.train_loss_end < 0.25, "BitNet STE training must converge cleanly");
    assert!(
        rep.bitnet_budget_mdl < rep.unguided_budget_mdl * 0.68,
        "BitNet b1.58 must substantially beat unguided Sim at equal 75-step budget ({} vs {})",
        rep.bitnet_budget_mdl,
        rep.unguided_budget_mdl
    );
    let node_ratio = (rep.raw_total_nodes as f64) / (rep.bitnet_full_plus_lemmas_nodes as f64);
    let mdl_ratio = rep.raw_total_mdl / rep.bitnet_full_plus_lemmas_mdl;
    assert!(
        node_ratio >= 9.0 && mdl_ratio >= 9.0,
        "Expected >= 9x AST & MDL compression on unrigged 48-rule set, got {:.2}x AST and {:.2}x MDL",
        node_ratio,
        mdl_ratio
    );
}
