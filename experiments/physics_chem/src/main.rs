mod common;
mod gr_kerr;
mod gr_tensors;
mod qchem_ccsd;
mod qm_circuits;
mod qm_weyl;
mod spinor_helicity;

use std::fs;
use std::time::Instant;

fn main() {
    let t_total = Instant::now();
    println!("================================================================================");
    println!("  Sim 2.0 + Rissanen Two-Part MDL: Physical-Science Benchmark Suite (Rust)");
    println!("================================================================================\n");

    // 1A. General Relativity — Abstract 4D Index-Contraction Simplification
    let t0 = Instant::now();
    let gr_tensors = gr_tensors::run_gr_tensor_benchmarks();
    let dt_gr_t = t0.elapsed().as_secs_f64();
    println!("[1A] GR 4D Riemann Tensor Identities ({:.3}s):", dt_gr_t);
    for b in &gr_tensors {
        println!(
            "  - {:36} | BP: {:2} terms (E={:6.2}) | Greedy: {:2} terms (E={:6.2}) | Sim: {:2} terms (E={:6.2}, barrier={:5.2}) -> {}",
            b.name,
            b.butler_portugal_terms,
            b.butler_portugal_energy,
            b.greedy_terms,
            b.greedy_energy,
            b.sim_terms,
            b.sim_energy,
            b.max_barrier_crossed,
            b.sim_expr
        );
    }

    // 1B. General Relativity — 4D Schwarzschild & Kerr Black Hole Curvature Invariants + Coord Invention
    let t1 = Instant::now();
    let gr_kerr = gr_kerr::run_gr_kerr_benchmarks();
    let dt_gr_k = t1.elapsed().as_secs_f64();
    println!("\n[1B] GR 4D Schwarzschild & Kerr Curvature Invariants ({:.3}s):", dt_gr_k);
    println!(
        "  - Schwarzschild K: raw_nodes={} (E={:.1}) -> Sim E={:.1}: {}",
        gr_kerr.schwarzschild_raw_nodes,
        gr_kerr.schwarzschild_raw_energy,
        gr_kerr.schwarzschild_sim_energy,
        gr_kerr.schwarzschild_sim_plain
    );
    println!(
        "  - Kerr (K, *RR): raw_nodes=({}, {}) (joint E={:.1}) | sin-basis E={:.1} | 1-part E={:.1} | 2-part MDL E={:.1}",
        gr_kerr.kerr_raw_k_nodes,
        gr_kerr.kerr_raw_p_nodes,
        gr_kerr.kerr_raw_joint_energy,
        gr_kerr.kerr_sin_basis_joint_energy,
        gr_kerr.kerr_single_part_joint_energy,
        gr_kerr.kerr_two_part_joint_energy
    );
    println!("    Invented Coordinates: {:?}", gr_kerr.invented_dictionary);
    println!("    Kerr K   = {}", gr_kerr.kerr_k_plain);
    println!("    Kerr *RR = {}", gr_kerr.kerr_p_plain);

    // 2. Scattering Amplitudes — Spinor-Helicity & Parke–Taylor
    let t2 = Instant::now();
    let spinors = spinor_helicity::run_spinor_helicity_benchmarks();
    let dt_sp = t2.elapsed().as_secs_f64();
    println!("\n[2] Spinor-Helicity & Parke–Taylor MHV Amplitudes ({:.3}s):", dt_sp);
    for b in &spinors {
        println!(
            "  - {:26} | Raw: {:2} num/{:2} den (E={:6.1}) | Greedy: {:2} num/{:2} den (E={:6.1}) | Sim: {:2} num/{:2} den (E={:5.1}, barrier={:4.1}) -> {}",
            b.name,
            b.raw_num_terms,
            b.raw_den_brackets,
            b.raw_energy,
            b.greedy_num_terms,
            b.greedy_den_brackets,
            b.greedy_energy,
            b.sim_num_terms,
            b.sim_den_brackets,
            b.sim_energy,
            b.max_barrier_crossed,
            b.sim_spinor_str
        );
    }

    // 3A. Quantum Mechanics — Non-Commutative Bosonic Weyl Algebra + Bogoliubov Mode Invention
    let t3a = Instant::now();
    let qm_weyl = qm_weyl::run_qm_weyl_benchmarks();
    let dt_qmw = t3a.elapsed().as_secs_f64();
    println!("\n[3A] QM Non-Commutative Weyl Algebra & Bogoliubov Mode Invention ({:.3}s):", dt_qmw);
    for b in &qm_weyl {
        println!(
            "  - {:36} | Wick: {:2} terms (E={:6.1}) | Greedy: {:2} terms (E={:6.1}) | Sim 2-Part: {:2} terms (E={:5.1}, barrier={:5.1}) -> {}",
            b.name,
            b.normal_ordered_terms,
            b.normal_ordered_energy,
            b.greedy_terms,
            b.greedy_energy,
            b.sim_terms,
            b.sim_two_part_energy,
            b.max_barrier_crossed,
            b.sim_expr
        );
    }

    // 3B. Quantum Mechanics — CNOT + T Fault-Tolerant Circuit Optimization
    let t3b = Instant::now();
    let qm_circ = qm_circuits::run_qm_circuit_benchmarks();
    let dt_qmc = t3b.elapsed().as_secs_f64();
    println!("\n[3B] QM Fault-Tolerant CNOT + T Phase-Gadget Compression ({:.3}s):", dt_qmc);
    for b in &qm_circ {
        println!(
            "  - {:34} ({}q) | Raw: T={:2}, CNOT={:2} (E={:5.1}) | Greedy: T={:2}, CNOT={:2} (E={:5.1}) | Sim: T={:2}, CNOT={:2} (E={:4.1}, barrier={:4.1})",
            b.name,
            b.n_qubits,
            b.raw_t_count,
            b.raw_cnot_count,
            b.raw_energy,
            b.greedy_t_count,
            b.greedy_cnot_count,
            b.greedy_energy,
            b.sim_t_count,
            b.sim_cnot_count,
            b.sim_energy,
            b.max_barrier_crossed
        );
    }

    // 4. Quantum Chemistry — CCSD Coupled-Cluster Tensor Contraction Intermediate Discovery
    let t4 = Instant::now();
    let qchem = qchem_ccsd::run_qchem_ccsd_benchmarks();
    let dt_qc = t4.elapsed().as_secs_f64();
    println!("\n[4] Quantum Chemistry CCSD T2 Intermediate Discovery ({:.3}s):", dt_qc);
    for b in &qchem {
        println!(
            "  - {:38} | Raw FLOPs: {:13} (MDL={:5.2}) | Greedy FLOPs: {:10} (MDL={:5.2}) | Sim FLOPs: {:10} (MDL={:5.2}, {:.1}x vs Raw, {:.2}x vs Greedy)",
            b.name,
            b.raw_flops,
            b.raw_mdl,
            b.greedy_flops,
            b.greedy_mdl,
            b.sim_flops,
            b.sim_mdl,
            b.flop_speedup_vs_raw,
            b.flop_speedup_vs_greedy
        );
        for w in &b.sim_intermediates_pretty {
            println!("      Invented: {}", w);
        }
    }

    let total_elapsed = t_total.elapsed().as_secs_f64();

    // Write structured results.json (initial Rust run; verify_physics_chem.py appends numerical verification metrics!)
    let json = format!(
        "{{\n  \"total_rust_runtime_sec\": {:.4},\n  \"timings_sec\": {{\"gr_tensors\": {:.4}, \"gr_kerr\": {:.4}, \"spinor_helicity\": {:.4}, \"qm_weyl\": {:.4}, \"qm_circuits\": {:.4}, \"qchem_ccsd\": {:.4}}},\n  \"gr_tensors\": [{}],\n  \"gr_kerr\": {},\n  \"spinor_helicity\": [{}],\n  \"qm_weyl\": [{}],\n  \"qm_circuits\": [{}],\n  \"qchem_ccsd\": [{}]\n}}\n",
        total_elapsed,
        dt_gr_t,
        dt_gr_k,
        dt_sp,
        dt_qmw,
        dt_qmc,
        dt_qc,
        gr_tensors
            .iter()
            .map(|x| x.to_json())
            .collect::<Vec<_>>()
            .join(",\n    "),
        gr_kerr.to_json(),
        spinors
            .iter()
            .map(|x| x.to_json())
            .collect::<Vec<_>>()
            .join(",\n    "),
        qm_weyl
            .iter()
            .map(|x| x.to_json())
            .collect::<Vec<_>>()
            .join(",\n    "),
        qm_circ
            .iter()
            .map(|x| x.to_json())
            .collect::<Vec<_>>()
            .join(",\n    "),
        qchem
            .iter()
            .map(|x| x.to_json())
            .collect::<Vec<_>>()
            .join(",\n    "),
    );

    fs::write("results.json", json).expect("Failed to write results.json");
    println!("\nSaved results.json in {:.3}s total.", total_elapsed);
}
