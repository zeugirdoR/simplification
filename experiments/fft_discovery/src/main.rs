//! Blind Fast Transform Discovery Benchmark Runner (`Sim` vs Greedy CSE vs Naive).
//!
//! Evaluates whether Coupled Parallel Tempering + Rissanen Two-Part MDL (`L(D) + L(F | D)`)
//! autonomously discovers fast butterfly & cyclotomic factorizations starting strictly from
//! flat `N x N` linear forms over `Z[w_N]`:
//!   1. `DFT_4`  (N = 4)
//!   2. `DFT_8`  (N = 8)
//!   3. `DFT_16` (N = 16: Radix-2 10 twiddles vs Split-Radix 8 twiddles)
//!   4. `DFT_5`  (N = 5 prime: Rader / Winograd / Karatsuba cyclotomic territory)
//!   5. `WHT_8`  (N = 8 Walsh-Hadamard +-1 matrix)

mod baselines;
mod cyclotomic;
mod dag;
mod json;
mod rng;
mod sim_pt;

use baselines::{
    compile_greedy_syntactic_cse, compile_naive, compile_sign_canonical_paar_cse,
};
use cyclotomic::{CycElem, CycRing};
use json::JsonVal;
use sim_pt::{compile_sim_pt_mdl, SimConfig};

struct BenchmarkSpec {
    name: &'static str,
    transform_kind: &'static str,
    dim: usize,
    cyc_n: usize,
    ring: CycRing,
    matrix: Vec<Vec<CycElem>>,
    sim_cfg: SimConfig,
    seed: u64,
}

fn build_dft_spec(dim: usize, outer_steps: usize, num_replicas: usize, seed: u64) -> BenchmarkSpec {
    let ring = CycRing::new(dim);
    let mut matrix = vec![vec![CycElem::ZERO; dim]; dim];
    for k in 0..dim {
        for j in 0..dim {
            matrix[k][j] = ring.pow_w((j * k) % dim);
        }
    }
    let name = match dim {
        4 => "DFT_4",
        5 => "DFT_5",
        8 => "DFT_8",
        16 => "DFT_16",
        _ => panic!("unsupported benchmark name"),
    };
    BenchmarkSpec {
        name,
        transform_kind: "dft",
        dim,
        cyc_n: dim,
        ring,
        matrix,
        sim_cfg: SimConfig {
            num_replicas,
            t_min: 0.18,
            t_max: 24.0,
            outer_steps,
            swap_interval: 20,
        },
        seed,
    }
}

fn build_wht8_spec(outer_steps: usize, num_replicas: usize, seed: u64) -> BenchmarkSpec {
    let dim = 8usize;
    let ring = CycRing::new(2); // Z[w_2] = Z[x]/(x + 1) = Z
    let mut matrix = vec![vec![CycElem::ZERO; dim]; dim];
    for k in 0..dim {
        for j in 0..dim {
            let pop = (k & j).count_ones();
            let sgn = if pop % 2 == 0 { 1i64 } else { -1i64 };
            matrix[k][j] = CycElem::from_int(sgn);
        }
    }
    BenchmarkSpec {
        name: "WHT_8",
        transform_kind: "wht",
        dim,
        cyc_n: 2,
        ring,
        matrix,
        sim_cfg: SimConfig {
            num_replicas,
            t_min: 0.08,
            t_max: 18.0,
            outer_steps,
            swap_interval: 20,
        },
        seed,
    }
}

fn main() {
    let specs = vec![
        build_dft_spec(4, 1_500, 10, 0x51A0_0004),
        build_dft_spec(8, 2_500, 10, 0x51A0_0008),
        build_dft_spec(16, 2_000, 10, 0x51A0_0010),
        build_dft_spec(5, 85_000, 12, 0x51A0_0005),
        build_wht8_spec(3_000, 10, 0x51A0_0888),
    ];

    println!("========================================================================================================================");
    println!("  Sim Autonomous Fast Transform Discovery over Exact Cyclotomic Rings Z[w_N]");
    println!("========================================================================================================================");
    println!(
        "{:<10} | {:<24} | {:<24} | {:<24} | {:<26} | {:>9}",
        "Transform",
        "Naive (add/mul/-i)",
        "Syntactic CSE",
        "Paar (1997) Sign-CSE",
        "Sim PT-MDL (add/mul/-i)",
        "Time (ms)"
    );
    println!("------------------------------------------------------------------------------------------------------------------------");

    let mut bench_jsons: Vec<JsonVal> = Vec::with_capacity(specs.len());
    let total_t0 = std::time::Instant::now();

    for spec in &specs {
        let naive_dag = compile_naive(&spec.ring, &spec.matrix);
        naive_dag
            .verify_exact(&spec.ring, &spec.matrix)
            .expect("Naive DAG failed exact cyclotomic verification");
        let nm = naive_dag.metrics();

        let cse_dag = compile_greedy_syntactic_cse(&spec.ring, &spec.matrix);
        cse_dag
            .verify_exact(&spec.ring, &spec.matrix)
            .expect("Greedy CSE DAG failed exact cyclotomic verification");
        let cm = cse_dag.metrics();

        let paar_dag = compile_sign_canonical_paar_cse(&spec.ring, &spec.matrix);
        paar_dag
            .verify_exact(&spec.ring, &spec.matrix)
            .expect("Sign-Canonical Paar CSE DAG failed exact cyclotomic verification");
        let pm = paar_dag.metrics();

        let (sim_dag, sim_stats) =
            compile_sim_pt_mdl(&spec.ring, &spec.matrix, &spec.sim_cfg, spec.seed);
        sim_dag
            .verify_exact(&spec.ring, &spec.matrix)
            .expect("Sim PT-MDL DAG failed exact cyclotomic verification");
        let sm = sim_dag.metrics();

        println!(
            "{:<10} | {:>4} / {:>3} / {:>2} ({:>6.1}) | {:>4} / {:>3} / {:>2} ({:>6.1}) | {:>4} / {:>3} / {:>2} ({:>6.1}) | {:>4} / {:>3} / {:>2} ({:>6.1}) | {:>9.2}",
            spec.name,
            nm.complex_adds,
            nm.nontrivial_muls,
            nm.neg_i_flips,
            nm.mdl_cost,
            cm.complex_adds,
            cm.nontrivial_muls,
            cm.neg_i_flips,
            cm.mdl_cost,
            pm.complex_adds,
            pm.nontrivial_muls,
            pm.neg_i_flips,
            pm.mdl_cost,
            sm.complex_adds,
            sm.nontrivial_muls,
            sm.neg_i_flips,
            sm.mdl_cost,
            sim_stats.elapsed_ms,
        );

        let layer_str: Vec<String> = sm
            .layer_counts
            .iter()
            .map(|&(l, a, f, m)| format!("L{}:(add={},mul={},-i={})", l, a, m, f))
            .collect();
        println!("           └─ Sim DAG depth={} | {}", sm.dag_depth, layer_str.join(" -> "));

        let phi_json = JsonVal::arr(spec.ring.phi.iter().map(|&v| JsonVal::int(v)).collect());
        let sim_stats_json = JsonVal::obj_pretty(
            vec![
                ("num_replicas", JsonVal::usize(spec.sim_cfg.num_replicas)),
                ("t_min", JsonVal::float(spec.sim_cfg.t_min)),
                ("t_max", JsonVal::float(spec.sim_cfg.t_max)),
                ("outer_steps", JsonVal::usize(spec.sim_cfg.outer_steps)),
                (
                    "total_replica_steps",
                    JsonVal::usize(sim_stats.total_replica_steps),
                ),
                ("swaps_accepted", JsonVal::usize(sim_stats.swaps_accepted)),
                ("swaps_attempted", JsonVal::usize(sim_stats.swaps_attempted)),
                ("initial_mdl", JsonVal::float(sim_stats.initial_mdl)),
                ("best_mdl", JsonVal::float(sim_stats.best_mdl)),
                ("elapsed_ms", JsonVal::float(sim_stats.elapsed_ms)),
                ("seed", JsonVal::usize(spec.seed as usize)),
            ],
            6,
        );

        bench_jsons.push(JsonVal::obj_pretty(
            vec![
                ("name", JsonVal::str(spec.name)),
                ("transform_kind", JsonVal::str(spec.transform_kind)),
                ("dim", JsonVal::usize(spec.dim)),
                ("cyc_n", JsonVal::usize(spec.cyc_n)),
                ("cyclotomic_poly_coeffs", phi_json),
                ("naive", naive_dag.to_json(&spec.ring)),
                ("greedy_syntactic_cse", cse_dag.to_json(&spec.ring)),
                ("sign_canonical_paar_cse", paar_dag.to_json(&spec.ring)),
                ("sim_pt_mdl", sim_dag.to_json(&spec.ring)),
                ("sim_search_stats", sim_stats_json),
            ],
            4,
        ));
    }

    let total_ms = total_t0.elapsed().as_secs_f64() * 1000.0;
    println!("------------------------------------------------------------------------------------------------------------------------");
    println!("All 20 straight-line DAGs passed exact Z[w_N]^N symbolic verification! Total: {:.2} ms", total_ms);

    let root = JsonVal::obj_pretty(
        vec![
            (
                "experiment",
                JsonVal::str("fft_and_fast_transform_autonomous_discovery"),
            ),
            (
                "mdl_weights",
                JsonVal::obj(vec![
                    ("complex_add_sub", JsonVal::float(dag::COST_ADD)),
                    ("neg_i_flip", JsonVal::float(dag::COST_NEG_I)),
                    ("nontrivial_twiddle_mul", JsonVal::float(dag::COST_TWIDDLE_MUL)),
                    ("trivial_pm1_mul", JsonVal::float(0.0)),
                ]),
            ),
            ("total_wall_ms", JsonVal::float(total_ms)),
            ("benchmarks", JsonVal::arr_pretty(bench_jsons, 2)),
        ],
        0,
    );

    let out_path = "results.json";
    std::fs::write(out_path, format!("{}\n", root.0)).expect("failed to write results.json");
    println!("Saved {}", out_path);
}
