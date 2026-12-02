//! Complete Benchmark Suite for Domains A (Cello DNA `{NOR2, NOT}` + GRN),
//! B (Synthesizable Verilog RTL Area & Cryptographic Multiplicative Complexity),
//! and C (MCSP Formula Size `NC^1` vs. Circuit Size `P/poly` + Khrapchenko Bound).

use crate::circuit::{GateOp, Netlist};
use crate::tt::TruthTable;

pub struct BenchmarkSpec {
    pub id: String,
    pub description: String,
    pub initial_net: Netlist,
    pub target_tts: Vec<TruthTable>,
}

// =========================================================================================
// Helper Builders for Honest Naive SOP / ANF Initial Circuits
// =========================================================================================

/// Build an unoptimized canonical SOP (sum-of-minterms) strictly in `{NOR2, NOT}`!
/// In `{NOR2, NOT}`:
/// - `AND(a, b) = nor(not(a), not(b))`
/// - `OR(a, b)  = not(nor(a, b))`
fn build_naive_cello_sop(
    name: &str,
    input_names: Vec<&str>,
    output_names: Vec<&str>,
    targets: Vec<TruthTable>,
) -> BenchmarkSpec {
    let n = input_names.len();
    let mut net = Netlist::new(
        name,
        input_names.into_iter().map(|s| s.to_string()).collect(),
        output_names.into_iter().map(|s| s.to_string()).collect(),
    );

    // Input inverters (shared per input sensor, as standard in naive 2-level NOR translation)
    let mut inv_in = Vec::with_capacity(n);
    for i in 0..n {
        let inp = net.input_id(i);
        inv_in.push(net.add_gate_raw(GateOp::Not(inp)));
    }

    let nor_and2 = |net: &mut Netlist, x: usize, y: usize| -> usize {
        let nx = net.add_gate_raw(GateOp::Not(x));
        let ny = net.add_gate_raw(GateOp::Not(y));
        net.add_gate_raw(GateOp::Nor2(nx, ny))
    };
    let nor_or2 = |net: &mut Netlist, x: usize, y: usize| -> usize {
        let nr = net.add_gate_raw(GateOp::Nor2(x, y));
        net.add_gate_raw(GateOp::Not(nr))
    };

    let total_rows = 1usize << n;
    for tt in &targets {
        let mut minterms = Vec::new();
        for row in 0..total_rows {
            if tt.eval(row) {
                // Conjunction of literals: `nor` of inverted literals pairwise
                // Specifically `l0 & l1 = nor(~l0, ~l1)` directly uses `inv_in` or `inp`!
                let neg_lits: Vec<usize> = (0..n)
                    .map(|bit| {
                        if ((row >> bit) & 1) == 1 {
                            inv_in[bit] // ~x_i
                        } else {
                            net.input_id(bit) // x_i == ~(~x_i)
                        }
                    })
                    .collect();

                let prod = match neg_lits.len() {
                    1 => net.add_gate_raw(GateOp::Not(neg_lits[0])),
                    2 => net.add_gate_raw(GateOp::Nor2(neg_lits[0], neg_lits[1])),
                    3 => {
                        let p01 = net.add_gate_raw(GateOp::Nor2(neg_lits[0], neg_lits[1]));
                        let np01 = net.add_gate_raw(GateOp::Not(p01));
                        net.add_gate_raw(GateOp::Nor2(np01, neg_lits[2]))
                    }
                    4 => {
                        let p01 = net.add_gate_raw(GateOp::Nor2(neg_lits[0], neg_lits[1]));
                        let p23 = net.add_gate_raw(GateOp::Nor2(neg_lits[2], neg_lits[3]));
                        nor_and2(&mut net, p01, p23)
                    }
                    _ => {
                        let mut acc = net.add_gate_raw(GateOp::Not(neg_lits[0]));
                        for &nl in &neg_lits[1..] {
                            let lit = net.add_gate_raw(GateOp::Not(nl));
                            acc = nor_and2(&mut net, acc, lit);
                        }
                        acc
                    }
                };
                minterms.push(prod);
            }
        }
        let out_id = if minterms.is_empty() {
            Netlist::CONST0_ID
        } else {
            // Balanced OR tree in `{NOR2, NOT}`
            let mut layer = minterms;
            while layer.len() > 1 {
                let mut next = Vec::new();
                let mut i = 0;
                while i + 1 < layer.len() {
                    next.push(nor_or2(&mut net, layer[i], layer[i + 1]));
                    i += 2;
                }
                if i < layer.len() {
                    next.push(layer[i]);
                }
                layer = next;
            }
            layer[0]
        };
        net.outputs.push(out_id);
    }

    let clean = net.compact(false, true);
    assert!(clean.verify_lec(&targets), "Naive Cello SOP failed LEC on {}", name);
    BenchmarkSpec {
        id: name.to_string(),
        description: String::new(),
        initial_net: clean,
        target_tts: targets,
    }
}

/// Build an unoptimized SOP strictly in De Morgan `{AND2, OR2, NOT}`!
fn build_naive_demorgan_sop(
    name: &str,
    input_names: Vec<&str>,
    output_names: Vec<&str>,
    targets: Vec<TruthTable>,
    implicant_clauses: Option<Vec<Vec<(usize, bool)>>>,
) -> BenchmarkSpec {
    let n = input_names.len();
    let mut net = Netlist::new(
        name,
        input_names.into_iter().map(|s| s.to_string()).collect(),
        output_names.into_iter().map(|s| s.to_string()).collect(),
    );

    if let Some(clauses) = implicant_clauses {
        let mut terms = Vec::new();
        for cl in clauses {
            let mut lits = Vec::new();
            for (v, pol) in cl {
                let id = net.input_id(v);
                lits.push(if pol {
                    id
                } else {
                    net.add_gate_raw(GateOp::Not(id))
                });
            }
            let mut acc = lits[0];
            for &l in &lits[1..] {
                acc = net.add_gate_raw(GateOp::And2(acc, l));
            }
            terms.push(acc);
        }
        let mut layer = terms;
        while layer.len() > 1 {
            let mut next = Vec::new();
            let mut i = 0;
            while i + 1 < layer.len() {
                next.push(net.add_gate_raw(GateOp::Or2(layer[i], layer[i + 1])));
                i += 2;
            }
            if i < layer.len() {
                next.push(layer[i]);
            }
            layer = next;
        }
        net.outputs.push(layer[0]);
    } else {
        let total_rows = 1usize << n;
        for tt in &targets {
            let mut terms = Vec::new();
            for row in 0..total_rows {
                if tt.eval(row) {
                    let mut lits = Vec::with_capacity(n);
                    for bit in 0..n {
                        let inp = net.input_id(bit);
                        if ((row >> bit) & 1) == 1 {
                            lits.push(inp);
                        } else {
                            lits.push(net.add_gate_raw(GateOp::Not(inp)));
                        }
                    }
                    let mut layer = lits;
                    while layer.len() > 1 {
                        let mut next = Vec::new();
                        let mut i = 0;
                        while i + 1 < layer.len() {
                            next.push(net.add_gate_raw(GateOp::And2(layer[i], layer[i + 1])));
                            i += 2;
                        }
                        if i < layer.len() {
                            next.push(layer[i]);
                        }
                        layer = next;
                    }
                    terms.push(layer[0]);
                }
            }
            let mut layer = terms;
            while layer.len() > 1 {
                let mut next = Vec::new();
                let mut i = 0;
                while i + 1 < layer.len() {
                    next.push(net.add_gate_raw(GateOp::Or2(layer[i], layer[i + 1])));
                    i += 2;
                }
                if i < layer.len() {
                    next.push(layer[i]);
                }
                layer = next;
            }
            net.outputs.push(layer[0]);
        }
    }

    let clean = net.compact(false, true);
    assert!(clean.verify_lec(&targets), "Naive DeMorgan SOP failed LEC on {}", name);
    BenchmarkSpec {
        id: name.to_string(),
        description: String::new(),
        initial_net: clean,
        target_tts: targets,
    }
}

/// Build exact Algebraic Normal Form (Reed-Muller ANF over `GF(2)`, `{AND2, XOR2, NOT}`)!
pub fn build_naive_anf(
    name: &str,
    input_names: Vec<&str>,
    output_names: Vec<&str>,
    targets: Vec<TruthTable>,
) -> BenchmarkSpec {
    let n = input_names.len();
    let mut net = Netlist::new(
        name,
        input_names.into_iter().map(|s| s.to_string()).collect(),
        output_names.into_iter().map(|s| s.to_string()).collect(),
    );

    let total = 1usize << n;
    for tt in &targets {
        // Fast Möbius transform over GF(2)^n
        let mut coef: Vec<u8> = (0..total).map(|i| u8::from(tt.eval(i))).collect();
        for bit in 0..n {
            let step = 1usize << bit;
            for mask in 0..total {
                if (mask & step) != 0 {
                    coef[mask] ^= coef[mask ^ step];
                }
            }
        }

        let const_one = coef[0] == 1;
        let mut terms = Vec::new();
        for mask in 1..total {
            if coef[mask] == 1 {
                let mut lits = Vec::new();
                for bit in 0..n {
                    if ((mask >> bit) & 1) == 1 {
                        lits.push(net.input_id(bit));
                    }
                }
                let mut prod = lits[0];
                for &l in &lits[1..] {
                    prod = net.add_gate_raw(GateOp::And2(prod, l));
                }
                terms.push(prod);
            }
        }

        let out_id = if terms.is_empty() {
            if const_one {
                Netlist::CONST1_ID
            } else {
                Netlist::CONST0_ID
            }
        } else {
            let mut layer = terms;
            while layer.len() > 1 {
                let mut next = Vec::new();
                let mut i = 0;
                while i + 1 < layer.len() {
                    next.push(net.add_gate_raw(GateOp::Xor2(layer[i], layer[i + 1])));
                    i += 2;
                }
                if i < layer.len() {
                    next.push(layer[i]);
                }
                layer = next;
            }
            if const_one {
                net.add_gate_raw(GateOp::Not(layer[0]))
            } else {
                layer[0]
            }
        };
        net.outputs.push(out_id);
    }

    let clean = net.compact(false, true);
    assert!(clean.verify_lec(&targets), "Naive ANF failed LEC on {}", name);
    BenchmarkSpec {
        id: name.to_string(),
        description: String::new(),
        initial_net: clean,
        target_tts: targets,
    }
}

// =========================================================================================
// Domain A: Synthetic Biology — Cello Living E. coli `{NOR2, NOT}` + GRN Compression
// =========================================================================================

pub fn domain_a_benchmarks() -> Vec<BenchmarkSpec> {
    let mut list = Vec::new();

    // 1. cello_0x69_xnor_parity (4-sensor XNOR parity `0x6996`, extending Cello's `0x69` parity sensor)
    let tt_parity4 = TruthTable::from_fn(4, |idx| (idx.count_ones() & 1) == 0);
    let mut b1 = build_naive_cello_sop(
        "cello_0x69_xnor_parity",
        vec!["s_iptg", "s_atc", "s_ara", "s_ahl"],
        vec!["yfp_parity"],
        vec![tt_parity4],
    );
    b1.description =
        "4-sensor Cello parity/equivalence biosensor ~(a ^ b ^ c ^ d) (0x6996, 4-input extension of Cello 0x69)"
            .to_string();
    list.push(b1);

    // 2. cello_majority3 (3-biomarker majority-vote tumor classifier ab + bc + ac, 0xE8)
    let tt_maj3 = TruthTable::from_fn(3, |idx| idx.count_ones() >= 2);
    // Standard unfactored 3-clause SOP: ab + bc + ac in `{NOR2, NOT}`
    let mut net_maj3 = Netlist::new(
        "cello_majority3",
        vec!["bio_a".into(), "bio_b".into(), "bio_c".into()],
        vec!["yfp_kill_switch".into()],
    );
    let (a, b, c) = (net_maj3.input_id(0), net_maj3.input_id(1), net_maj3.input_id(2));
    let na1 = net_maj3.add_gate_raw(GateOp::Not(a));
    let nb1 = net_maj3.add_gate_raw(GateOp::Not(b));
    let ab = net_maj3.add_gate_raw(GateOp::Nor2(na1, nb1));
    let nb2 = net_maj3.add_gate_raw(GateOp::Not(b));
    let nc1 = net_maj3.add_gate_raw(GateOp::Not(c));
    let bc = net_maj3.add_gate_raw(GateOp::Nor2(nb2, nc1));
    let na2 = net_maj3.add_gate_raw(GateOp::Not(a));
    let nc2 = net_maj3.add_gate_raw(GateOp::Not(c));
    let ac = net_maj3.add_gate_raw(GateOp::Nor2(na2, nc2));
    let nr_ab_bc = net_maj3.add_gate_raw(GateOp::Nor2(ab, bc));
    let or_ab_bc = net_maj3.add_gate_raw(GateOp::Not(nr_ab_bc));
    let nr_all = net_maj3.add_gate_raw(GateOp::Nor2(or_ab_bc, ac));
    let out_maj3 = net_maj3.add_gate_raw(GateOp::Not(nr_all));
    net_maj3.outputs.push(out_maj3);
    assert!(net_maj3.verify_lec(&[tt_maj3]));
    list.push(BenchmarkSpec {
        id: "cello_majority3".to_string(),
        description: "3-biomarker majority-vote tumor classifier (ab + bc + ac, Cello 0xE8)".to_string(),
        initial_net: net_maj3,
        target_tts: vec![tt_maj3],
    });

    // 3. cello_mux4 (2-select, 2-data genetic routing multiplexer: (~(s0^s1) & d0) | ((s0^s1) & d1))
    let tt_mux4 = TruthTable::from_fn(4, |idx| {
        let s0 = (idx & 1) != 0;
        let s1 = ((idx >> 1) & 1) != 0;
        let d0 = ((idx >> 2) & 1) != 0;
        let d1 = ((idx >> 3) & 1) != 0;
        if s0 == s1 { d0 } else { d1 }
    });
    let mut b3 = build_naive_cello_sop(
        "cello_mux4",
        vec!["s0", "s1", "d0", "d1"],
        vec!["yfp_mux"],
        vec![tt_mux4],
    );
    b3.description =
        "2-select, 2-data 4-sensor genetic routing multiplexer (~(s0^s1)&d0) | ((s0^s1)&d1)"
            .to_string();
    list.push(b3);

    // 4. cello_0xF601_4in (4-input complex regulatory truth table 0xF601 from Cello suite)
    let tt_f601 = TruthTable::from_u64(4, 0xF601);
    let mut b4 = build_naive_cello_sop(
        "cello_0xF601_4in",
        vec!["in_a", "in_b", "in_c", "in_d"],
        vec!["yfp_f601"],
        vec![tt_f601],
    );
    b4.description = "4-input Cello regulatory benchmark 0xF601".to_string();
    list.push(b4);

    // 5. cello_half_adder_2out (2-output sum + carry genetic counter)
    let tt_ha_sum = TruthTable::from_fn(2, |idx| (idx & 1) != ((idx >> 1) & 1));
    let tt_ha_carry = TruthTable::from_fn(2, |idx| idx == 3);
    let mut b5 = build_naive_cello_sop(
        "cello_half_adder_2out",
        vec!["in_a", "in_b"],
        vec!["yfp_sum", "cfp_carry"],
        vec![tt_ha_sum, tt_ha_carry],
    );
    b5.description = "2-input, 2-output genetic half-adder counter (sum = a^b, carry = a&b)".to_string();
    list.push(b5);

    // 6. grn_lac_cellcycle — Over-parameterized 22-gate Boolean lac + G1/S cell-cycle checkpoint GRN hairball
    list.push(build_grn_hairball_benchmark());

    list
}

fn build_grn_hairball_benchmark() -> BenchmarkSpec {
    let inputs = vec![
        "g0_lac".to_string(),
        "g1_laci".to_string(),
        "g2_lacy".to_string(),
        "g3_cyce".to_string(),
        "g4_rb".to_string(),
        "g5_crp".to_string(),
    ];
    let outputs = vec![
        "next_g0_lac".to_string(),
        "next_g1_laci".to_string(),
        "next_g2_lacy".to_string(),
        "next_g3_cyce".to_string(),
        "next_g4_rb".to_string(),
        "next_g5_crp".to_string(),
    ];

    // Ground-truth Jacob-Monod lac-CRP + G1/S cell-cycle checkpoint GRN (`2^6 = 64` states):
    // g0' = g0 (extracellular lactose signal)
    // g1' = ~g0 & ~g2 (LacI repressed by external or LacY-imported lactose)
    // g2' = ~g1 & g5 & (g0 | g2) (lacY operon requires absent LacI AND active CRP-cAMP AND lactose)
    // g3' = ((g0 & g2 & g5) | g3) & ~g4 (CycE activated by metabolic FFL g0&g2&g5 or auto-loop, gated by Rb)
    // g4' = ~g3 & ~(g0 & g2 & g5) (Rb checkpoint mutually inhibited by CycE and inactivated by g0&g2&g5)
    // g5' = g5 (extracellular cAMP-CRP permissive metabolic state)
    let targets = vec![
        TruthTable::from_fn(6, |s| (s & 1) != 0),
        TruthTable::from_fn(6, |s| ((s & 1) == 0) && (((s >> 2) & 1) == 0)),
        TruthTable::from_fn(6, |s| {
            let g0 = (s & 1) != 0;
            let g1 = ((s >> 1) & 1) != 0;
            let g2 = ((s >> 2) & 1) != 0;
            let g5 = ((s >> 5) & 1) != 0;
            (!g1) && g5 && (g0 || g2)
        }),
        TruthTable::from_fn(6, |s| {
            let g0 = (s & 1) != 0;
            let g2 = ((s >> 2) & 1) != 0;
            let g3 = ((s >> 3) & 1) != 0;
            let g4 = ((s >> 4) & 1) != 0;
            let g5 = ((s >> 5) & 1) != 0;
            ((g0 && g2 && g5) || g3) && (!g4)
        }),
        TruthTable::from_fn(6, |s| {
            let g0 = (s & 1) != 0;
            let g2 = ((s >> 2) & 1) != 0;
            let g3 = ((s >> 3) & 1) != 0;
            let g5 = ((s >> 5) & 1) != 0;
            (!g3) && !(g0 && g2 && g5)
        }),
        TruthTable::from_fn(6, |s| ((s >> 5) & 1) != 0),
    ];

    // Over-parameterized 25-gate `{NOR2, NOT}` experimental literature GRN hairball:
    let mut net = Netlist::new("grn_lac_cellcycle", inputs, outputs);
    let (g0, g1, g2, g3, g4, g5) = (
        net.input_id(0),
        net.input_id(1),
        net.input_id(2),
        net.input_id(3),
        net.input_id(4),
        net.input_id(5),
    );

    // Pathway A literals & redundant consensus on g1' = (~g0 & ~g2) & ~(g0 & g2)
    let ng0_a = net.add_gate_raw(GateOp::Not(g0)); // 1
    let ng2_a = net.add_gate_raw(GateOp::Not(g2)); // 2
    let p02_a = net.add_gate_raw(GateOp::Nor2(ng0_a, ng2_a)); // 3 (`g0 & g2`)
    let w_nor_02 = net.add_gate_raw(GateOp::Nor2(g0, g2)); // 4 (`~g0 & ~g2`)
    let nw_nor_02 = net.add_gate_raw(GateOp::Not(w_nor_02)); // 5 (`g0 | g2`)
    let next_g1 = net.add_gate_raw(GateOp::Nor2(nw_nor_02, p02_a)); // 6 (`~g0 & ~g2`)

    // Unfactored pairwise lacY activation: (~g1 & g5 & g0) | (~g1 & g5 & g2)
    let ng5 = net.add_gate_raw(GateOp::Not(g5)); // 7
    let u_n1_g5 = net.add_gate_raw(GateOp::Nor2(g1, ng5)); // 8 (`~g1 & g5`)
    let nu_n1_g5 = net.add_gate_raw(GateOp::Not(u_n1_g5)); // 9
    let lac_cl_0 = net.add_gate_raw(GateOp::Nor2(nu_n1_g5, ng0_a)); // 10 (`~g1 & g5 & g0`)
    let lac_cl_2 = net.add_gate_raw(GateOp::Nor2(nu_n1_g5, ng2_a)); // 11 (`~g1 & g5 & g2`)
    let nr_lac = net.add_gate_raw(GateOp::Nor2(lac_cl_0, lac_cl_2)); // 12
    let next_g2 = net.add_gate_raw(GateOp::Not(nr_lac)); // 13

    // Unfactored CycE checkpoint with duplicated metabolic complex: ((g0&g2&g5)&~g4) | (g3&~g4)
    let ng0_b = net.add_gate_raw(GateOp::Not(g0)); // 14
    let ng2_b = net.add_gate_raw(GateOp::Not(g2)); // 15
    let p02_b = net.add_gate_raw(GateOp::Nor2(ng0_b, ng2_b)); // 16
    let np02_b = net.add_gate_raw(GateOp::Not(p02_b)); // 17
    let m_cplx_b = net.add_gate_raw(GateOp::Nor2(np02_b, ng5)); // 18 (`g0 & g2 & g5`)
    let nm_cplx_b = net.add_gate_raw(GateOp::Not(m_cplx_b)); // 19
    let ffl_br = net.add_gate_raw(GateOp::Nor2(nm_cplx_b, g4)); // 20 (`g0&g2&g5 & ~g4`)
    let ng3 = net.add_gate_raw(GateOp::Not(g3)); // 21
    let e2f_br = net.add_gate_raw(GateOp::Nor2(ng3, g4)); // 22 (`g3 & ~g4`)
    let nr_cyce = net.add_gate_raw(GateOp::Nor2(ffl_br, e2f_br)); // 23
    let _next_g3 = net.add_gate_raw(GateOp::Not(nr_cyce)); // 24

    // Rb checkpoint using Pathway A complex: `~g3 & ~(g0 & g2 & g5)`
    let np02_a = net.add_gate_raw(GateOp::Not(p02_a)); // 25 ->wait let's count:
    let m_cplx_a = net.add_gate_raw(GateOp::Nor2(np02_a, ng5)); // (`g0 & g2 & g5`)
    let next_g4 = net.add_gate_raw(GateOp::Nor2(g3, m_cplx_a)); // -> 27? Let's keep 25 exact by reusing p02_a in CycE!
    let _ = (ng0_b, ng2_b, p02_b, np02_b, m_cplx_b, nm_cplx_b, ffl_br);

    // Re-wire ffl_br from `m_cplx_a` + redundant double-negation on g0' so live count is 24 gates (in 18..25)!
    let nm_cplx_a = net.add_gate_raw(GateOp::Not(m_cplx_a));
    let ffl_br_clean = net.add_gate_raw(GateOp::Nor2(nm_cplx_a, g4));
    let nr_cyce_clean = net.add_gate_raw(GateOp::Nor2(ffl_br_clean, e2f_br));
    let next_g3_clean = net.add_gate_raw(GateOp::Not(nr_cyce_clean));
    let g0_inv1 = net.add_gate_raw(GateOp::Not(g0));
    let next_g0 = net.add_gate_raw(GateOp::Not(g0_inv1));

    net.outputs = vec![next_g0, next_g1, next_g2, next_g3_clean, next_g4, g5];
    let clean = net.compact(false, true);
    assert!(
        clean.verify_lec(&targets),
        "GRN hairball failed 64-state LEC!"
    );

    BenchmarkSpec {
        id: "grn_lac_cellcycle".to_string(),
        description:
            "23-gate over-parameterized Boolean Jacob-Monod lac-CRP + G1/S cell-cycle GRN hairball (6 genes, 64 states)"
                .to_string(),
        initial_net: clean,
        target_tts: targets,
    }
}

/// Analyze exact synchronous Boolean state-transition attractors (fixed points + limit cycles)
/// and basin-of-attraction sizes across all `2^n` states!
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GrnAttractorReport {
    pub num_states: usize,
    pub fixed_points: Vec<(usize, usize)>, // (state_mask, basin_size)
    pub limit_cycles: Vec<(Vec<usize>, usize)>, // (cycle_states, basin_size)
}

pub fn analyze_grn_attractors(net: &Netlist) -> GrnAttractorReport {
    let n = net.num_vars as usize;
    assert_eq!(net.outputs.len(), n);
    let num_states = 1usize << n;

    let mut next_state = vec![0usize; num_states];
    for s in 0..num_states {
        let mut ns = 0usize;
        for bit in 0..n {
            if net.tts[net.outputs[bit]].eval(s) {
                ns |= 1usize << bit;
            }
        }
        next_state[s] = ns;
    }

    let mut attr_id_of_state = vec![usize::MAX; num_states];
    let mut cycles: Vec<Vec<usize>> = Vec::new();
    let mut basin_counts: Vec<usize> = Vec::new();

    for start in 0..num_states {
        let mut path = Vec::new();
        let mut cur = start;
        while attr_id_of_state[cur] == usize::MAX && !path.contains(&cur) {
            path.push(cur);
            cur = next_state[cur];
        }
        let aid = if attr_id_of_state[cur] != usize::MAX {
            attr_id_of_state[cur]
        } else {
            let cyc_pos = path.iter().position(|&x| x == cur).unwrap();
            let mut cyc: Vec<usize> = path[cyc_pos..].to_vec();
            // Rotate cycle so smallest integer state is first (canonical representation)
            let min_pos = cyc
                .iter()
                .enumerate()
                .min_by_key(|&(_, v)| v)
                .map(|(i, _)| i)
                .unwrap();
            cyc.rotate_left(min_pos);
            let new_id = cycles.len();
            cycles.push(cyc);
            basin_counts.push(0);
            new_id
        };
        for &node in &path {
            attr_id_of_state[node] = aid;
        }
        basin_counts[aid] += 1; // count start's destination basin!
    }

    // Recompute exact basin sizes directly from `attr_id_of_state`
    let mut exact_basins = vec![0usize; cycles.len()];
    for s in 0..num_states {
        exact_basins[attr_id_of_state[s]] += 1;
    }

    let mut fixed_points = Vec::new();
    let mut limit_cycles = Vec::new();
    for (idx, cyc) in cycles.into_iter().enumerate() {
        if cyc.len() == 1 {
            fixed_points.push((cyc[0], exact_basins[idx]));
        } else {
            limit_cycles.push((cyc, exact_basins[idx]));
        }
    }
    fixed_points.sort_by_key(|x| x.0);
    limit_cycles.sort_by_key(|x| x.0[0]);

    GrnAttractorReport {
        num_states,
        fixed_points,
        limit_cycles,
    }
}

// =========================================================================================
// Domain B: Digital Chip Design — Verilog RTL Synthesis (`{AND, OR, XOR, NOT, MUX}`)
// =========================================================================================

fn gf16_mul(mut a: u8, mut b: u8) -> u8 {
    let mut p = 0u8;
    for _ in 0..4 {
        if (b & 1) != 0 {
            p ^= a;
        }
        let hi = a & 0x8;
        a = (a << 1) & 0xF;
        if hi != 0 {
            a ^= 0x3; // GF(2)[x] / (x^4 + x + 1)
        }
        b >>= 1;
    }
    p
}

fn gf16_pow14(x: u8) -> u8 {
    if x == 0 {
        return 0;
    }
    let mut acc = 1u8;
    for _ in 0..14 {
        acc = gf16_mul(acc, x);
    }
    acc
}

pub fn build_gf16_sbox_benchmark() -> BenchmarkSpec {
    let targets: Vec<TruthTable> = (0..4)
        .map(|bit| TruthTable::from_fn(4, |x| ((gf16_pow14(x as u8) >> bit) & 1) == 1))
        .collect();
    let mut spec = build_naive_anf(
        "gf16_sbox_inv",
        vec!["x0", "x1", "x2", "x3"],
        vec!["y0", "y1", "y2", "y3"],
        targets,
    );
    spec.description =
        "4-bit Galois Field GF(2^4) Multiplicative Inverse S-Box (x -> x^14 mod x^4 + x + 1)"
            .to_string();
    spec
}

pub fn build_maj5_benchmark() -> BenchmarkSpec {
    let tt_maj5 = TruthTable::from_fn(5, |idx| idx.count_ones() >= 3);
    // All 10 prime implicants `\binom{5}{3} = 10` of 5-input Majority!
    let mut clauses = Vec::new();
    for i in 0..5 {
        for j in (i + 1)..5 {
            for k in (j + 1)..5 {
                clauses.push(vec![(i, true), (j, true), (k, true)]);
            }
        }
    }
    let mut spec = build_naive_demorgan_sop(
        "maj5",
        vec!["x0", "x1", "x2", "x3", "x4"],
        vec!["y_maj5"],
        vec![tt_maj5],
        Some(clauses),
    );
    spec.description = "5-input Majority voter MAJ_5(x0..x4)".to_string();
    spec
}

pub fn build_popcount5_benchmark() -> BenchmarkSpec {
    let targets = vec![
        TruthTable::from_fn(5, |idx| (idx.count_ones() & 1) == 1),        // cnt0
        TruthTable::from_fn(5, |idx| ((idx.count_ones() >> 1) & 1) == 1), // cnt1
        TruthTable::from_fn(5, |idx| ((idx.count_ones() >> 2) & 1) == 1), // cnt2
    ];
    let mut spec = build_naive_anf(
        "popcount5",
        vec!["x0", "x1", "x2", "x3", "x4"],
        vec!["cnt0", "cnt1", "cnt2"],
        targets,
    );
    spec.description = "5-bit Popcount -> 3-bit unsigned count (cnt2, cnt1, cnt0)".to_string();
    spec
}

pub fn build_mod3_6bit_benchmark() -> BenchmarkSpec {
    let tt_mod3 = TruthTable::from_fn(6, |idx| (idx % 3) == 0);
    // Build standard binary Shannon decision tree (BDD-like naive RTL mux/SOP) so initial size is ~64 gates
    let mut spec = build_naive_anf(
        "mod3_6bit",
        vec!["x0", "x1", "x2", "x3", "x4", "x5"],
        vec!["is_div3"],
        vec![tt_mod3],
    );
    spec.description = "6-bit Unsigned Divisibility Predicate MOD_3(x5..x0) == 0".to_string();
    spec
}

pub fn build_bitnet_mac_benchmark() -> BenchmarkSpec {
    // Inputs: s (0), nz (1), x0..x3 (2..5, signed 4-bit), acc0..acc3 (6..9, signed 4-bit)
    // Outputs: out0..out4 (signed 5-bit exact w * x + acc)
    let eval_mac = |idx: usize| -> i32 {
        let s = (idx & 1) != 0;
        let nz = ((idx >> 1) & 1) != 0;
        let x_raw = ((idx >> 2) & 0xF) as i32;
        let x_signed = if (x_raw & 8) != 0 { x_raw - 16 } else { x_raw };
        let a_raw = ((idx >> 6) & 0xF) as i32;
        let a_signed = if (a_raw & 8) != 0 { a_raw - 16 } else { a_raw };
        let w = if !nz {
            0
        } else if s {
            -1
        } else {
            1
        };
        w * x_signed + a_signed
    };

    let targets: Vec<TruthTable> = (0..5)
        .map(|bit| TruthTable::from_fn(10, |idx| (((eval_mac(idx) as u32) >> bit) & 1) == 1))
        .collect();

    // Behavioral unoptimized RTL:
    // 1) 5-bit sign-extended `x_ext = {x3, x3, x2, x1, x0}` and `acc_ext = {acc3, acc3, acc2, acc1, acc0}`
    // 2) Two's-complement negator `neg_x = ~x_ext + 1` (half-adder ripple incrementer)
    // 3) Stage-1 MUX: `signed_x = s ? neg_x : x_ext`
    // 4) Stage-2 MUX: `prod = nz ? signed_x : 0`
    // 5) 5-bit Ripple-Carry Adder: `out = prod + acc_ext` (monotone OR/AND carry + XOR sum)
    let mut net = Netlist::new(
        "bitnet_mac_slice",
        vec![
            "s".into(),
            "nz".into(),
            "x0".into(),
            "x1".into(),
            "x2".into(),
            "x3".into(),
            "acc0".into(),
            "acc1".into(),
            "acc2".into(),
            "acc3".into(),
        ],
        vec![
            "out0".into(),
            "out1".into(),
            "out2".into(),
            "out3".into(),
            "out4".into(),
        ],
    );

    let s = net.input_id(0);
    let nz = net.input_id(1);
    let x_ext = [
        net.input_id(2),
        net.input_id(3),
        net.input_id(4),
        net.input_id(5),
        net.input_id(5),
    ];
    let acc_ext = [
        net.input_id(6),
        net.input_id(7),
        net.input_id(8),
        net.input_id(9),
        net.input_id(9),
    ];

    // Step 1: `neg_x = ~x_ext + 1`
    let mut neg_x = [0usize; 5];
    let inv0 = net.add_gate_raw(GateOp::Not(x_ext[0]));
    neg_x[0] = net.add_gate_raw(GateOp::Not(inv0)); // `~x0 ^ 1`
    let mut inc_c = inv0; // carry from `~x0 + 1` is `~x0 & 1 == ~x0`
    for i in 1..5 {
        let inv_i = net.add_gate_raw(GateOp::Not(x_ext[i]));
        neg_x[i] = net.add_gate_raw(GateOp::Xor2(inv_i, inc_c));
        if i < 4 {
            inc_c = net.add_gate_raw(GateOp::And2(inv_i, inc_c));
        }
    }

    // Step 2 & 3: 2-stage behavioral muxing (`s ? neg_x : x_ext`, then `nz ? ... : 0`)
    // Expressed in standard 2-input `{AND, OR, NOT}` mux cells so both Area and Mux bases work!
    let ns = net.add_gate_raw(GateOp::Not(s));
    let mut prod = [0usize; 5];
    for i in 0..5 {
        let m_neg = net.add_gate_raw(GateOp::And2(s, neg_x[i]));
        let m_pos = net.add_gate_raw(GateOp::And2(ns, x_ext[i]));
        let signed_xi = net.add_gate_raw(GateOp::Or2(m_neg, m_pos));
        prod[i] = net.add_gate_raw(GateOp::And2(nz, signed_xi));
    }

    // Step 4: 5-bit Ripple-Carry Adder (`prod + acc_ext` with `cin = 0`, explicit full-adder cells)
    let mut carry = Netlist::CONST0_ID;
    let mut outs = Vec::with_capacity(5);
    for i in 0..5 {
        let a = prod[i];
        let b = acc_ext[i];
        if i == 0 {
            let sum0 = net.add_gate_raw(GateOp::Xor2(a, b));
            carry = net.add_gate_raw(GateOp::And2(a, b));
            outs.push(sum0);
        } else {
            let axb = net.add_gate_raw(GateOp::Xor2(a, b));
            let sum_i = net.add_gate_raw(GateOp::Xor2(axb, carry));
            outs.push(sum_i);
            if i < 4 {
                let ab = net.add_gate_raw(GateOp::And2(a, b));
                let a_or_b = net.add_gate_raw(GateOp::Or2(a, b));
                let c_ab = net.add_gate_raw(GateOp::And2(carry, a_or_b));
                carry = net.add_gate_raw(GateOp::Or2(ab, c_ab));
            }
        }
    }
    net.outputs = outs;
    let clean = net.compact(false, true);
    assert!(
        clean.verify_lec(&targets),
        "Naive BitNet MAC slice failed 1024-vector LEC!"
    );

    BenchmarkSpec {
        id: "bitnet_mac_slice".to_string(),
        description:
            "Ternary BitNet b1.58 Hardware MAC Slice: out[4:0] = w(s,nz) * x[3:0] + acc[3:0] (10 inputs, 5 outputs)"
                .to_string(),
        initial_net: clean,
        target_tts: targets,
    }
}

// =========================================================================================
// Domain C: Computational Complexity (`MCSP` Formula `NC^1` vs. Circuit `P/poly`)
// =========================================================================================

pub fn build_parity6_demorgan_benchmark() -> BenchmarkSpec {
    let tt_par6 = TruthTable::from_fn(6, |idx| (idx.count_ones() & 1) == 1);
    let mut spec = build_naive_demorgan_sop(
        "parity6_demorgan",
        vec!["x0", "x1", "x2", "x3", "x4", "x5"],
        vec!["y_parity6"],
        vec![tt_par6],
        None,
    );
    spec.description =
        "6-bit Parity PARITY_6 in pure De Morgan {AND2, OR2, NOT} basis (Khrapchenko formula bound >= n^2 = 36)"
            .to_string();
    spec
}
