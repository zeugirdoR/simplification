//! Rissanen Two-Part Minimum Description Length (`L(D) + L(F | D)`) vs.
//! Single-Part Tree Formula MDL (`L(F)`, `fanout = 1`) across Cello DNA,
//! Digital RTL Area, Cryptographic Multiplicative Complexity, and De Morgan MCSP.

use crate::circuit::{CircuitMetrics, GateOp, Netlist};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SynthesisBasis {
    /// Domain A: Cello living *E. coli* transcriptional repressor basis `{NOR2, NOT}`.
    CelloNor,
    /// Domain B: Digital RTL Area basis `{AND2, OR2, XOR2, NOT}` (2-input gates + inverters).
    DigitalArea,
    /// Domain B: Digital RTL Datapath basis `{AND2, OR2, XOR2, NOT, MUX2}`.
    DigitalAreaMux,
    /// Domain B/C: Cryptographic / Boyar-Peralta basis `{AND2, XOR2, NOT}` (`AND = 10, XOR/NOT = 1`).
    CryptoMC,
    /// Domain C: Pure De Morgan `{AND2, OR2, NOT}` basis.
    DeMorgan,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MdlMode {
    /// Rissanen Two-Part DAG MDL: `L(D) + L(F | D)` where `D` = shared internal wires (`fanout >= 2`).
    TwoPartDag,
    /// Rissanen Single-Part Tree Formula MDL: `L(F)` with `D = \emptyset` (`fanout = 1` inline expansion).
    SinglePartFormula,
}

#[derive(Clone, Copy, Debug)]
pub struct MdlObjective {
    pub basis: SynthesisBasis,
    pub mode: MdlMode,
}

impl MdlObjective {
    pub fn cello_nor() -> Self {
        Self {
            basis: SynthesisBasis::CelloNor,
            mode: MdlMode::TwoPartDag,
        }
    }

    pub fn digital_area(allow_mux: bool) -> Self {
        Self {
            basis: if allow_mux {
                SynthesisBasis::DigitalAreaMux
            } else {
                SynthesisBasis::DigitalArea
            },
            mode: MdlMode::TwoPartDag,
        }
    }

    pub fn crypto_mc() -> Self {
        Self {
            basis: SynthesisBasis::CryptoMC,
            mode: MdlMode::TwoPartDag,
        }
    }

    pub fn demorgan_dag() -> Self {
        Self {
            basis: SynthesisBasis::DeMorgan,
            mode: MdlMode::TwoPartDag,
        }
    }

    pub fn demorgan_formula() -> Self {
        Self {
            basis: SynthesisBasis::DeMorgan,
            mode: MdlMode::SinglePartFormula,
        }
    }

    pub fn single_part_formula(basis: SynthesisBasis) -> Self {
        Self {
            basis,
            mode: MdlMode::SinglePartFormula,
        }
    }

    /// Check whether `op` is legal in `self.basis`.
    pub fn allows_op(&self, op: &GateOp) -> bool {
        match op {
            GateOp::Const0 | GateOp::Const1 | GateOp::Input(_) | GateOp::Not(_) => true,
            GateOp::Nor2(_, _) => matches!(self.basis, SynthesisBasis::CelloNor),
            GateOp::And2(_, _) => !matches!(self.basis, SynthesisBasis::CelloNor),
            GateOp::Or2(_, _) => matches!(
                self.basis,
                SynthesisBasis::DigitalArea
                    | SynthesisBasis::DigitalAreaMux
                    | SynthesisBasis::DeMorgan
            ),
            GateOp::Xor2(_, _) => matches!(
                self.basis,
                SynthesisBasis::DigitalArea
                    | SynthesisBasis::DigitalAreaMux
                    | SynthesisBasis::CryptoMC
            ),
            GateOp::Mux2(_, _, _) => matches!(self.basis, SynthesisBasis::DigitalAreaMux),
        }
    }

    /// Cost of a single gate in the local cut library / DAG objective.
    #[inline]
    pub fn single_gate_cost(&self, op: &GateOp) -> f64 {
        match self.basis {
            SynthesisBasis::CelloNor => match op {
                GateOp::Nor2(_, _) | GateOp::Not(_) => 1.0,
                _ => 0.0,
            },
            SynthesisBasis::DigitalArea | SynthesisBasis::DigitalAreaMux => match op {
                GateOp::And2(_, _) | GateOp::Or2(_, _) | GateOp::Xor2(_, _) => 1.0,
                GateOp::Not(_) => 0.55,
                GateOp::Mux2(_, _, _) => 2.0,
                _ => 0.0,
            },
            SynthesisBasis::CryptoMC => match op {
                GateOp::And2(_, _) => 10.0,
                GateOp::Xor2(_, _) | GateOp::Not(_) => 1.0,
                _ => 0.0,
            },
            SynthesisBasis::DeMorgan => match op {
                GateOp::And2(_, _) | GateOp::Or2(_, _) => 1.0,
                GateOp::Not(_) => 0.25,
                _ => 0.0,
            },
        }
    }

    /// Exact Rissanen MDL Energy `L(D) + L(F | D)` (Two-Part DAG) or `L(F)` (Single-Part Formula).
    pub fn energy(&self, net: &Netlist) -> f64 {
        let m = net.metrics();
        self.energy_from_metrics(net, &m)
    }

    pub fn energy_from_metrics(&self, net: &Netlist, m: &CircuitMetrics) -> f64 {
        match self.mode {
            MdlMode::TwoPartDag => match self.basis {
                SynthesisBasis::CelloNor => {
                    // Each internal NOR2 or NOT is 1 toxic transcriptional repressor in E. coli;
                    // depth breaks ties toward faster gene-expression cascades.
                    (m.nor_count + m.not_count) as f64 + 0.015 * (m.depth as f64)
                }
                SynthesisBasis::DigitalArea | SynthesisBasis::DigitalAreaMux => {
                    (m.two_input_equiv_gates as f64)
                        + 0.55 * (m.not_count as f64)
                        + 0.01 * (m.depth as f64)
                }
                SynthesisBasis::CryptoMC => {
                    10.0 * (m.and_count as f64)
                        + 1.0 * ((m.xor_count + m.not_count) as f64)
                        + 0.005 * (m.depth as f64)
                }
                SynthesisBasis::DeMorgan => {
                    (m.binary_gates as f64)
                        + 0.25 * (m.not_count as f64)
                        + 0.01 * (m.depth as f64)
                }
            },
            MdlMode::SinglePartFormula => {
                // Exact unrolled tree cost (fanout = 1, D = empty): every shared wire reference
                // pays the full inline description length of its defining subtree!
                let live = net.live_nodes();
                let mut sub_cost = vec![0.0f64; net.nodes.len()];
                for &u in &live {
                    sub_cost[u] = match net.nodes[u] {
                        GateOp::Const0 | GateOp::Const1 | GateOp::Input(_) => 0.0,
                        GateOp::Not(a) => {
                            if let GateOp::Not(x) = net.nodes[a] {
                                sub_cost[x]
                            } else {
                                sub_cost[a] + self.single_gate_cost(&net.nodes[u])
                            }
                        }
                        GateOp::Nor2(a, b)
                        | GateOp::And2(a, b)
                        | GateOp::Or2(a, b)
                        | GateOp::Xor2(a, b) => {
                            sub_cost[a] + sub_cost[b] + self.single_gate_cost(&net.nodes[u])
                        }
                        GateOp::Mux2(s, a, b) => {
                            sub_cost[s]
                                + sub_cost[a]
                                + sub_cost[b]
                                + self.single_gate_cost(&net.nodes[u])
                        }
                    };
                }
                let mut total = 0.0;
                for &out in &net.outputs {
                    total += sub_cost[out];
                }
                if matches!(self.basis, SynthesisBasis::DeMorgan) {
                    // In De Morgan formula complexity (Khrapchenko), leaf count = binary_gates + 1
                    (m.formula_leaves as f64)
                        + 0.15 * ((m.formula_total_ops.saturating_sub(m.formula_binary_gates)) as f64)
                        + 0.005 * (m.depth as f64)
                } else {
                    total + 0.005 * (m.depth as f64)
                }
            }
        }
    }

    /// Explicit decomposition of Rissanen Two-Part Code Length `(L_D_bits, L_F_given_D_bits, L_single_part_bits)`
    /// for reporting in `results.json` and `RESULTS.md`.
    pub fn rissanen_bit_breakdown(&self, net: &Netlist) -> (f64, f64, f64) {
        let m = net.metrics();
        let alphabet_bits = ((net.num_vars as usize) + m.shared_wires + 2)
            .max(2)
            .ilog2()
            .max(1) as f64
            + 1.0;
        // Single-part tree code length (no dictionary D):
        let single_part_bits = (m.formula_total_ops as f64) * 3.0
            + (m.formula_leaves as f64) * ((net.num_vars as usize + 2).max(2).ilog2().max(1) as f64 + 1.0);

        // Two-part code length: dictionary D defines shared wires once; F|D references D & inputs.
        let live = net.live_nodes();
        let mut fanout = vec![0usize; net.nodes.len()];
        for &u in &live {
            for fin in net.nodes[u].fanins().into_iter().flatten() {
                fanout[fin] += 1;
            }
        }
        for &out in &net.outputs {
            fanout[out] += 1;
        }
        let mut dict_gates = 0usize;
        let mut body_gates = 0usize;
        let mut dict_refs = 0usize;
        let mut body_refs = 0usize;
        for &u in &live {
            if net.nodes[u].is_gate() {
                let arity = net.nodes[u].fanins().into_iter().flatten().count();
                if fanout[u] >= 2 {
                    dict_gates += 1;
                    dict_refs += arity;
                } else {
                    body_gates += 1;
                    body_refs += arity;
                }
            }
        }
        let l_d = (dict_gates as f64) * 3.0 + (dict_refs as f64) * alphabet_bits;
        let l_f_given_d = (body_gates as f64) * 3.0
            + ((body_refs + net.outputs.len()) as f64) * alphabet_bits;
        (l_d, l_f_given_d, single_part_bits)
    }
}
