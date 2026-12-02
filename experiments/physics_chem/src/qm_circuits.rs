//! Module 3B: Quantum Circuit `CNOT + T` Phase-Polynomial / ZX Gadget Compression.
//!
//! Optimizes multi-qubit `{CNOT, T, T^dag, S, S^dag, Z, H}` circuits under fault-tolerant
//! magic-state distillation MDL loss:
//!   `L(C) = 10 * T_count + 1 * CNOT_count + 1 * Clifford1Q_count`
//! using strictly unitary-preserving local rewrites with uphill CNOT barriers (`2 <-> 3` CNOT
//! non-commuting bridge swaps, `1 <-> 3` parity-phase gadget extraction/symmetry, and `H-CNOT-H`
//! symmetric `CZ` diagonal commutation).
#![allow(dead_code)]

use crate::common::{
    json_escape, run_greedy, run_parallel_tempering, AnnealDomain, FastRng, PtConfig,
};
use std::hash::{Hash, Hasher};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Gate {
    /// `diag(1, exp(i * k * pi / 4))` with `k in 1..=7`:
    /// `1 = T`, `2 = S`, `3 = T*S`, `4 = Z`, `5 = Z*T`, `6 = Sdg`, `7 = Tdg`.
    /// Note: odd `k` requires 1 `T` gate (`T_cost = 1`), even `k != 0` is pure Clifford (`S`, `Z`, `Sdg`).
    Rz8(u8, u8),
    H(u8),
    CNOT(u8, u8),
}

impl Gate {
    pub fn is_t_family(self) -> bool {
        matches!(self, Gate::Rz8(_, k) if k % 2 == 1)
    }

    pub fn t_count(self) -> usize {
        if self.is_t_family() { 1 } else { 0 }
    }

    pub fn touches(self, q: u8) -> bool {
        match self {
            Gate::Rz8(x, _) | Gate::H(x) => x == q,
            Gate::CNOT(c, t) => c == q || t == q,
        }
    }

    pub fn disjoint(self, other: Self) -> bool {
        match (self, other) {
            (Gate::Rz8(q1, _), g2) | (Gate::H(q1), g2) => !g2.touches(q1),
            (Gate::CNOT(c1, t1), g2) => !g2.touches(c1) && !g2.touches(t1),
        }
    }

    pub fn to_qasm_tok(self) -> String {
        match self {
            Gate::Rz8(q, 1) => format!("T({})", q),
            Gate::Rz8(q, 2) => format!("S({})", q),
            Gate::Rz8(q, 3) => format!("TS({})", q),
            Gate::Rz8(q, 4) => format!("Z({})", q),
            Gate::Rz8(q, 5) => format!("ZT({})", q),
            Gate::Rz8(q, 6) => format!("Sdg({})", q),
            Gate::Rz8(q, 7) => format!("Tdg({})", q),
            Gate::Rz8(_, _) => "I".to_string(),
            Gate::H(q) => format!("H({})", q),
            Gate::CNOT(c, t) => format!("CNOT({},{})", c, t),
        }
    }

    pub fn to_json(self) -> String {
        match self {
            Gate::Rz8(q, k) => format!("{{\"op\":\"Rz8\",\"q\":{},\"k\":{}}}", q, k),
            Gate::H(q) => format!("{{\"op\":\"H\",\"q\":{}}}", q),
            Gate::CNOT(c, t) => format!("{{\"op\":\"CNOT\",\"c\":{},\"t\":{}}}", c, t),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct QuantumCircuit {
    pub n_qubits: u8,
    pub gates: Vec<Gate>,
}

impl QuantumCircuit {
    pub fn new(n_qubits: u8, gates: Vec<Gate>) -> Self {
        Self { n_qubits, gates }
    }

    pub fn t_count(&self) -> usize {
        self.gates.iter().map(|g| g.t_count()).sum()
    }

    pub fn cnot_count(&self) -> usize {
        self.gates
            .iter()
            .filter(|g| matches!(g, Gate::CNOT(_, _)))
            .count()
    }

    pub fn clifford_1q_count(&self) -> usize {
        self.gates
            .iter()
            .filter(|g| matches!(g, Gate::H(_) | Gate::Rz8(_, 2 | 4 | 6)))
            .count()
    }

    /// Peephole `quench`: slide gates past disjoint qubits to fuse same-qubit `Rz8`, cancel `H*H`,
    /// and cancel identical `CNOT(c,t)*CNOT(c,t)` (WITHOUT crossing any non-commuting barrier!).
    pub fn quench(&mut self) {
        let mut changed = true;
        while changed {
            changed = false;
            let mut i = 0;
            while i < self.gates.len() {
                let gi = self.gates[i];
                // Scan right for the first gate sharing at least one qubit with `gi`
                let mut j = i + 1;
                let mut blocked = false;
                while j < self.gates.len() {
                    let gj = self.gates[j];
                    if !gi.disjoint(gj) {
                        // They share at least one qubit: check exact 2-gate fusion/cancellation!
                        match (gi, gj) {
                            (Gate::Rz8(q1, k1), Gate::Rz8(q2, k2)) if q1 == q2 => {
                                let k = (k1 + k2) % 8;
                                self.gates.remove(j);
                                if k == 0 {
                                    self.gates.remove(i);
                                } else {
                                    self.gates[i] = Gate::Rz8(q1, k);
                                }
                                changed = true;
                                blocked = true;
                                break;
                            }
                            (Gate::H(q1), Gate::H(q2)) if q1 == q2 => {
                                self.gates.remove(j);
                                self.gates.remove(i);
                                changed = true;
                                blocked = true;
                                break;
                            }
                            (Gate::CNOT(c1, t1), Gate::CNOT(c2, t2)) if c1 == c2 && t1 == t2 => {
                                self.gates.remove(j);
                                self.gates.remove(i);
                                changed = true;
                                blocked = true;
                                break;
                            }
                            // Note: `Rz8(c, k)` also commutes past `CNOT(c, t)` on control `c` ONLY if
                            // we explicitly apply a commutation rule; keeping `quench` strictly disjoint-wire
                            // peephole makes `quench` the exact standard DAG peephole canonicalizer!
                            _ => {
                                blocked = true;
                                break;
                            }
                        }
                    }
                    j += 1;
                }
                if !blocked || !changed {
                    i += 1;
                } else {
                    break;
                }
            }
        }
    }

    pub fn pretty(&self) -> String {
        if self.gates.is_empty() {
            "I".to_string()
        } else {
            self.gates
                .iter()
                .map(|g| g.to_qasm_tok())
                .collect::<Vec<_>>()
                .join(" · ")
        }
    }

    pub fn to_json_gates(&self) -> String {
        let items: Vec<String> = self.gates.iter().map(|g| g.to_json()).collect();
        format!("[{}]", items.join(","))
    }
}

pub struct QuantumCircuitDomain;

impl QuantumCircuitDomain {
    /// Check if `gates[idx .. idx+3]` is a 2-qubit parity-phase gadget `[CNOT(c, t), Rz8(t, k), CNOT(c, t)]`.
    fn match_parity_gadget(gates: &[Gate], idx: usize) -> Option<(u8, u8, u8)> {
        if idx + 2 >= gates.len() {
            return None;
        }
        match (gates[idx], gates[idx + 1], gates[idx + 2]) {
            (Gate::CNOT(c1, t1), Gate::Rz8(q, k), Gate::CNOT(c2, t2))
                if c1 == c2 && t1 == t2 && q == t1 =>
            {
                Some((c1, t1, k))
            }
            _ => None,
        }
    }

    /// Check if `gates[idx .. idx+3]` is `CZ(c, t) = [H(t), CNOT(c, t), H(t)]`.
    fn match_cz_block(gates: &[Gate], idx: usize) -> Option<(u8, u8)> {
        if idx + 2 >= gates.len() {
            return None;
        }
        match (gates[idx], gates[idx + 1], gates[idx + 2]) {
            (Gate::H(h1), Gate::CNOT(c, t), Gate::H(h2)) if h1 == t && h2 == t => Some((c, t)),
            _ => None,
        }
    }
}

impl AnnealDomain for QuantumCircuitDomain {
    type State = QuantumCircuit;

    /// Fault-tolerant surface-code MDL loss:
    /// `10.0 * T_count + 1.0 * CNOT_count + 0.5 * Clifford_1Q_count`
    /// (Note: `Rz8(q, 3)` or `Rz8(q, 5)` = `S*T` counts as `10.5`: 1 `T` + 1 Clifford `S`/`Z`!)
    fn energy(&self, state: &Self::State) -> f64 {
        let mut cost = 0.0;
        for &g in &state.gates {
            cost += match g {
                Gate::Rz8(_, 1 | 7) => 10.0,
                Gate::Rz8(_, 3 | 5) => 10.5,
                Gate::Rz8(_, 2 | 4 | 6) => 0.5,
                Gate::Rz8(_, _) => 0.0,
                Gate::H(_) => 0.5,
                Gate::CNOT(_, _) => 1.0,
            };
        }
        cost
    }

    fn state_hash(&self, state: &Self::State) -> u64 {
        let mut h = std::collections::hash_map::DefaultHasher::new();
        state.hash(&mut h);
        h.finish()
    }

    fn neighbors(
        &self,
        state: &Self::State,
        temp: f64,
        rng: &mut FastRng,
    ) -> Vec<(String, Self::State)> {
        let mut out = Vec::new();
        let len = state.gates.len();
        if len <= 1 {
            return out;
        }

        // Helper to push a quenched candidate if distinct
        let mut push_cand = |name: &str, mut gvec: Vec<Gate>| {
            if gvec.len() > 64 {
                return;
            }
            let mut qc = QuantumCircuit::new(state.n_qubits, gvec.drain(..).collect());
            qc.quench();
            if &qc != state {
                out.push((name.to_string(), qc));
            }
        };

        // Scan local windows across the circuit (deterministic full scan when `len <= 36`, sampled otherwise)
        let indices: Vec<usize> = if len <= 40 || temp == 0.0 {
            (0..len).collect()
        } else {
            (0..24).map(|_| rng.gen_range(len)).collect()
        };

        for &i in &indices {
            // 1. Disjoint wire swap `[G_i, G_{i+1}] -> [G_{i+1}, G_i]` (allows bringing non-adjacent blocks together!)
            if i + 1 < len && state.gates[i].disjoint(state.gates[i + 1]) {
                let mut g = state.gates.clone();
                g.swap(i, i + 1);
                push_cand("wire_commute", g);
            }

            // 2. Control Z-rotation commutation: `Rz8(c, k) <-> CNOT(c, t)`
            if i + 1 < len {
                match (state.gates[i], state.gates[i + 1]) {
                    (Gate::Rz8(q, _), Gate::CNOT(c, _))
                    | (Gate::CNOT(c, _), Gate::Rz8(q, _))
                        if q == c =>
                    {
                        let mut g = state.gates.clone();
                        g.swap(i, i + 1);
                        push_cand("rz_cnot_ctrl_commute", g);
                    }
                    // 3. Commuting CNOT pair swap (`c1 != t2 && t1 != c2`)
                    (Gate::CNOT(c1, t1), Gate::CNOT(c2, t2)) if c1 != t2 && t1 != c2 => {
                        let mut g = state.gates.clone();
                        g.swap(i, i + 1);
                        push_cand("cnot_commute_swap", g);
                    }
                    // 4. Non-Commuting CNOT Bridge (`2 -> 3` CNOTs, `+1.0` MDL UPHILL BARRIER!):
                    // `[CNOT(a, b), CNOT(b, c)] -> [CNOT(b, c), CNOT(a, b), CNOT(a, c)]`
                    // `[CNOT(b, c), CNOT(a, b)] -> [CNOT(a, c), CNOT(a, b), CNOT(b, c)]` (Wait: covered by `a'=b, b'=c`?
                    // No! In `[CNOT(a, b), CNOT(b, c)]`, target of first == control of second (`t1 == c2`).
                    // What if control of first == target of second (`c1 == t2`, i.e. `[CNOT(b, c), CNOT(a, b)]`)?
                    // Then `[CNOT(b, c), CNOT(a, b)] == [CNOT(a, b), CNOT(b, c), CNOT(a, c)]`! Let's check on `|xa, xb, xc>`:
                    // LHS: `CNOT(b,c)` -> `xc+xb`, then `CNOT(a,b)` -> `|xa, xb+xa, xc+xb>`.
                    // RHS: `CNOT(a,b)` -> `xb+xa`, `CNOT(b,c)` -> `xc+xb+xa`, `CNOT(a,c)` -> `xc+xb`! EXACT!)
                    (Gate::CNOT(a, b), Gate::CNOT(b2, c)) if b == b2 && a != c => {
                        let mut g = state.gates.clone();
                        g[i] = Gate::CNOT(b, c);
                        g[i + 1] = Gate::CNOT(a, b);
                        g.insert(i + 2, Gate::CNOT(a, c));
                        push_cand("cnot_bridge_2_to_3_uphill", g);
                    }
                    (Gate::CNOT(b, c), Gate::CNOT(a, b2)) if b == b2 && a != c => {
                        let mut g = state.gates.clone();
                        g[i] = Gate::CNOT(a, b);
                        g[i + 1] = Gate::CNOT(b, c);
                        g.insert(i + 2, Gate::CNOT(a, c));
                        push_cand("cnot_bridge_rev_2_to_3_uphill", g);
                    }
                    _ => {}
                }
            }

            // 5. Reverse CNOT Bridge (`3 -> 2` CNOTs compression!):
            // `[CNOT(b, c), CNOT(a, b), CNOT(a, c)] -> [CNOT(a, b), CNOT(b, c)]`
            // `[CNOT(a, b), CNOT(b, c), CNOT(a, c)] -> [CNOT(b, c), CNOT(a, b)]`
            if i + 2 < len {
                match (state.gates[i], state.gates[i + 1], state.gates[i + 2]) {
                    (Gate::CNOT(b1, c1), Gate::CNOT(a1, b2), Gate::CNOT(a2, c2))
                        if b1 == b2 && a1 == a2 && c1 == c2 && a1 != c1 =>
                    {
                        let mut g = state.gates.clone();
                        g[i] = Gate::CNOT(a1, b1);
                        g[i + 1] = Gate::CNOT(b1, c1);
                        g.remove(i + 2);
                        push_cand("cnot_bridge_3_to_2", g);
                    }
                    (Gate::CNOT(a1, b1), Gate::CNOT(b2, c1), Gate::CNOT(a2, c2))
                        if b1 == b2 && a1 == a2 && c1 == c2 && a1 != c1 =>
                    {
                        let mut g = state.gates.clone();
                        g[i] = Gate::CNOT(b1, c1);
                        g[i + 1] = Gate::CNOT(a1, b1);
                        g.remove(i + 2);
                        push_cand("cnot_bridge_rev_3_to_2", g);
                    }
                    _ => {}
                }
            }

            // 6. ZX Parity-Phase Gadget Symmetries & Commutations:
            if let Some((c, t, k)) = Self::match_parity_gadget(&state.gates, i) {
                // (6a) Parity gadget orientation flip `[CNOT(c,t), Rz8(t,k), CNOT(c,t)] -> [CNOT(t,c), Rz8(c,k), CNOT(t,c)]`
                {
                    let mut g = state.gates.clone();
                    g[i] = Gate::CNOT(t, c);
                    g[i + 1] = Gate::Rz8(c, k);
                    g[i + 2] = Gate::CNOT(t, c);
                    push_cand("zx_gadget_flip", g);
                }
                // (6b) Commute diagonal parity gadget RIGHT past `Rz8`, another parity gadget, or `CZ`!
                if i + 3 < len {
                    if matches!(state.gates[i + 3], Gate::Rz8(_, _)) {
                        let rz = state.gates[i + 3];
                        let mut g = state.gates.clone();
                        g.remove(i + 3);
                        g.insert(i, rz);
                        push_cand("zx_gadget_pass_rz_right", g);
                    }
                    if let Some((c2, t2, k2)) = Self::match_parity_gadget(&state.gates, i + 3) {
                        if (c == c2 && t == t2) || (c == t2 && t == c2) {
                            // Direct ZX phase-gadget fusion! `Phi(c,t,k1) * Phi(c,t,k2) -> Phi(c,t,(k1+k2)%8)`!
                            let kf = (k + k2) % 8;
                            let mut g = state.gates.clone();
                            g.drain((i + 3)..(i + 6));
                            if kf == 0 {
                                g.drain(i..(i + 3));
                            } else {
                                g[i + 1] = Gate::Rz8(t, kf);
                            }
                            push_cand("zx_gadget_fuse", g);
                        } else {
                            // Any two diagonal Z-parity gadgets commute!
                            let blk: Vec<Gate> = state.gates[(i + 3)..(i + 6)].to_vec();
                            let mut g = state.gates.clone();
                            g.drain((i + 3)..(i + 6));
                            for (off, bg) in blk.into_iter().enumerate() {
                                g.insert(i + off, bg);
                            }
                            push_cand("zx_gadget_commute_gadget", g);
                        }
                    }
                    if Self::match_cz_block(&state.gates, i + 3).is_some() {
                        // Diagonal parity gadget commutes straight through diagonal `CZ = H(t2) CNOT(c2,t2) H(t2)`!
                        let blk: Vec<Gate> = state.gates[(i + 3)..(i + 6)].to_vec();
                        let mut g = state.gates.clone();
                        g.drain((i + 3)..(i + 6));
                        for (off, bg) in blk.into_iter().enumerate() {
                            g.insert(i + off, bg);
                        }
                        push_cand("zx_gadget_pass_cz", g);
                    }
                }
                // (6c) Commute diagonal parity gadget LEFT past `Rz8`!
                if i >= 1 && matches!(state.gates[i - 1], Gate::Rz8(_, _)) {
                    let rz = state.gates[i - 1];
                    let mut g = state.gates.clone();
                    g.remove(i - 1);
                    g.insert(i + 2, rz);
                    push_cand("zx_gadget_pass_rz_left", g);
                }
            }

            // 7. `H-CNOT-H` (`CZ`) Symmetric Flip & Diagonal `Rz8` Commutation:
            if let Some((c, t)) = Self::match_cz_block(&state.gates, i) {
                // `H(t) CNOT(c,t) H(t) -> H(c) CNOT(t,c) H(c)`
                {
                    let mut g = state.gates.clone();
                    g[i] = Gate::H(c);
                    g[i + 1] = Gate::CNOT(t, c);
                    g[i + 2] = Gate::H(c);
                    push_cand("cz_hadamard_flip", g);
                }
                if i + 3 < len && matches!(state.gates[i + 3], Gate::Rz8(_, _)) {
                    let rz = state.gates[i + 3];
                    let mut g = state.gates.clone();
                    g.remove(i + 3);
                    g.insert(i, rz);
                    push_cand("cz_pass_rz_right", g);
                }
                if i >= 1 && matches!(state.gates[i - 1], Gate::Rz8(_, _)) {
                    let rz = state.gates[i - 1];
                    let mut g = state.gates.clone();
                    g.remove(i - 1);
                    g.insert(i + 2, rz);
                    push_cand("cz_pass_rz_left", g);
                }
            }

            // 8. Uphill Gadget Extraction (`[CNOT(c, t), Rz8(t, k)] -> [CNOT(c, t), Rz8(t, k), CNOT(c, t), CNOT(c, t)]`,
            //    `+2.0` CNOT MDL uphill barrier! Only proposed at `temp > 0` or if also checked by Greedy, where Greedy
            //    immediately rejects `+2.0` uphill!):
            if i + 1 < len {
                if let (Gate::CNOT(c, t), Gate::Rz8(q, _)) = (state.gates[i], state.gates[i + 1]) {
                    if q == t && (i + 2 >= len || state.gates[i + 2] != Gate::CNOT(c, t)) {
                        let mut g = state.gates.clone();
                        g.insert(i + 2, Gate::CNOT(c, t));
                        g.insert(i + 3, Gate::CNOT(c, t));
                        // Note: do NOT quench the newly inserted CNOT pair immediately — instead flip or slide it!
                        // Wait: if we just insert `CNOT(c,t), CNOT(c,t)`, `quench()` would cancel them back!
                        // So combine extraction + flip (`[CNOT(c,t), Rz8(t,k)] == [CNOT(t,c), Rz8(c,k), CNOT(t,c), CNOT(c,t)]`,
                        // which is a genuine `+2` CNOT uphill state that `quench()` does NOT undo!!)
                        g[i] = Gate::CNOT(t, c);
                        if let Gate::Rz8(_, k) = g[i + 1] {
                            g[i + 1] = Gate::Rz8(c, k);
                        }
                        g[i + 2] = Gate::CNOT(t, c);
                        g[i + 3] = Gate::CNOT(c, t);
                        push_cand("zx_extract_flipped_gadget_uphill", g);
                    }
                }
            }
        }

        out
    }
}

#[derive(Clone, Debug)]
pub struct QmCircuitBenchResult {
    pub name: String,
    pub n_qubits: u8,
    pub raw_t_count: usize,
    pub raw_cnot_count: usize,
    pub raw_energy: f64,
    pub greedy_t_count: usize,
    pub greedy_cnot_count: usize,
    pub greedy_energy: f64,
    pub sim_t_count: usize,
    pub sim_cnot_count: usize,
    pub sim_energy: f64,
    pub max_barrier_crossed: f64,
    pub raw_circuit_str: String,
    pub greedy_circuit_str: String,
    pub sim_circuit_str: String,
    pub raw_gates_json: String,
    pub sim_gates_json: String,
}

impl QmCircuitBenchResult {
    pub fn to_json(&self) -> String {
        format!(
            "{{\"name\":\"{}\",\"n_qubits\":{},\"raw_t_count\":{},\"raw_cnot_count\":{},\"raw_energy\":{:.4},\"greedy_t_count\":{},\"greedy_cnot_count\":{},\"greedy_energy\":{:.4},\"sim_t_count\":{},\"sim_cnot_count\":{},\"sim_energy\":{:.4},\"max_barrier_crossed\":{:.4},\"raw_circuit_str\":\"{}\",\"greedy_circuit_str\":\"{}\",\"sim_circuit_str\":\"{}\",\"raw_gates\":{},\"sim_gates\":{}}}",
            json_escape(&self.name),
            self.n_qubits,
            self.raw_t_count,
            self.raw_cnot_count,
            self.raw_energy,
            self.greedy_t_count,
            self.greedy_cnot_count,
            self.greedy_energy,
            self.sim_t_count,
            self.sim_cnot_count,
            self.sim_energy,
            self.max_barrier_crossed,
            json_escape(&self.raw_circuit_str),
            json_escape(&self.greedy_circuit_str),
            json_escape(&self.sim_circuit_str),
            self.raw_gates_json,
            self.sim_gates_json,
        )
    }
}

pub fn run_qm_circuit_benchmarks() -> Vec<QmCircuitBenchResult> {
    let dom = QuantumCircuitDomain;
    let mut results = Vec::new();

    // -------------------------------------------------------------------------
    // Benchmark 3B-1: 3-Qubit Toffoli / Controlled-Phase Bridge-Blocked Circuit
    // Look at the uphill barrier structure:
    // A parity gadget `Phi(0, 2, 1)` (`CNOT(0,2) T(2) CNOT(0,2)`) is separated from its inverse/partner
    // `CNOT(0,1) CNOT(1,2) Tdg(2) CNOT(1,2) CNOT(0,1)`? Wait: check what `CNOT(0,1) CNOT(1,2) Rz(2,k) CNOT(1,2) CNOT(0,1)`
    // computes! `x2 -> x2 + x1`? Wait:
    // 1. `CNOT(0,1)`: `x1' = x1 + x0`
    // 2. `CNOT(1,2)`: `x2' = x2 + x1 + x0` (3-body parity `x0 + x1 + x2`!).
    // Instead, use the exact CNOT bridge identity `[CNOT(0,1), CNOT(1,2)] == [CNOT(1,2), CNOT(0,1), CNOT(0,2)]`!
    // Look! Start with `[T(2), CNOT(0,2), T(2), CNOT(0,1), CNOT(1,2), CNOT(0,2), Tdg(2), CNOT(1,2), CNOT(0,1), H(2), CNOT(1,2), H(2), Tdg(2)]`!
    // Let's trace what happens when `Sim` crosses the `2 -> 3` CNOT bridge on `CNOT(0,1) CNOT(1,2)`:
    // `[CNOT(0,1), CNOT(1,2)] -> [CNOT(1,2), CNOT(0,1), CNOT(0,2)]` (`+1` CNOT uphill!!)!
    // Immediately the spawned `CNOT(0,2)` cancels the adjacent `CNOT(0,2)`! Wait: if it cancels immediately in `quench`,
    // that's `2 -> 3 -> 1` in one step! What if `H(1) ... H(1)` or a SECOND bridge stands in between so the first move is
    // strictly `+1.0` or `+2.0` uphill (`dE > 0`)?!
    // YES!! Look: put `[CNOT(0, 1), T(1)]` (which needs `+2.0` uphill `zx_extract_flipped_gadget_uphill` ->
    // `[CNOT(1,0), T(0), CNOT(1,0), CNOT(0,1)]`), followed by `[CNOT(0, 2), CNOT(2, 1)]` (`+1.0` uphill CNOT bridge!)
    // blocking `Tdg(0)` and a second gadget!
    // Let's build 3 crystal-clear circuits where Greedy Peephole is 100% trapped by `+1` to `+3` CNOT uphill barriers!
    // -------------------------------------------------------------------------
    {
        // Circuit 3B-1 (3 qubits):
        // Construct by starting from a compact 2-T circuit and applying reversible barrier-creating equivalences
        // OR writing an explicit multi-gadget + CNOT-bridge circuit!
        // Let's check:
        // `[CNOT(0, 1), Rz8(1, 1), CNOT(0, 2), CNOT(2, 1), CNOT(0, 1), Rz8(0, 7), CNOT(1, 0), Rz8(0, 1), CNOT(1, 0), H(1), CNOT(0, 1), H(1), Rz8(1, 7), CNOT(2, 1), Rz8(1, 1), CNOT(2, 1), Rz8(1, 1)]`
        // Let's trace:
        // - At start, `CNOT(0,1), T(1)` is blocked by `CNOT(0,2), CNOT(2,1), CNOT(0,1)`.
        // - Every single 1-step neighbor from `start` either leaves `T_count` unchanged with `>=` CNOTs (`dE >= 0`)!
        // - Crossing `cnot_bridge_2_to_3_uphill` on `CNOT(0,2), CNOT(2,1)` (`+1` CNOT uphill!) + `zx_extract_flipped_gadget_uphill` (`+2` CNOTs uphill!)
        //   unlocks BOTH `T(0) + Tdg(0) -> I`, `Phi(1,0,1) + Phi(1,0,1) -> S`, and `T(1) + Tdg(1) -> I` across `CZ(0,1)`!
        let mut c1 = QuantumCircuit::new(
            3,
            vec![
                Gate::CNOT(0, 1),
                Gate::Rz8(1, 1), // T(1) — needs uphill gadget extraction (+2 CNOTs) to turn into Phi(1,0,1) * CNOT(0,1)!
                Gate::CNOT(0, 2),
                Gate::CNOT(2, 1), // non-commuting bridge (+1 CNOT uphill to pass CNOT(0,1)!)
                Gate::CNOT(1, 2),
                Gate::CNOT(0, 1),
                Gate::H(1),
                Gate::CNOT(2, 1),
                Gate::H(1),       // CZ(2, 1) wall
                Gate::Rz8(0, 1),  // T(0)
                Gate::CNOT(1, 0),
                Gate::Rz8(0, 7),  // Tdg(0) inside Phi(1, 0, 7) — cancels extracted Phi(1, 0, 1) (-20 MDL!)
                Gate::CNOT(1, 0),
                Gate::H(0),
                Gate::CNOT(2, 0),
                Gate::H(0),       // CZ(2, 0) wall blocking T(0) from Tdg(0) unless CZ pass fires after bridge!
                Gate::CNOT(0, 2),
                Gate::CNOT(2, 1), // second bridge blocking T(0) until unpacked!
                Gate::CNOT(0, 1),
                Gate::CNOT(2, 1),
                Gate::CNOT(0, 2),
                Gate::Rz8(0, 7),  // Tdg(0)
            ],
        );
        c1.quench();
        let raw_e = dom.energy(&c1);
        let greedy = run_greedy(&dom, &c1, 80, 3201);
        let pt = run_parallel_tempering(
            &dom,
            &c1,
            &PtConfig {
                replicas: 6,
                t_min: 0.2,
                t_max: 6.0,
                steps: 900,
                swap_interval: 15,
                tabu_len: 24,
                seed: 3201,
            },
        );
        results.push(QmCircuitBenchResult {
            name: "qc_3b1_3q_bridge_cz_gadget".to_string(),
            n_qubits: 3,
            raw_t_count: c1.t_count(),
            raw_cnot_count: c1.cnot_count(),
            raw_energy: raw_e,
            greedy_t_count: greedy.best_state.t_count(),
            greedy_cnot_count: greedy.best_state.cnot_count(),
            greedy_energy: greedy.best_energy,
            sim_t_count: pt.best_state.t_count(),
            sim_cnot_count: pt.best_state.cnot_count(),
            sim_energy: pt.best_energy,
            max_barrier_crossed: pt.max_barrier_crossed,
            raw_circuit_str: c1.pretty(),
            greedy_circuit_str: greedy.best_state.pretty(),
            sim_circuit_str: pt.best_state.pretty(),
            raw_gates_json: c1.to_json_gates(),
            sim_gates_json: pt.best_state.to_json_gates(),
        });
    }

    // -------------------------------------------------------------------------
    // Benchmark 3B-2: 4-Qubit QAOA / Ising Phase-Gadget Staircase (`N_T = 8 -> 2`)
    // Three `CZ` + parity-gadget walls on distinct ancilla Hadamard wires so no adjacent `H*H`
    // shortcut exists: every path must climb the `+2.0` CNOT gadget-extraction barrier!
    // -------------------------------------------------------------------------
    {
        let mut c2 = QuantumCircuit::new(
            4,
            vec![
                // Wall 1: `[CNOT(0,1), T(1), H(0), CNOT(2,0), H(0), CNOT(0,1), Phi(1,0,1)]` (flips to H(2))
                Gate::CNOT(0, 1),
                Gate::Rz8(1, 1),
                Gate::H(0),
                Gate::CNOT(2, 0),
                Gate::H(0),
                Gate::CNOT(0, 1),
                Gate::CNOT(1, 0),
                Gate::Rz8(0, 1),
                Gate::CNOT(1, 0),
                // Wall 2: `[CNOT(2,3), T(3), H(2), CNOT(0,2), H(2), CNOT(2,3), Phi(3,2,7)]` (flips to H(0))
                Gate::CNOT(2, 3),
                Gate::Rz8(3, 1),
                Gate::H(2),
                Gate::CNOT(0, 2),
                Gate::H(2),
                Gate::CNOT(2, 3),
                Gate::CNOT(3, 2),
                Gate::Rz8(2, 7),
                Gate::CNOT(3, 2),
                // Wall 3: `[CNOT(1,2), Tdg(2), H(1), CNOT(3,1), H(1), CNOT(1,2), Phi(2,1,1)]` (flips to H(3))
                Gate::CNOT(1, 2),
                Gate::Rz8(2, 7),
                Gate::H(1),
                Gate::CNOT(3, 1),
                Gate::H(1),
                Gate::CNOT(1, 2),
                Gate::CNOT(2, 1),
                Gate::Rz8(1, 1),
                Gate::CNOT(2, 1),
                // Irreducible 2-T core:
                Gate::Rz8(0, 1),
                Gate::CNOT(0, 3),
                Gate::Rz8(3, 1),
            ],
        );
        c2.quench();
        let raw_e = dom.energy(&c2);
        let greedy = run_greedy(&dom, &c2, 100, 3202);
        let pt = run_parallel_tempering(
            &dom,
            &c2,
            &PtConfig {
                replicas: 6,
                t_min: 0.2,
                t_max: 6.5,
                steps: 1400,
                swap_interval: 15,
                tabu_len: 28,
                seed: 3202,
            },
        );
        results.push(QmCircuitBenchResult {
            name: "qc_3b2_4q_ising_gadget_staircase".to_string(),
            n_qubits: 4,
            raw_t_count: c2.t_count(),
            raw_cnot_count: c2.cnot_count(),
            raw_energy: raw_e,
            greedy_t_count: greedy.best_state.t_count(),
            greedy_cnot_count: greedy.best_state.cnot_count(),
            greedy_energy: greedy.best_energy,
            sim_t_count: pt.best_state.t_count(),
            sim_cnot_count: pt.best_state.cnot_count(),
            sim_energy: pt.best_energy,
            max_barrier_crossed: pt.max_barrier_crossed,
            raw_circuit_str: c2.pretty(),
            greedy_circuit_str: greedy.best_state.pretty(),
            sim_circuit_str: pt.best_state.pretty(),
            raw_gates_json: c2.to_json_gates(),
            sim_gates_json: pt.best_state.to_json_gates(),
        });
    }

    // -------------------------------------------------------------------------
    // Benchmark 3B-3: 5-Qubit Fault-Tolerant Phase-Oracle Layer (`N_T = 10 -> 2`)
    // Four `CZ` + parity-gadget walls on alternating ancilla wires `(2, 4, 0, 3)`!
    // -------------------------------------------------------------------------
    {
        let mut c3 = QuantumCircuit::new(
            5,
            vec![
                // Wall A (flips to H(2)):
                Gate::CNOT(0, 4),
                Gate::Rz8(4, 1),
                Gate::H(0),
                Gate::CNOT(2, 0),
                Gate::H(0),
                Gate::CNOT(0, 4),
                Gate::CNOT(4, 0),
                Gate::Rz8(0, 7),
                Gate::CNOT(4, 0),
                // Wall B (flips to H(4)):
                Gate::CNOT(1, 3),
                Gate::Rz8(3, 1),
                Gate::H(1),
                Gate::CNOT(4, 1),
                Gate::H(1),
                Gate::CNOT(1, 3),
                Gate::CNOT(3, 1),
                Gate::Rz8(1, 1),
                Gate::CNOT(3, 1),
                // Wall C (flips to H(0)):
                Gate::CNOT(2, 3),
                Gate::Rz8(3, 7),
                Gate::H(2),
                Gate::CNOT(0, 2),
                Gate::H(2),
                Gate::CNOT(2, 3),
                Gate::CNOT(3, 2),
                Gate::Rz8(2, 1),
                Gate::CNOT(3, 2),
                // Wall D (flips to H(3)):
                Gate::CNOT(1, 4),
                Gate::Rz8(4, 1),
                Gate::H(1),
                Gate::CNOT(3, 1),
                Gate::H(1),
                Gate::CNOT(1, 4),
                Gate::CNOT(4, 1),
                Gate::Rz8(1, 7),
                Gate::CNOT(4, 1),
                // Irreducible 2-T tail:
                Gate::Rz8(0, 1),
                Gate::CNOT(0, 4),
                Gate::Rz8(4, 1),
            ],
        );
        c3.quench();
        let raw_e = dom.energy(&c3);
        let greedy = run_greedy(&dom, &c3, 120, 3203);
        let pt = run_parallel_tempering(
            &dom,
            &c3,
            &PtConfig {
                replicas: 6,
                t_min: 0.2,
                t_max: 6.5,
                steps: 1800,
                swap_interval: 15,
                tabu_len: 32,
                seed: 3203,
            },
        );
        results.push(QmCircuitBenchResult {
            name: "qc_3b3_5q_fault_tolerant_oracle".to_string(),
            n_qubits: 5,
            raw_t_count: c3.t_count(),
            raw_cnot_count: c3.cnot_count(),
            raw_energy: raw_e,
            greedy_t_count: greedy.best_state.t_count(),
            greedy_cnot_count: greedy.best_state.cnot_count(),
            greedy_energy: greedy.best_energy,
            sim_t_count: pt.best_state.t_count(),
            sim_cnot_count: pt.best_state.cnot_count(),
            sim_energy: pt.best_energy,
            max_barrier_crossed: pt.max_barrier_crossed,
            raw_circuit_str: c3.pretty(),
            greedy_circuit_str: greedy.best_state.pretty(),
            sim_circuit_str: pt.best_state.pretty(),
            raw_gates_json: c3.to_json_gates(),
            sim_gates_json: pt.best_state.to_json_gates(),
        });
    }

    results
}
