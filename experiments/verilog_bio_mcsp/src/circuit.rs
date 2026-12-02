//! Boolean / RTL / Cello Genetic-Circuit DAG Netlist, Tree-Formula Unroller,
//! Synthesizable Verilog (`.v`) Emitter, and JSON Serializer.

use crate::rng::{FxHashMap, FxHashSet};
use crate::tt::TruthTable;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GateOp {
    Const0,
    Const1,
    Input(u8),
    Not(usize),
    Nor2(usize, usize),
    And2(usize, usize),
    Or2(usize, usize),
    Xor2(usize, usize),
    Mux2(usize, usize, usize), // sel ? when_one : when_zero
}

impl GateOp {
    #[inline]
    pub fn canonicalize(self) -> Self {
        match self {
            GateOp::Nor2(a, b) => GateOp::Nor2(a.min(b), a.max(b)),
            GateOp::And2(a, b) => GateOp::And2(a.min(b), a.max(b)),
            GateOp::Or2(a, b) => GateOp::Or2(a.min(b), a.max(b)),
            GateOp::Xor2(a, b) => GateOp::Xor2(a.min(b), a.max(b)),
            other => other,
        }
    }

    #[inline]
    pub fn is_gate(&self) -> bool {
        !matches!(self, GateOp::Const0 | GateOp::Const1 | GateOp::Input(_))
    }

    #[inline]
    pub fn fanins(&self) -> [Option<usize>; 3] {
        match *self {
            GateOp::Const0 | GateOp::Const1 | GateOp::Input(_) => [None, None, None],
            GateOp::Not(a) => [Some(a), None, None],
            GateOp::Nor2(a, b)
            | GateOp::And2(a, b)
            | GateOp::Or2(a, b)
            | GateOp::Xor2(a, b) => [Some(a), Some(b), None],
            GateOp::Mux2(s, a, b) => [Some(s), Some(a), Some(b)],
        }
    }

    pub fn op_name(&self) -> &'static str {
        match self {
            GateOp::Const0 => "CONST0",
            GateOp::Const1 => "CONST1",
            GateOp::Input(_) => "INPUT",
            GateOp::Not(_) => "NOT",
            GateOp::Nor2(_, _) => "NOR2",
            GateOp::And2(_, _) => "AND2",
            GateOp::Or2(_, _) => "OR2",
            GateOp::Xor2(_, _) => "XOR2",
            GateOp::Mux2(_, _, _) => "MUX2",
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct CircuitMetrics {
    pub total_gates: usize,
    pub binary_gates: usize,
    pub two_input_equiv_gates: usize,
    pub not_count: usize,
    pub nor_count: usize,
    pub and_count: usize,
    pub or_count: usize,
    pub xor_count: usize,
    pub mux_count: usize,
    pub depth: usize,
    pub shared_wires: usize,
    pub max_internal_fanout: usize,
    pub formula_leaves: usize,
    pub formula_binary_gates: usize,
    pub formula_total_ops: usize,
}

#[derive(Clone, Debug)]
pub struct Netlist {
    pub name: String,
    pub num_vars: u8,
    pub input_names: Vec<String>,
    pub output_names: Vec<String>,
    pub nodes: Vec<GateOp>,
    pub tts: Vec<TruthTable>,
    pub outputs: Vec<usize>,
    strash: FxHashMap<GateOp, usize>,
}

impl Netlist {
    pub const CONST0_ID: usize = 0;
    pub const CONST1_ID: usize = 1;

    pub fn new(name: &str, input_names: Vec<String>, output_names: Vec<String>) -> Self {
        let num_vars = input_names.len() as u8;
        assert!(num_vars <= 10, "Netlist supports up to 10 primary inputs");
        let mut nodes = Vec::with_capacity(64);
        let mut tts = Vec::with_capacity(64);
        let mut strash = FxHashMap::default();

        nodes.push(GateOp::Const0);
        tts.push(TruthTable::zero(num_vars));
        strash.insert(GateOp::Const0, 0);

        nodes.push(GateOp::Const1);
        tts.push(TruthTable::one(num_vars));
        strash.insert(GateOp::Const1, 1);

        for i in 0..num_vars {
            let op = GateOp::Input(i);
            let id = nodes.len();
            nodes.push(op);
            tts.push(TruthTable::var(num_vars, i));
            strash.insert(op, id);
        }

        Self {
            name: name.to_string(),
            num_vars,
            input_names,
            output_names,
            nodes,
            tts,
            outputs: Vec::new(),
            strash,
        }
    }

    #[inline]
    pub fn input_id(&self, idx: usize) -> usize {
        2 + idx
    }

    pub fn eval_op_tt(&self, op: GateOp) -> TruthTable {
        match op {
            GateOp::Const0 => TruthTable::zero(self.num_vars),
            GateOp::Const1 => TruthTable::one(self.num_vars),
            GateOp::Input(i) => TruthTable::var(self.num_vars, i),
            GateOp::Not(a) => self.tts[a].bit_not(),
            GateOp::Nor2(a, b) => self.tts[a].bit_nor(&self.tts[b]),
            GateOp::And2(a, b) => self.tts[a].bit_and(&self.tts[b]),
            GateOp::Or2(a, b) => self.tts[a].bit_or(&self.tts[b]),
            GateOp::Xor2(a, b) => self.tts[a].bit_xor(&self.tts[b]),
            GateOp::Mux2(s, a, b) => self.tts[s].bit_mux(&self.tts[a], &self.tts[b]),
        }
    }

    /// Raw insertion without simplification or structural dedup (used for preserving
    /// over-parameterized initial circuits or explicit `fanout = 1` tree formulas).
    pub fn add_gate_raw(&mut self, op: GateOp) -> usize {
        match op {
            GateOp::Const0 => return Self::CONST0_ID,
            GateOp::Const1 => return Self::CONST1_ID,
            GateOp::Input(i) => return self.input_id(i as usize),
            _ => {}
        }
        let tt = self.eval_op_tt(op);
        let id = self.nodes.len();
        self.nodes.push(op);
        self.tts.push(tt);
        id
    }

    /// Structural-hashed + local algebraic simplification insertion.
    pub fn add_gate(&mut self, op: GateOp) -> usize {
        let canon = op.canonicalize();
        match canon {
            GateOp::Const0 => return Self::CONST0_ID,
            GateOp::Const1 => return Self::CONST1_ID,
            GateOp::Input(i) => return self.input_id(i as usize),
            GateOp::Not(a) => {
                if a == Self::CONST0_ID {
                    return Self::CONST1_ID;
                }
                if a == Self::CONST1_ID {
                    return Self::CONST0_ID;
                }
                if let GateOp::Not(x) = self.nodes[a] {
                    return x;
                }
            }
            GateOp::Nor2(a, b) => {
                if a == Self::CONST1_ID || b == Self::CONST1_ID {
                    return Self::CONST0_ID;
                }
                if a == Self::CONST0_ID && b == Self::CONST0_ID {
                    return Self::CONST1_ID;
                }
                if a == Self::CONST0_ID {
                    return self.add_gate(GateOp::Not(b));
                }
                if b == Self::CONST0_ID {
                    return self.add_gate(GateOp::Not(a));
                }
                if a == b {
                    return self.add_gate(GateOp::Not(a));
                }
            }
            GateOp::And2(a, b) => {
                if a == Self::CONST0_ID || b == Self::CONST0_ID {
                    return Self::CONST0_ID;
                }
                if a == Self::CONST1_ID {
                    return b;
                }
                if b == Self::CONST1_ID {
                    return a;
                }
                if a == b {
                    return a;
                }
                if self.nodes[a] == GateOp::Not(b) || self.nodes[b] == GateOp::Not(a) {
                    return Self::CONST0_ID;
                }
            }
            GateOp::Or2(a, b) => {
                if a == Self::CONST1_ID || b == Self::CONST1_ID {
                    return Self::CONST1_ID;
                }
                if a == Self::CONST0_ID {
                    return b;
                }
                if b == Self::CONST0_ID {
                    return a;
                }
                if a == b {
                    return a;
                }
                if self.nodes[a] == GateOp::Not(b) || self.nodes[b] == GateOp::Not(a) {
                    return Self::CONST1_ID;
                }
            }
            GateOp::Xor2(a, b) => {
                if a == Self::CONST0_ID {
                    return b;
                }
                if b == Self::CONST0_ID {
                    return a;
                }
                if a == Self::CONST1_ID {
                    return self.add_gate(GateOp::Not(b));
                }
                if b == Self::CONST1_ID {
                    return self.add_gate(GateOp::Not(a));
                }
                if a == b {
                    return Self::CONST0_ID;
                }
                if self.nodes[a] == GateOp::Not(b) || self.nodes[b] == GateOp::Not(a) {
                    return Self::CONST1_ID;
                }
            }
            GateOp::Mux2(s, a, b) => {
                if s == Self::CONST1_ID {
                    return a;
                }
                if s == Self::CONST0_ID {
                    return b;
                }
                if a == b {
                    return a;
                }
                if a == Self::CONST1_ID && b == Self::CONST0_ID {
                    return s;
                }
                if a == Self::CONST0_ID && b == Self::CONST1_ID {
                    return self.add_gate(GateOp::Not(s));
                }
                if let GateOp::Not(ns) = self.nodes[s] {
                    return self.add_gate(GateOp::Mux2(ns, b, a));
                }
            }
        }

        if let Some(&existing) = self.strash.get(&canon) {
            return existing;
        }
        let tt = self.eval_op_tt(canon);
        if tt.is_zero() {
            return Self::CONST0_ID;
        }
        if tt.is_one() {
            return Self::CONST1_ID;
        }
        for i in 0..(self.num_vars as usize) {
            let inp = self.input_id(i);
            if tt == self.tts[inp] {
                return inp;
            }
        }

        let id = self.nodes.len();
        self.nodes.push(canon);
        self.tts.push(tt);
        self.strash.insert(canon, id);
        id
    }

    /// Verify 100% bit-exact truth-table Logical Equivalence (`LEC`) against target outputs.
    pub fn verify_lec(&self, expected: &[TruthTable]) -> bool {
        if self.outputs.len() != expected.len() {
            return false;
        }
        for (i, &out_id) in self.outputs.iter().enumerate() {
            if self.tts[out_id] != expected[i] {
                return false;
            }
        }
        true
    }

    /// Return topological list of live node IDs reachable from `self.outputs`.
    pub fn live_nodes(&self) -> Vec<usize> {
        let mut visited = vec![false; self.nodes.len()];
        let mut order = Vec::new();
        fn dfs(net: &Netlist, u: usize, visited: &mut [bool], order: &mut Vec<usize>) {
            if visited[u] {
                return;
            }
            visited[u] = true;
            for fin in net.nodes[u].fanins().into_iter().flatten() {
                dfs(net, fin, visited, order);
            }
            order.push(u);
        }
        for &out in &self.outputs {
            dfs(self, out, &mut visited, &mut order);
        }
        order
    }

    /// Dead-code elimination + topological compaction.
    /// If `lec_merge` is true, merges internal nodes that compute the exact same `TruthTable`!
    /// If `raw_keep` is true, preserves unsimplified redundant structures (only strips unreachable nodes).
    pub fn compact(&self, lec_merge: bool, raw_keep: bool) -> Netlist {
        let mut clean = Netlist::new(
            &self.name,
            self.input_names.clone(),
            self.output_names.clone(),
        );
        let live = self.live_nodes();
        let mut remap = FxHashMap::default();
        remap.insert(Self::CONST0_ID, Self::CONST0_ID);
        remap.insert(Self::CONST1_ID, Self::CONST1_ID);
        for i in 0..(self.num_vars as usize) {
            remap.insert(self.input_id(i), clean.input_id(i));
        }

        let mut tt_to_id: FxHashMap<TruthTable, usize> = FxHashMap::default();
        if lec_merge {
            tt_to_id.insert(clean.tts[Self::CONST0_ID], Self::CONST0_ID);
            tt_to_id.insert(clean.tts[Self::CONST1_ID], Self::CONST1_ID);
            for i in 0..(self.num_vars as usize) {
                let id = clean.input_id(i);
                tt_to_id.insert(clean.tts[id], id);
            }
        }

        for u in live {
            if remap.contains_key(&u) {
                continue;
            }
            let mapped_op = match self.nodes[u] {
                GateOp::Const0 => GateOp::Const0,
                GateOp::Const1 => GateOp::Const1,
                GateOp::Input(i) => GateOp::Input(i),
                GateOp::Not(a) => GateOp::Not(remap[&a]),
                GateOp::Nor2(a, b) => GateOp::Nor2(remap[&a], remap[&b]),
                GateOp::And2(a, b) => GateOp::And2(remap[&a], remap[&b]),
                GateOp::Or2(a, b) => GateOp::Or2(remap[&a], remap[&b]),
                GateOp::Xor2(a, b) => GateOp::Xor2(remap[&a], remap[&b]),
                GateOp::Mux2(s, a, b) => GateOp::Mux2(remap[&s], remap[&a], remap[&b]),
            };

            let new_id = if raw_keep {
                clean.add_gate_raw(mapped_op)
            } else {
                let candidate_tt = clean.eval_op_tt(mapped_op);
                if lec_merge {
                    if let Some(&existing_id) = tt_to_id.get(&candidate_tt) {
                        existing_id
                    } else {
                        let id = clean.add_gate(mapped_op);
                        tt_to_id.entry(clean.tts[id]).or_insert(id);
                        id
                    }
                } else {
                    clean.add_gate(mapped_op)
                }
            };
            remap.insert(u, new_id);
        }

        clean.outputs = self.outputs.iter().map(|o| remap[o]).collect();
        clean
    }

    /// Explicitly unroll DAG into an equivalent `fanout = 1` Single-Part Tree Formula Netlist
    /// (every internal gate has `fanout == 1`, zero shared internal wires `D = \emptyset`).
    pub fn unroll_to_tree_formula(&self) -> Netlist {
        let mut tree = Netlist::new(
            &self.name,
            self.input_names.clone(),
            self.output_names.clone(),
        );
        fn build_tree(src: &Netlist, dst: &mut Netlist, u: usize) -> usize {
            match src.nodes[u] {
                GateOp::Const0 => Netlist::CONST0_ID,
                GateOp::Const1 => Netlist::CONST1_ID,
                GateOp::Input(i) => dst.input_id(i as usize),
                GateOp::Not(a) => {
                    // Collapse double negation when unrolling formula
                    if let GateOp::Not(x) = src.nodes[a] {
                        return build_tree(src, dst, x);
                    }
                    let ca = build_tree(src, dst, a);
                    dst.add_gate_raw(GateOp::Not(ca))
                }
                GateOp::Nor2(a, b) => {
                    let ca = build_tree(src, dst, a);
                    let cb = build_tree(src, dst, b);
                    dst.add_gate_raw(GateOp::Nor2(ca, cb))
                }
                GateOp::And2(a, b) => {
                    let ca = build_tree(src, dst, a);
                    let cb = build_tree(src, dst, b);
                    dst.add_gate_raw(GateOp::And2(ca, cb))
                }
                GateOp::Or2(a, b) => {
                    let ca = build_tree(src, dst, a);
                    let cb = build_tree(src, dst, b);
                    dst.add_gate_raw(GateOp::Or2(ca, cb))
                }
                GateOp::Xor2(a, b) => {
                    let ca = build_tree(src, dst, a);
                    let cb = build_tree(src, dst, b);
                    dst.add_gate_raw(GateOp::Xor2(ca, cb))
                }
                GateOp::Mux2(s, a, b) => {
                    let cs = build_tree(src, dst, s);
                    let ca = build_tree(src, dst, a);
                    let cb = build_tree(src, dst, b);
                    dst.add_gate_raw(GateOp::Mux2(cs, ca, cb))
                }
            }
        }
        let outs: Vec<usize> = self
            .outputs
            .iter()
            .map(|&o| build_tree(self, &mut tree, o))
            .collect();
        tree.outputs = outs;
        tree
    }

    /// Compute full DAG & Tree-Formula metrics on live cone.
    pub fn metrics(&self) -> CircuitMetrics {
        let live = self.live_nodes();
        let mut live_set = FxHashSet::default();
        for &u in &live {
            live_set.insert(u);
        }

        let mut fanout = vec![0usize; self.nodes.len()];
        let mut depth = vec![0usize; self.nodes.len()];
        let mut tree_leaves = vec![0usize; self.nodes.len()];
        let mut tree_bin = vec![0usize; self.nodes.len()];
        let mut tree_ops = vec![0usize; self.nodes.len()];

        let mut m = CircuitMetrics::default();

        for &u in &live {
            match self.nodes[u] {
                GateOp::Const0 | GateOp::Const1 | GateOp::Input(_) => {
                    depth[u] = 0;
                    tree_leaves[u] = 1;
                    tree_bin[u] = 0;
                    tree_ops[u] = 0;
                }
                GateOp::Not(a) => {
                    fanout[a] += 1;
                    depth[u] = depth[a] + 1;
                    m.total_gates += 1;
                    m.not_count += 1;
                    // Collapse Not(Not(x)) in virtual formula leaf/op count if present, else +1 op
                    if let GateOp::Not(x) = self.nodes[a] {
                        tree_leaves[u] = tree_leaves[x];
                        tree_bin[u] = tree_bin[x];
                        tree_ops[u] = tree_ops[x];
                    } else {
                        tree_leaves[u] = tree_leaves[a];
                        tree_bin[u] = tree_bin[a];
                        tree_ops[u] = tree_ops[a] + 1;
                    }
                }
                GateOp::Nor2(a, b) => {
                    fanout[a] += 1;
                    fanout[b] += 1;
                    depth[u] = depth[a].max(depth[b]) + 1;
                    m.total_gates += 1;
                    m.binary_gates += 1;
                    m.two_input_equiv_gates += 1;
                    m.nor_count += 1;
                    tree_leaves[u] = tree_leaves[a] + tree_leaves[b];
                    tree_bin[u] = tree_bin[a] + tree_bin[b] + 1;
                    tree_ops[u] = tree_ops[a] + tree_ops[b] + 1;
                }
                GateOp::And2(a, b) => {
                    fanout[a] += 1;
                    fanout[b] += 1;
                    depth[u] = depth[a].max(depth[b]) + 1;
                    m.total_gates += 1;
                    m.binary_gates += 1;
                    m.two_input_equiv_gates += 1;
                    m.and_count += 1;
                    tree_leaves[u] = tree_leaves[a] + tree_leaves[b];
                    tree_bin[u] = tree_bin[a] + tree_bin[b] + 1;
                    tree_ops[u] = tree_ops[a] + tree_ops[b] + 1;
                }
                GateOp::Or2(a, b) => {
                    fanout[a] += 1;
                    fanout[b] += 1;
                    depth[u] = depth[a].max(depth[b]) + 1;
                    m.total_gates += 1;
                    m.binary_gates += 1;
                    m.two_input_equiv_gates += 1;
                    m.or_count += 1;
                    tree_leaves[u] = tree_leaves[a] + tree_leaves[b];
                    tree_bin[u] = tree_bin[a] + tree_bin[b] + 1;
                    tree_ops[u] = tree_ops[a] + tree_ops[b] + 1;
                }
                GateOp::Xor2(a, b) => {
                    fanout[a] += 1;
                    fanout[b] += 1;
                    depth[u] = depth[a].max(depth[b]) + 1;
                    m.total_gates += 1;
                    m.binary_gates += 1;
                    m.two_input_equiv_gates += 1;
                    m.xor_count += 1;
                    tree_leaves[u] = tree_leaves[a] + tree_leaves[b];
                    tree_bin[u] = tree_bin[a] + tree_bin[b] + 1;
                    tree_ops[u] = tree_ops[a] + tree_ops[b] + 1;
                }
                GateOp::Mux2(s, a, b) => {
                    fanout[s] += 1;
                    fanout[a] += 1;
                    fanout[b] += 1;
                    depth[u] = depth[s].max(depth[a]).max(depth[b]) + 1;
                    m.total_gates += 1;
                    m.two_input_equiv_gates += 2;
                    m.mux_count += 1;
                    tree_leaves[u] = tree_leaves[s] + tree_leaves[a] + tree_leaves[b];
                    tree_bin[u] = tree_bin[s] + tree_bin[a] + tree_bin[b] + 2;
                    tree_ops[u] = tree_ops[s] + tree_ops[a] + tree_ops[b] + 1;
                }
            }
        }

        for &out in &self.outputs {
            fanout[out] += 1;
            m.depth = m.depth.max(depth[out]);
            m.formula_leaves += tree_leaves[out];
            m.formula_binary_gates += tree_bin[out];
            m.formula_total_ops += tree_ops[out];
        }

        for &u in &live {
            if self.nodes[u].is_gate() {
                m.max_internal_fanout = m.max_internal_fanout.max(fanout[u]);
                if fanout[u] >= 2 {
                    m.shared_wires += 1;
                }
            }
        }

        m
    }

    /// Emit standard synthesizable IEEE-1364 / Verilog-2001 RTL (`.v`).
    pub fn to_verilog(&self, module_name: &str) -> String {
        let live = self.live_nodes();
        let m = self.metrics();

        let mut wire_names: FxHashMap<usize, String> = FxHashMap::default();
        wire_names.insert(Self::CONST0_ID, "1'b0".to_string());
        wire_names.insert(Self::CONST1_ID, "1'b1".to_string());
        for (i, name) in self.input_names.iter().enumerate() {
            wire_names.insert(self.input_id(i), name.clone());
        }

        let mut internal_wires = Vec::new();
        let mut w_idx = 0usize;
        for &u in &live {
            if self.nodes[u].is_gate() {
                let wname = format!("w{}", w_idx);
                w_idx += 1;
                wire_names.insert(u, wname.clone());
                internal_wires.push((u, wname));
            }
        }

        let mut out = String::with_capacity(1024);
        out.push_str(&format!(
            "// Generated by Sim Boolean/RTL Synthesis Engine\n\
             // total_gates={} binary_gates={} two_in_equiv={} AND={} OR={} XOR={} NOT={} NOR={} MUX={} depth={} shared_wires={}\n",
            m.total_gates,
            m.binary_gates,
            m.two_input_equiv_gates,
            m.and_count,
            m.or_count,
            m.xor_count,
            m.not_count,
            m.nor_count,
            m.mux_count,
            m.depth,
            m.shared_wires
        ));
        out.push_str(&format!("module {} (\n", module_name));

        let total_ports = self.input_names.len() + self.output_names.len();
        let mut p_idx = 0usize;
        for inp in &self.input_names {
            p_idx += 1;
            let comma = if p_idx < total_ports { "," } else { "" };
            out.push_str(&format!("  input  wire {}{}\n", inp, comma));
        }
        for out_name in &self.output_names {
            p_idx += 1;
            let comma = if p_idx < total_ports { "," } else { "" };
            out.push_str(&format!("  output wire {}{}\n", out_name, comma));
        }
        out.push_str(");\n");

        if !internal_wires.is_empty() {
            for (_, wname) in &internal_wires {
                out.push_str(&format!("  wire {};\n", wname));
            }
            out.push('\n');
        }

        for (u, wname) in &internal_wires {
            let expr = match self.nodes[*u] {
                GateOp::Not(a) => format!("~{}", wire_names[&a]),
                GateOp::Nor2(a, b) => format!("~({} | {})", wire_names[&a], wire_names[&b]),
                GateOp::And2(a, b) => format!("{} & {}", wire_names[&a], wire_names[&b]),
                GateOp::Or2(a, b) => format!("{} | {}", wire_names[&a], wire_names[&b]),
                GateOp::Xor2(a, b) => format!("{} ^ {}", wire_names[&a], wire_names[&b]),
                GateOp::Mux2(s, a, b) => {
                    format!("{} ? {} : {}", wire_names[&s], wire_names[&a], wire_names[&b])
                }
                _ => unreachable!(),
            };
            out.push_str(&format!("  assign {} = {};\n", wname, expr));
        }

        out.push('\n');
        for (i, out_name) in self.output_names.iter().enumerate() {
            let driver = &wire_names[&self.outputs[i]];
            out.push_str(&format!("  assign {} = {};\n", out_name, driver));
        }
        out.push_str("endmodule\n");
        out
    }

    /// Serialize complete netlist & metrics as a clean JSON object string.
    pub fn to_json(&self) -> String {
        let live = self.live_nodes();
        let m = self.metrics();

        let mut node_names: FxHashMap<usize, String> = FxHashMap::default();
        node_names.insert(Self::CONST0_ID, "0".to_string());
        node_names.insert(Self::CONST1_ID, "1".to_string());
        for (i, name) in self.input_names.iter().enumerate() {
            node_names.insert(self.input_id(i), name.clone());
        }

        let mut gates_json = Vec::new();
        let mut g_idx = 0usize;
        for &u in &live {
            if self.nodes[u].is_gate() {
                let wname = format!("g{}", g_idx);
                g_idx += 1;
                let args: Vec<String> = self.nodes[u]
                    .fanins()
                    .into_iter()
                    .flatten()
                    .map(|fin| format!("\"{}\"", node_names[&fin]))
                    .collect();
                gates_json.push(format!(
                    "{{\"wire\": \"{}\", \"op\": \"{}\", \"args\": [{}]}}",
                    wname,
                    self.nodes[u].op_name(),
                    args.join(", ")
                ));
                node_names.insert(u, wname);
            }
        }

        let inputs_str: Vec<String> = self
            .input_names
            .iter()
            .map(|s| format!("\"{}\"", s))
            .collect();
        let outputs_str: Vec<String> = self
            .output_names
            .iter()
            .enumerate()
            .map(|(i, name)| {
                format!(
                    "{{\"name\": \"{}\", \"driver\": \"{}\", \"tt_hex\": \"{}\"}}",
                    name,
                    node_names[&self.outputs[i]],
                    self.tts[self.outputs[i]].to_hex_string()
                )
            })
            .collect();

        format!(
            "{{\n\
               \"name\": \"{}\",\n\
               \"num_inputs\": {},\n\
               \"inputs\": [{}],\n\
               \"outputs\": [{}],\n\
               \"metrics\": {{\n\
                 \"total_gates\": {},\n\
                 \"binary_gates\": {},\n\
                 \"two_input_equiv_gates\": {},\n\
                 \"not_count\": {},\n\
                 \"nor_count\": {},\n\
                 \"and_count\": {},\n\
                 \"or_count\": {},\n\
                 \"xor_count\": {},\n\
                 \"mux_count\": {},\n\
                 \"depth\": {},\n\
                 \"shared_wires\": {},\n\
                 \"max_internal_fanout\": {},\n\
                 \"formula_leaves\": {},\n\
                 \"formula_binary_gates\": {},\n\
                 \"formula_total_ops\": {}\n\
               }},\n\
               \"gates\": [\n        {}\n      ]\n\
             }}",
            self.name,
            self.num_vars,
            inputs_str.join(", "),
            outputs_str.join(", "),
            m.total_gates,
            m.binary_gates,
            m.two_input_equiv_gates,
            m.not_count,
            m.nor_count,
            m.and_count,
            m.or_count,
            m.xor_count,
            m.mux_count,
            m.depth,
            m.shared_wires,
            m.max_internal_fanout,
            m.formula_leaves,
            m.formula_binary_gates,
            m.formula_total_ops,
            gates_json.join(",\n        ")
        )
    }
}
