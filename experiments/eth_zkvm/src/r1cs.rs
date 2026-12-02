//! R1CS Quadratic Constraint Minimization for Lean Ethereum (`RV32IM` / `leanISA` / `Poseidon2` / `Keccak`)
//! over exact KoalaBear (`p = 2^31 - 2^24 + 1`) and BabyBear (`p = 2^31 - 2^27 + 1`) prime fields.
//!
//! Zero opcode-mux templates, zero hardcoded Shannon trees, zero domain-specific rules:
//! uses only universal commutative-algebra rewrites governed by Rissanen Two-Part MDL.

use std::collections::{BTreeMap, HashMap, HashSet};
use crate::rng::{
    fp_add, fp_from_i64, fp_inv, fp_mul, fp_neg, fp_sub, fp_to_pretty, fp_to_small_i64, SplitMix64,
    BABYBEAR_P, KOALABEAR_P,
};

pub const COST_PER_CONSTRAINT: f64 = 20.0;
pub const COST_PER_R1CS_NNZ: f64 = 0.05;

#[derive(Clone, Debug)]
pub enum Ast {
    Const(i64),
    Var(usize),
    Add(Box<Ast>, Box<Ast>),
    Sub(Box<Ast>, Box<Ast>),
    Mul(Box<Ast>, Box<Ast>),
}

impl Ast {
    pub fn c(v: i64) -> Self {
        Ast::Const(v)
    }
    pub fn v(idx: usize) -> Self {
        Ast::Var(idx)
    }
    pub fn add(a: Ast, b: Ast) -> Self {
        Ast::Add(Box::new(a), Box::new(b))
    }
    pub fn sub(a: Ast, b: Ast) -> Self {
        Ast::Sub(Box::new(a), Box::new(b))
    }
    pub fn mul(a: Ast, b: Ast) -> Self {
        Ast::Mul(Box::new(a), Box::new(b))
    }

    pub fn eval(&self, inputs: &[u64], p: u64) -> u64 {
        match self {
            Ast::Const(c) => fp_from_i64(*c, p),
            Ast::Var(i) => inputs[*i] % p,
            Ast::Add(a, b) => fp_add(a.eval(inputs, p), b.eval(inputs, p), p),
            Ast::Sub(a, b) => fp_sub(a.eval(inputs, p), b.eval(inputs, p), p),
            Ast::Mul(a, b) => fp_mul(a.eval(inputs, p), b.eval(inputs, p), p),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Term {
    Input(usize),
    Prod(usize),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LinForm {
    pub const_term: u64,
    pub terms: Vec<(Term, u64)>,
}

impl LinForm {
    pub fn zero() -> Self {
        Self {
            const_term: 0,
            terms: Vec::new(),
        }
    }

    pub fn constant(c: u64, p: u64) -> Self {
        Self {
            const_term: c % p,
            terms: Vec::new(),
        }
    }

    pub fn single_term(t: Term, c: u64, p: u64) -> Self {
        let c = c % p;
        if c == 0 {
            Self::zero()
        } else {
            Self {
                const_term: 0,
                terms: vec![(t, c)],
            }
        }
    }

    pub fn is_zero(&self) -> bool {
        self.const_term == 0 && self.terms.is_empty()
    }

    pub fn is_const(&self) -> bool {
        self.terms.is_empty()
    }

    pub fn num_components(&self) -> usize {
        usize::from(self.const_term != 0) + self.terms.len()
    }

    pub fn scale(&self, factor: u64, p: u64) -> Self {
        let factor = factor % p;
        if factor == 0 {
            return Self::zero();
        }
        if factor == 1 {
            return self.clone();
        }
        let const_term = fp_mul(self.const_term, factor, p);
        let mut terms = Vec::with_capacity(self.terms.len());
        for &(t, c) in &self.terms {
            let nc = fp_mul(c, factor, p);
            if nc != 0 {
                terms.push((t, nc));
            }
        }
        Self { const_term, terms }
    }

    pub fn add(&self, rhs: &LinForm, p: u64) -> Self {
        self.add_scaled(rhs, 1, p)
    }

    pub fn sub(&self, rhs: &LinForm, p: u64) -> Self {
        self.add_scaled(rhs, p - 1, p)
    }

    pub fn add_scaled(&self, rhs: &LinForm, rhs_scale: u64, p: u64) -> Self {
        let rhs_scale = rhs_scale % p;
        if rhs_scale == 0 {
            return self.clone();
        }
        let const_term = fp_add(self.const_term, fp_mul(rhs.const_term, rhs_scale, p), p);
        let mut terms = Vec::with_capacity(self.terms.len() + rhs.terms.len());
        let (mut i, mut j) = (0, 0);
        while i < self.terms.len() && j < rhs.terms.len() {
            let (ti, ci) = self.terms[i];
            let (tj, cj) = rhs.terms[j];
            if ti < tj {
                terms.push((ti, ci));
                i += 1;
            } else if tj < ti {
                let sc = fp_mul(cj, rhs_scale, p);
                if sc != 0 {
                    terms.push((tj, sc));
                }
                j += 1;
            } else {
                let sum = fp_add(ci, fp_mul(cj, rhs_scale, p), p);
                if sum != 0 {
                    terms.push((ti, sum));
                }
                i += 1;
                j += 1;
            }
        }
        while i < self.terms.len() {
            terms.push(self.terms[i]);
            i += 1;
        }
        while j < rhs.terms.len() {
            let (tj, cj) = rhs.terms[j];
            let sc = fp_mul(cj, rhs_scale, p);
            if sc != 0 {
                terms.push((tj, sc));
            }
            j += 1;
        }
        Self { const_term, terms }
    }

    pub fn normalize_monic(&self, p: u64) -> (u64, LinForm) {
        debug_assert!(!self.terms.is_empty());
        let lead = self.terms[0].1;
        if lead == 1 {
            (1, self.clone())
        } else {
            let inv = fp_inv(lead, p);
            (lead, self.scale(inv, p))
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ProdGate {
    pub left: LinForm,
    pub right: LinForm,
}

#[derive(Clone, Debug)]
pub struct R1csArena {
    pub p: u64,
    pub gates: Vec<ProdGate>,
    gate_map: HashMap<ProdGate, usize>,
}

impl R1csArena {
    pub fn new(p: u64) -> Self {
        Self {
            p,
            gates: Vec::new(),
            gate_map: HashMap::new(),
        }
    }

    /// Multiply two `LinForm`s with full sign/scalar monic normalization and commutative sorting.
    pub fn mul(&mut self, a: &LinForm, b: &LinForm) -> LinForm {
        let p = self.p;
        if a.is_zero() || b.is_zero() {
            return LinForm::zero();
        }
        if a.is_const() {
            return b.scale(a.const_term, p);
        }
        if b.is_const() {
            return a.scale(b.const_term, p);
        }
        let (ca, ma) = a.normalize_monic(p);
        let (cb, mb) = b.normalize_monic(p);
        let scale = fp_mul(ca, cb, p);
        let (left, right) = if ma <= mb { (ma, mb) } else { (mb, ma) };
        let gate = ProdGate { left, right };
        let id = if let Some(&existing) = self.gate_map.get(&gate) {
            existing
        } else {
            let nid = self.gates.len();
            self.gates.push(gate.clone());
            self.gate_map.insert(gate, nid);
            nid
        };
        LinForm::single_term(Term::Prod(id), scale, p)
    }

    pub fn lower_ast(&mut self, ast: &Ast) -> LinForm {
        let p = self.p;
        match ast {
            Ast::Const(c) => LinForm::constant(fp_from_i64(*c, p), p),
            Ast::Var(i) => LinForm::single_term(Term::Input(*i), 1, p),
            Ast::Add(a, b) => {
                let la = self.lower_ast(a);
                let lb = self.lower_ast(b);
                la.add(&lb, p)
            }
            Ast::Sub(a, b) => {
                let la = self.lower_ast(a);
                let lb = self.lower_ast(b);
                la.sub(&lb, p)
            }
            Ast::Mul(a, b) => {
                let la = self.lower_ast(a);
                let lb = self.lower_ast(b);
                self.mul(&la, &lb)
            }
        }
    }

    pub fn reachable_gates(&self, roots: &[LinForm]) -> Vec<usize> {
        let mut visited = HashSet::new();
        let mut order = Vec::new();
        fn dfs(arena: &R1csArena, lf: &LinForm, visited: &mut HashSet<usize>, order: &mut Vec<usize>) {
            for &(t, _) in &lf.terms {
                if let Term::Prod(gid) = t {
                    if visited.insert(gid) {
                        let g = &arena.gates[gid];
                        dfs(arena, &g.left, visited, order);
                        dfs(arena, &g.right, visited, order);
                        order.push(gid);
                    }
                }
            }
        }
        for r in roots {
            dfs(self, r, &mut visited, &mut order);
        }
        order
    }

    pub fn subst_gate_global(
        &mut self,
        roots: &[LinForm],
        target_gid: usize,
        replacement: &LinForm,
    ) -> Vec<LinForm> {
        let p = self.p;
        let reachable = self.reachable_gates(roots);
        if !reachable.contains(&target_gid) {
            return roots.to_vec();
        }
        let mut gate_subst: HashMap<usize, LinForm> = HashMap::new();
        gate_subst.insert(target_gid, replacement.clone());

        let apply_lf = |lf: &LinForm, gate_subst: &HashMap<usize, LinForm>| -> LinForm {
            let mut out = LinForm::constant(lf.const_term, p);
            for &(t, c) in &lf.terms {
                match t {
                    Term::Input(i) => {
                        out = out.add(&LinForm::single_term(Term::Input(i), c, p), p);
                    }
                    Term::Prod(gid) => {
                        if let Some(rep) = gate_subst.get(&gid) {
                            out = out.add_scaled(rep, c, p);
                        } else {
                            out = out.add(&LinForm::single_term(Term::Prod(gid), c, p), p);
                        }
                    }
                }
            }
            out
        };

        for &gid in &reachable {
            if gid <= target_gid {
                continue;
            }
            let g = self.gates[gid].clone();
            let nl = apply_lf(&g.left, &gate_subst);
            let nr = apply_lf(&g.right, &gate_subst);
            if nl != g.left || nr != g.right {
                let new_prod = self.mul(&nl, &nr);
                gate_subst.insert(gid, new_prod);
            }
        }

        roots.iter().map(|r| apply_lf(r, &gate_subst)).collect()
    }
}

#[derive(Clone, Debug)]
pub struct R1csSystem {
    pub prime: u64,
    pub num_inputs: usize,
    pub num_outputs: usize,
    pub num_witness: usize,
    pub output_cols: Vec<usize>,
    pub witness_names: Vec<String>,
    pub solve_col: Vec<usize>,
    pub a_rows: Vec<Vec<(usize, u64)>>,
    pub b_rows: Vec<Vec<(usize, u64)>>,
    pub c_rows: Vec<Vec<(usize, u64)>>,
    pub mdl_cost: f64,
    pub formulas_human: Vec<String>,
}

impl R1csSystem {
    pub fn num_constraints(&self) -> usize {
        self.a_rows.len()
    }

    pub fn nnz(&self) -> usize {
        self.a_rows.iter().map(|r| r.len()).sum::<usize>()
            + self.b_rows.iter().map(|r| r.len()).sum::<usize>()
            + self.c_rows.iter().map(|r| r.len()).sum::<usize>()
    }

    pub fn execute_and_verify(&self, inputs: &[u64]) -> Result<Vec<u64>, String> {
        let p = self.prime;
        if inputs.len() != self.num_inputs {
            return Err("input length mismatch".to_string());
        }
        let mut w = vec![0u64; self.num_witness];
        let mut assigned = vec![false; self.num_witness];
        w[0] = 1;
        assigned[0] = true;
        for (i, &val) in inputs.iter().enumerate() {
            w[1 + i] = val % p;
            assigned[1 + i] = true;
        }

        let dot_known = |row: &[(usize, u64)], w: &[u64], assigned: &[bool]| -> Result<u64, String> {
            let mut s = 0u64;
            for &(col, coeff) in row {
                if !assigned[col] {
                    return Err(format!("unassigned column {} in A/B row", col));
                }
                s = fp_add(s, fp_mul(coeff, w[col], p), p);
            }
            Ok(s)
        };

        for r in 0..self.num_constraints() {
            let aval = dot_known(&self.a_rows[r], &w, &assigned)?;
            let bval = dot_known(&self.b_rows[r], &w, &assigned)?;
            let prod = fp_mul(aval, bval, p);

            let scol = self.solve_col[r];
            let mut c_known = 0u64;
            let mut s_coeff = 0u64;
            for &(col, coeff) in &self.c_rows[r] {
                if col == scol {
                    s_coeff = coeff;
                } else {
                    if !assigned[col] {
                        return Err(format!("row {} unassigned non-pivot col {}", r, col));
                    }
                    c_known = fp_add(c_known, fp_mul(coeff, w[col], p), p);
                }
            }
            if s_coeff == 0 {
                return Err(format!("row {} zero pivot on col {}", r, scol));
            }
            w[scol] = fp_mul(fp_sub(prod, c_known, p), fp_inv(s_coeff, p), p);
            assigned[scol] = true;

            let c_full = dot_known(&self.c_rows[r], &w, &assigned)?;
            if prod != c_full {
                return Err(format!("R1CS constraint {} failed!", r));
            }
        }

        let mut outs = Vec::with_capacity(self.num_outputs);
        for &ocol in &self.output_cols {
            if !assigned[ocol] {
                return Err(format!("output col {} never assigned", ocol));
            }
            outs.push(w[ocol]);
        }
        Ok(outs)
    }
}

pub fn format_sparse_row(row: &[(usize, u64)], names: &[String], p: u64) -> String {
    if row.is_empty() {
        return "0".to_string();
    }
    let mut parts = Vec::new();
    for (idx, &(col, coeff)) in row.iter().enumerate() {
        let name = &names[col];
        let small = fp_to_small_i64(coeff, p, 200_000);
        if col == 0 {
            let s = fp_to_pretty(coeff, p);
            if idx == 0 {
                parts.push(s);
            } else if let Some(v) = small {
                if v < 0 {
                    parts.push(format!("- {}", -v));
                } else {
                    parts.push(format!("+ {}", v));
                }
            } else {
                parts.push(format!("+ {}", s));
            }
        } else if let Some(v) = small {
            if idx == 0 {
                if v == 1 {
                    parts.push(name.clone());
                } else if v == -1 {
                    parts.push(format!("-{}", name));
                } else {
                    parts.push(format!("{}*{}", v, name));
                }
            } else if v == 1 {
                parts.push(format!("+ {}", name));
            } else if v == -1 {
                parts.push(format!("- {}", name));
            } else if v < 0 {
                parts.push(format!("- {}*{}", -v, name));
            } else {
                parts.push(format!("+ {}*{}", v, name));
            }
        } else {
            let s = fp_to_pretty(coeff, p);
            if idx == 0 {
                parts.push(format!("({})*{}", s, name));
            } else {
                parts.push(format!("+ ({})*{}", s, name));
            }
        }
    }
    parts.join(" ")
}

pub fn compile_gates_to_r1cs(
    p: u64,
    num_inputs: usize,
    input_names: &[String],
    output_names: &[String],
    raw_gates: &[(LinForm, LinForm)],
    outputs: &[LinForm],
) -> R1csSystem {
    let k = raw_gates.len();
    let m = outputs.len();

    let mut deps: Vec<HashSet<usize>> = vec![HashSet::new(); k];
    for (idx, (l, r)) in raw_gates.iter().enumerate() {
        for &(t, _) in l.terms.iter().chain(r.terms.iter()) {
            if let Term::Prod(pg) = t {
                deps[idx].insert(pg);
                let sub = deps[pg].clone();
                deps[idx].extend(sub);
            }
        }
    }

    let mut out_gates: Vec<Vec<(usize, u64)>> = Vec::with_capacity(m);
    for out in outputs {
        let mut gs = Vec::new();
        for &(t, c) in &out.terms {
            if let Term::Prod(pg) = t {
                gs.push((pg, c));
            }
        }
        out_gates.push(gs);
    }

    let mut pivot_for_out: Vec<Option<usize>> = vec![None; m];
    fn find_pivots(
        p: u64,
        j: usize,
        m: usize,
        out_gates: &[Vec<(usize, u64)>],
        base_deps: &[HashSet<usize>],
        chosen: &mut Vec<Option<usize>>,
    ) -> bool {
        if j == m {
            let k = base_deps.len();
            let mut adj = vec![Vec::<usize>::new(); k];
            let mut indeg = vec![0usize; k];
            let mut edges = HashSet::new();
            for u in 0..k {
                for &d in &base_deps[u] {
                    if edges.insert((d, u)) {
                        adj[d].push(u);
                        indeg[u] += 1;
                    }
                }
            }
            for (q, piv_opt) in chosen.iter().enumerate() {
                if let Some(piv) = *piv_opt {
                    for &(g, _) in &out_gates[q] {
                        if g != piv && edges.insert((g, piv)) {
                            adj[g].push(piv);
                            indeg[piv] += 1;
                        }
                    }
                }
            }
            let mut queue: Vec<usize> = (0..k).filter(|&i| indeg[i] == 0).collect();
            let mut visited = 0;
            while let Some(u) = queue.pop() {
                visited += 1;
                for &v in &adj[u] {
                    indeg[v] -= 1;
                    if indeg[v] == 0 {
                        queue.push(v);
                    }
                }
            }
            return visited == k;
        }
        let mut ordered_cands: Vec<(usize, u64)> = out_gates[j].iter().rev().copied().collect();
        ordered_cands.sort_by_key(|&(_, coeff)| {
            if coeff == 1 || coeff == p - 1 {
                0usize
            } else if fp_to_small_i64(coeff, p, 200_000).is_some() {
                1usize
            } else {
                2usize
            }
        });
        for (g, _) in ordered_cands {
            if !chosen[..j].contains(&Some(g)) {
                chosen[j] = Some(g);
                if find_pivots(p, j + 1, m, out_gates, base_deps, chosen) {
                    return true;
                }
            }
        }
        false
    }

    let all_pivoted = if m <= 8 {
        find_pivots(p, 0, m, &out_gates, &deps, &mut pivot_for_out)
    } else {
        false
    };
    if !all_pivoted {
        pivot_for_out = vec![None; m];
    }

    let mut adj = vec![Vec::<usize>::new(); k];
    let mut indeg = vec![0usize; k];
    let mut edges = HashSet::new();
    for u in 0..k {
        for &d in &deps[u] {
            if edges.insert((d, u)) {
                adj[d].push(u);
                indeg[u] += 1;
            }
        }
    }
    if all_pivoted {
        for (q, piv_opt) in pivot_for_out.iter().enumerate() {
            if let Some(piv) = *piv_opt {
                for &(g, _) in &out_gates[q] {
                    if g != piv && edges.insert((g, piv)) {
                        adj[g].push(piv);
                        indeg[piv] += 1;
                    }
                }
            }
        }
    }
    let mut topo = Vec::with_capacity(k);
    let mut ready: Vec<usize> = (0..k).filter(|&i| indeg[i] == 0).collect();
    ready.sort_unstable();
    while !ready.is_empty() {
        let u = ready.remove(0);
        topo.push(u);
        for &v in &adj[u] {
            indeg[v] -= 1;
            if indeg[v] == 0 {
                ready.push(v);
                ready.sort_unstable();
            }
        }
    }
    debug_assert_eq!(topo.len(), k);

    let mut gate_is_pivoted_by: Vec<Option<usize>> = vec![None; k];
    for (q, &piv_opt) in pivot_for_out.iter().enumerate() {
        if let Some(piv) = piv_opt {
            gate_is_pivoted_by[piv] = Some(q);
        }
    }

    let mut witness_names = Vec::new();
    witness_names.push("1".to_string());
    for name in input_names {
        witness_names.push(name.clone());
    }
    let mut gate_aux_col: Vec<Option<usize>> = vec![None; k];
    let mut aux_idx = 0;
    for &gid in &topo {
        if gate_is_pivoted_by[gid].is_none() {
            gate_aux_col[gid] = Some(witness_names.len());
            witness_names.push(format!("w{}", aux_idx));
            aux_idx += 1;
        }
    }
    let mut output_cols = Vec::with_capacity(m);
    for name in output_names {
        output_cols.push(witness_names.len());
        witness_names.push(name.clone());
    }
    let num_witness = witness_names.len();

    let mut gate_col_expr: Vec<BTreeMap<usize, u64>> = vec![BTreeMap::new(); k];
    let eval_lf_to_cols = |lf: &LinForm, gate_col_expr: &[BTreeMap<usize, u64>]| -> BTreeMap<usize, u64> {
        let mut map: BTreeMap<usize, u64> = BTreeMap::new();
        if lf.const_term != 0 {
            map.insert(0, lf.const_term);
        }
        for &(t, c) in &lf.terms {
            match t {
                Term::Input(i) => {
                    let col = 1 + i;
                    let nv = fp_add(map.get(&col).copied().unwrap_or(0), c, p);
                    if nv == 0 {
                        map.remove(&col);
                    } else {
                        map.insert(col, nv);
                    }
                }
                Term::Prod(gid) => {
                    for (&col, &gc) in &gate_col_expr[gid] {
                        let nv = fp_add(map.get(&col).copied().unwrap_or(0), fp_mul(c, gc, p), p);
                        if nv == 0 {
                            map.remove(&col);
                        } else {
                            map.insert(col, nv);
                        }
                    }
                }
            }
        }
        map
    };

    let mut a_rows = Vec::new();
    let mut b_rows = Vec::new();
    let mut c_rows = Vec::new();
    let mut solve_col = Vec::new();
    let mut formulas_human = Vec::new();

    for &gid in &topo {
        let (ref l_lf, ref r_lf) = raw_gates[gid];
        let amap = eval_lf_to_cols(l_lf, &gate_col_expr);
        let bmap = eval_lf_to_cols(r_lf, &gate_col_expr);

        let scol = if let Some(q) = gate_is_pivoted_by[gid] {
            let out_lf = &outputs[q];
            let mut alpha = 0u64;
            let mut rest_lf = LinForm::constant(out_lf.const_term, p);
            for &(t, c) in &out_lf.terms {
                if t == Term::Prod(gid) {
                    alpha = c;
                } else {
                    rest_lf.terms.push((t, c));
                }
            }
            let inv_alpha = fp_inv(alpha, p);
            let rest_map = eval_lf_to_cols(&rest_lf, &gate_col_expr);
            let mut gexpr = BTreeMap::new();
            let out_col = output_cols[q];
            gexpr.insert(out_col, inv_alpha);
            for (col, rc) in rest_map {
                let term = fp_neg(fp_mul(rc, inv_alpha, p), p);
                if term != 0 {
                    gexpr.insert(col, term);
                }
            }
            gate_col_expr[gid] = gexpr;
            out_col
        } else {
            let col = gate_aux_col[gid].unwrap();
            let mut gexpr = BTreeMap::new();
            gexpr.insert(col, 1);
            gate_col_expr[gid] = gexpr;
            col
        };

        let cmap = gate_col_expr[gid].clone();
        let a_vec: Vec<(usize, u64)> = amap.into_iter().collect();
        let b_vec: Vec<(usize, u64)> = bmap.into_iter().collect();
        let c_vec: Vec<(usize, u64)> = cmap.into_iter().collect();

        formulas_human.push(format!(
            "({}) * ({}) = {}",
            format_sparse_row(&a_vec, &witness_names, p),
            format_sparse_row(&b_vec, &witness_names, p),
            format_sparse_row(&c_vec, &witness_names, p),
        ));

        a_rows.push(a_vec);
        b_rows.push(b_vec);
        c_rows.push(c_vec);
        solve_col.push(scol);
    }

    if !all_pivoted {
        for (q, out_lf) in outputs.iter().enumerate() {
            let amap = vec![(0usize, 1u64)];
            let bmap: Vec<(usize, u64)> = eval_lf_to_cols(out_lf, &gate_col_expr).into_iter().collect();
            let ocol = output_cols[q];
            let cmap = vec![(ocol, 1u64)];
            formulas_human.push(format!(
                "1 * ({}) = {}",
                format_sparse_row(&bmap, &witness_names, p),
                witness_names[ocol]
            ));
            a_rows.push(amap);
            b_rows.push(bmap);
            c_rows.push(cmap);
            solve_col.push(ocol);
        }
    }

    let mut sys = R1csSystem {
        prime: p,
        num_inputs,
        num_outputs: m,
        num_witness,
        output_cols,
        witness_names,
        solve_col,
        a_rows,
        b_rows,
        c_rows,
        mdl_cost: 0.0,
        formulas_human,
    };
    sys.mdl_cost =
        COST_PER_CONSTRAINT * (sys.num_constraints() as f64) + COST_PER_R1CS_NNZ * (sys.nnz() as f64);
    sys
}

/// Baseline 1: Naive syntax-directed lowering (free affine linear combinations; 1 fresh R1CS gate per Mul).
pub fn compile_naive_r1cs(
    p: u64,
    num_inputs: usize,
    input_names: &[String],
    output_names: &[String],
    asts: &[Ast],
) -> R1csSystem {
    let mut raw_gates: Vec<(LinForm, LinForm)> = Vec::new();
    fn lower_naive(ast: &Ast, p: u64, raw_gates: &mut Vec<(LinForm, LinForm)>) -> LinForm {
        match ast {
            Ast::Const(c) => LinForm::constant(fp_from_i64(*c, p), p),
            Ast::Var(i) => LinForm::single_term(Term::Input(*i), 1, p),
            Ast::Add(a, b) => {
                let la = lower_naive(a, p, raw_gates);
                let lb = lower_naive(b, p, raw_gates);
                la.add(&lb, p)
            }
            Ast::Sub(a, b) => {
                let la = lower_naive(a, p, raw_gates);
                let lb = lower_naive(b, p, raw_gates);
                la.sub(&lb, p)
            }
            Ast::Mul(a, b) => {
                let la = lower_naive(a, p, raw_gates);
                let lb = lower_naive(b, p, raw_gates);
                if la.is_zero() || lb.is_zero() {
                    LinForm::zero()
                } else if la.is_const() {
                    lb.scale(la.const_term, p)
                } else if lb.is_const() {
                    la.scale(lb.const_term, p)
                } else {
                    let gid = raw_gates.len();
                    raw_gates.push((la, lb));
                    LinForm::single_term(Term::Prod(gid), 1, p)
                }
            }
        }
    }
    let outputs: Vec<LinForm> = asts.iter().map(|a| lower_naive(a, p, &mut raw_gates)).collect();
    compile_gates_to_r1cs(p, num_inputs, input_names, output_names, &raw_gates, &outputs)
}

/// Baseline 2: Unhandicapped Sign-Canonical Greedy CSE (full affine linear canonicalization,
/// monic sign/scalar normalization `(-A)*B == -(A*B)`, commutative gate deduplication `A*B == B*A`).
pub fn compile_cse_r1cs(
    p: u64,
    num_inputs: usize,
    input_names: &[String],
    output_names: &[String],
    asts: &[Ast],
) -> R1csSystem {
    let mut arena = R1csArena::new(p);
    let roots: Vec<LinForm> = asts.iter().map(|a| arena.lower_ast(a)).collect();
    compile_arena_roots(&arena, num_inputs, input_names, output_names, &roots)
}

pub fn compile_arena_roots(
    arena: &R1csArena,
    num_inputs: usize,
    input_names: &[String],
    output_names: &[String],
    roots: &[LinForm],
) -> R1csSystem {
    let p = arena.p;
    let reach = arena.reachable_gates(roots);
    let mut remap: HashMap<usize, usize> = HashMap::with_capacity(reach.len());
    for (new_id, &old_id) in reach.iter().enumerate() {
        remap.insert(old_id, new_id);
    }
    let remap_lf = |lf: &LinForm| -> LinForm {
        let mut terms = Vec::with_capacity(lf.terms.len());
        for &(t, c) in &lf.terms {
            let nt = match t {
                Term::Input(i) => Term::Input(i),
                Term::Prod(old_id) => Term::Prod(remap[&old_id]),
            };
            terms.push((nt, c));
        }
        terms.sort_by_key(|&(t, _)| t);
        LinForm {
            const_term: lf.const_term,
            terms,
        }
    };
    let mut raw_gates: Vec<(LinForm, LinForm)> = reach
        .iter()
        .map(|&old_id| {
            let g = &arena.gates[old_id];
            (remap_lf(&g.left), remap_lf(&g.right))
        })
        .collect();
    let mut mapped_roots: Vec<LinForm> = roots.iter().map(remap_lf).collect();

    // Clear monic fractions on single-use gates so exported R1CS coefficients stay clean small integers
    let k = raw_gates.len();
    let mut uses: Vec<Vec<u64>> = vec![Vec::new(); k];
    for (l, r) in &raw_gates {
        for &(t, c) in l.terms.iter().chain(r.terms.iter()) {
            if let Term::Prod(gid) = t {
                uses[gid].push(c);
            }
        }
    }
    for out in &mapped_roots {
        for &(t, c) in &out.terms {
            if let Term::Prod(gid) = t {
                uses[gid].push(c);
            }
        }
    }
    let mut gate_rescale: Vec<u64> = vec![1; k];
    for gid in 0..k {
        if uses[gid].len() == 1 {
            let c = uses[gid][0];
            if c != 1 && c != p - 1 {
                let non_small_l = raw_gates[gid]
                    .0
                    .terms
                    .iter()
                    .filter(|&&(_, sc)| fp_to_small_i64(sc, p, 200_000).is_none())
                    .count();
                let non_small_r = raw_gates[gid]
                    .1
                    .terms
                    .iter()
                    .filter(|&&(_, sc)| fp_to_small_i64(sc, p, 200_000).is_none())
                    .count();
                if non_small_l > 0 || non_small_r > 0 {
                    if non_small_l >= non_small_r {
                        raw_gates[gid].0 = raw_gates[gid].0.scale(c, p);
                    } else {
                        raw_gates[gid].1 = raw_gates[gid].1.scale(c, p);
                    }
                    gate_rescale[gid] = fp_inv(c, p);
                }
            }
        }
        let apply_rescale = |lf: &mut LinForm, gate_rescale: &[u64]| {
            for &mut (t, ref mut coeff) in &mut lf.terms {
                if let Term::Prod(child) = t {
                    *coeff = fp_mul(*coeff, gate_rescale[child], p);
                }
            }
        };
        apply_rescale(&mut raw_gates[gid].0, &gate_rescale);
        apply_rescale(&mut raw_gates[gid].1, &gate_rescale);
    }
    for out in &mut mapped_roots {
        for &mut (t, ref mut coeff) in &mut out.terms {
            if let Term::Prod(child) = t {
                *coeff = fp_mul(*coeff, gate_rescale[child], p);
            }
        }
    }

    compile_gates_to_r1cs(p, num_inputs, input_names, output_names, &raw_gates, &mapped_roots)
}

// ============================================================================
// Universal Commutative-Algebra Moves for `Sim` Parallel Tempering
// ============================================================================

#[derive(Clone, Copy)]
enum LfLoc {
    Root(usize),
    GateChild(usize, bool),
}

fn collect_lf_locs(
    arena: &R1csArena,
    roots: &[LinForm],
    reach: &[usize],
    min_prod_terms: usize,
) -> Vec<LfLoc> {
    let count_prods = |lf: &LinForm| -> usize {
        lf.terms
            .iter()
            .filter(|&&(t, _)| matches!(t, Term::Prod(_)))
            .count()
    };
    let mut locs = Vec::new();
    for (idx, r) in roots.iter().enumerate() {
        if count_prods(r) >= min_prod_terms {
            locs.push(LfLoc::Root(idx));
        }
    }
    for &gid in reach {
        let g = &arena.gates[gid];
        if count_prods(&g.left) >= min_prod_terms {
            locs.push(LfLoc::GateChild(gid, false));
        }
        if count_prods(&g.right) >= min_prod_terms {
            locs.push(LfLoc::GateChild(gid, true));
        }
    }
    locs
}

fn get_lf(arena: &R1csArena, roots: &[LinForm], loc: LfLoc) -> LinForm {
    match loc {
        LfLoc::Root(i) => roots[i].clone(),
        LfLoc::GateChild(gid, is_right) => {
            if is_right {
                arena.gates[gid].right.clone()
            } else {
                arena.gates[gid].left.clone()
            }
        }
    }
}

fn replace_lf_at_loc(
    arena: &mut R1csArena,
    roots: &[LinForm],
    loc: LfLoc,
    new_lf: LinForm,
) -> Vec<LinForm> {
    match loc {
        LfLoc::Root(i) => {
            let mut out = roots.to_vec();
            out[i] = new_lf;
            out
        }
        LfLoc::GateChild(gid, is_right) => {
            let g = arena.gates[gid].clone();
            let prod_replacement = if is_right {
                arena.mul(&g.left, &new_lf)
            } else {
                arena.mul(&new_lf, &g.right)
            };
            arena.subst_gate_global(roots, gid, &prod_replacement)
        }
    }
}

fn propose_algebraic_move(
    arena: &mut R1csArena,
    roots: &[LinForm],
    rng: &mut SplitMix64,
) -> Option<Vec<LinForm>> {
    let reach = arena.reachable_gates(roots);
    let move_kind = rng.gen_usize(100);

    if move_kind < 36 {
        propose_distributive_factor(arena, roots, &reach, rng)
    } else if move_kind < 62 {
        propose_associativity(arena, roots, &reach, rng)
    } else if move_kind < 82 {
        propose_distributive_split(arena, roots, &reach, rng)
    } else if move_kind < 90 {
        propose_nested_assoc_tunnel(arena, roots, &reach, rng)
    } else if move_kind < 97 {
        propose_bilinear_completion(arena, roots, &reach, rng)
    } else {
        propose_binomial_polarization(arena, roots, &reach, rng)
    }
}

fn extract_spine_leaves(arena: &R1csArena, gid: usize, out: &mut Vec<LinForm>, scale_acc: &mut u64) {
    let p = arena.p;
    let g = &arena.gates[gid];
    for side in [&g.left, &g.right] {
        if side.const_term == 0 && side.terms.len() == 1 {
            if let (Term::Prod(inner), sc) = side.terms[0] {
                *scale_acc = fp_mul(*scale_acc, sc, p);
                extract_spine_leaves(arena, inner, out, scale_acc);
                continue;
            }
        }
        out.push(side.clone());
    }
}

fn propose_distributive_factor(
    arena: &mut R1csArena,
    roots: &[LinForm],
    reach: &[usize],
    rng: &mut SplitMix64,
) -> Option<Vec<LinForm>> {
    let p = arena.p;
    let locs = collect_lf_locs(arena, roots, reach, 2);
    if locs.is_empty() {
        return None;
    }
    let loc = locs[rng.gen_usize(locs.len())];
    let lf = get_lf(arena, roots, loc);

    // Group product terms in `lf` by ANY factor `F` (either immediate child or associative spine leaf!).
    let mut factor_groups: HashMap<LinForm, Vec<(usize, u64, LinForm)>> = HashMap::new();
    let use_spine = rng.gen_bool(0.75);

    for (t_idx, &(t, coeff)) in lf.terms.iter().enumerate() {
        if let Term::Prod(gid) = t {
            if use_spine {
                let mut leaves = Vec::new();
                let mut sp_scale = 1u64;
                extract_spine_leaves(arena, gid, &mut leaves, &mut sp_scale);
                let eff_coeff = fp_mul(coeff, sp_scale, p);
                let mut seen_for_term: HashSet<LinForm> = HashSet::new();
                for f_pos in 0..leaves.len() {
                    let f_cand = leaves[f_pos].clone();
                    if !seen_for_term.insert(f_cand.clone()) {
                        continue;
                    }
                    let mut cofactor = LinForm::constant(1, p);
                    for ( idx_l, leaf ) in leaves.iter().enumerate() {
                        if idx_l != f_pos {
                            cofactor = arena.mul(&cofactor, leaf);
                        }
                    }
                    factor_groups
                        .entry(f_cand)
                        .or_default()
                        .push((t_idx, eff_coeff, cofactor));
                }
            } else {
                let g = arena.gates[gid].clone();
                factor_groups
                    .entry(g.left.clone())
                    .or_default()
                    .push((t_idx, coeff, g.right.clone()));
                if g.right != g.left {
                    factor_groups
                        .entry(g.right.clone())
                        .or_default()
                        .push((t_idx, coeff, g.left.clone()));
                }
            }
        }
    }

    let mut candidates: Vec<(LinForm, Vec<(usize, u64, LinForm)>)> = factor_groups
        .into_iter()
        .filter(|(_, v)| v.len() >= 2)
        .collect();
    if candidates.is_empty() {
        return None;
    }
    candidates.sort_by(|a, b| b.1.len().cmp(&a.1.len()).then_with(|| a.0.cmp(&b.0)));

    let pick_idx = if rng.gen_bool(0.88) {
        0
    } else {
        rng.gen_usize(candidates.len())
    };
    let (factor_f, group) = &candidates[pick_idx];

    let selected: Vec<(usize, u64, LinForm)> = if group.len() == 2 || rng.gen_bool(0.90) {
        group.clone()
    } else {
        let i1 = rng.gen_usize(group.len());
        let mut i2 = rng.gen_usize(group.len() - 1);
        if i2 >= i1 {
            i2 += 1;
        }
        vec![group[i1].clone(), group[i2].clone()]
    };

    let selected_indices: HashSet<usize> = selected.iter().map(|&(idx, _, _)| idx).collect();
    let mut base = LinForm::constant(lf.const_term, p);
    for (idx, &(t, c)) in lf.terms.iter().enumerate() {
        if !selected_indices.contains(&idx) {
            base.terms.push((t, c));
        }
    }

    let mut sum_b = LinForm::zero();
    for &(_, coeff, ref b_lf) in &selected {
        sum_b = sum_b.add_scaled(b_lf, coeff, p);
    }
    let factored = arena.mul(factor_f, &sum_b);
    let new_lf = base.add(&factored, p);
    if new_lf == lf {
        return None;
    }
    Some(replace_lf_at_loc(arena, roots, loc, new_lf))
}

fn propose_associativity(
    arena: &mut R1csArena,
    roots: &[LinForm],
    reach: &[usize],
    rng: &mut SplitMix64,
) -> Option<Vec<LinForm>> {
    let p = arena.p;
    let mut assoc_cands: Vec<(usize, bool, usize, u64)> = Vec::new();
    for &gid in reach {
        let g = &arena.gates[gid];
        if g.left.const_term == 0 && g.left.terms.len() == 1 {
            if let (Term::Prod(inner), c) = g.left.terms[0] {
                assoc_cands.push((gid, false, inner, c));
            }
        }
        if g.right.const_term == 0 && g.right.terms.len() == 1 {
            if let (Term::Prod(inner), c) = g.right.terms[0] {
                assoc_cands.push((gid, true, inner, c));
            }
        }
    }
    if assoc_cands.is_empty() {
        return None;
    }
    let (gid, inner_on_right, inner_gid, scale_c) = assoc_cands[rng.gen_usize(assoc_cands.len())];
    let outer = arena.gates[gid].clone();
    let inner = arena.gates[inner_gid].clone();
    let other = if inner_on_right { outer.left } else { outer.right };

    let new_prod = if rng.gen_bool(0.5) {
        let bc = arena.mul(&inner.right, &other);
        arena.mul(&inner.left, &bc).scale(scale_c, p)
    } else {
        let ac = arena.mul(&inner.left, &other);
        arena.mul(&inner.right, &ac).scale(scale_c, p)
    };

    if new_prod == LinForm::single_term(Term::Prod(gid), 1, p) {
        return None;
    }
    Some(arena.subst_gate_global(roots, gid, &new_prod))
}

fn propose_distributive_split(
    arena: &mut R1csArena,
    roots: &[LinForm],
    reach: &[usize],
    rng: &mut SplitMix64,
) -> Option<Vec<LinForm>> {
    let p = arena.p;
    let mut split_cands: Vec<(usize, bool, bool)> = Vec::new();
    for &gid in reach {
        let g = &arena.gates[gid];
        if g.left.num_components() >= 2 {
            split_cands.push((gid, false, g.left.const_term != 0));
        }
        if g.right.num_components() >= 2 {
            split_cands.push((gid, true, g.right.const_term != 0));
        }
    }
    if split_cands.is_empty() {
        return None;
    }

    // Prefer stripping nonzero constants `(c_0 + L') * B -> c_0 * B + L' * B` when available (65%)
    let const_cands: Vec<(usize, bool)> = split_cands
        .iter()
        .filter(|&&(_, _, has_c)| has_c)
        .map(|&(g, s, _)| (g, s))
        .collect();

    let (gid, split_right) = if !const_cands.is_empty() && rng.gen_bool(0.65) {
        const_cands[rng.gen_usize(const_cands.len())]
    } else {
        let (g, s, _) = split_cands[rng.gen_usize(split_cands.len())];
        (g, s)
    };

    let g = arena.gates[gid].clone();
    let (target, other) = if split_right {
        (g.right, g.left)
    } else {
        (g.left, g.right)
    };

    if target.const_term != 0 && rng.gen_bool(0.75) {
        let p1 = LinForm::constant(target.const_term, p);
        let p2 = LinForm {
            const_term: 0,
            terms: target.terms.clone(),
        };
        let m1 = arena.mul(&p1, &other);
        let m2 = arena.mul(&p2, &other);
        return Some(arena.subst_gate_global(roots, gid, &m1.add(&m2, p)));
    }

    if target.num_components() >= 3 && rng.gen_bool(0.30) {
        let mut acc = if target.const_term != 0 {
            other.scale(target.const_term, p)
        } else {
            LinForm::zero()
        };
        for &(t, c) in &target.terms {
            let single = LinForm::single_term(t, c, p);
            let m = arena.mul(&single, &other);
            acc = acc.add(&m, p);
        }
        return Some(arena.subst_gate_global(roots, gid, &acc));
    }

    if !target.terms.is_empty() {
        let pick = rng.gen_usize(target.terms.len());
        let (t, c) = target.terms[pick];
        let p1 = LinForm::single_term(t, c, p);
        let p2 = target.sub(&p1, p);
        let m1 = arena.mul(&p1, &other);
        let m2 = arena.mul(&p2, &other);
        return Some(arena.subst_gate_global(roots, gid, &m1.add(&m2, p)));
    }
    None
}

fn propose_bilinear_completion(
    arena: &mut R1csArena,
    roots: &[LinForm],
    reach: &[usize],
    rng: &mut SplitMix64,
) -> Option<Vec<LinForm>> {
    let p = arena.p;
    let locs = collect_lf_locs(arena, roots, reach, 2);
    if locs.is_empty() {
        return None;
    }
    let loc = locs[rng.gen_usize(locs.len())];
    let lf = get_lf(arena, roots, loc);

    let prod_positions: Vec<(usize, usize, u64)> = lf
        .terms
        .iter()
        .enumerate()
        .filter_map(|(idx, &(t, c))| match t {
            Term::Prod(gid) => Some((idx, gid, c)),
            _ => None,
        })
        .collect();
    if prod_positions.len() < 2 {
        return None;
    }

    let p1 = rng.gen_usize(prod_positions.len());
    let mut p2 = rng.gen_usize(prod_positions.len() - 1);
    if p2 >= p1 {
        p2 += 1;
    }
    let (idx1, gid1, c1) = prod_positions[p1];
    let (idx2, gid2, c2) = prod_positions[p2];

    let g1 = arena.gates[gid1].clone();
    let g2 = arena.gates[gid2].clone();
    let (a, d) = if rng.gen_bool(0.5) {
        (g1.left, g1.right)
    } else {
        (g1.right, g1.left)
    };
    let (b, c) = if rng.gen_bool(0.5) {
        (g2.left, g2.right)
    } else {
        (g2.right, g2.left)
    };

    let s = if rng.gen_bool(0.5) { 1 } else { p - 1 };
    let sc1 = fp_mul(s, c1, p);
    let sc2 = fp_mul(s, c2, p);

    let lhs_factor = a.add_scaled(&b, s, p);
    let rhs_factor = d.scale(c1, p).add_scaled(&c, sc2, p);
    let m_karatsuba = arena.mul(&lhs_factor, &rhs_factor);
    let m_ac = arena.mul(&a, &c);
    let m_bd = arena.mul(&b, &d);

    let mut base = LinForm::constant(lf.const_term, p);
    for (idx, &(t, coeff)) in lf.terms.iter().enumerate() {
        if idx != idx1 && idx != idx2 {
            base.terms.push((t, coeff));
        }
    }
    let new_lf = base
        .add(&m_karatsuba, p)
        .add_scaled(&m_ac, fp_neg(sc2, p), p)
        .add_scaled(&m_bd, fp_neg(sc1, p), p);

    if new_lf == lf {
        return None;
    }
    Some(replace_lf_at_loc(arena, roots, loc, new_lf))
}

fn propose_binomial_polarization(
    arena: &mut R1csArena,
    roots: &[LinForm],
    reach: &[usize],
    rng: &mut SplitMix64,
) -> Option<Vec<LinForm>> {
    let p = arena.p;
    if reach.is_empty() {
        return None;
    }
    let gid = reach[rng.gen_usize(reach.len())];
    let g = arena.gates[gid].clone();
    if g.left == g.right {
        return None;
    }
    let inv2 = fp_inv(2, p);
    let sum = g.left.add(&g.right, p);
    let sq_sum = arena.mul(&sum, &sum);
    let sq_a = arena.mul(&g.left, &g.left);
    let sq_b = arena.mul(&g.right, &g.right);
    let replacement = sq_sum.sub(&sq_a, p).sub(&sq_b, p).scale(inv2, p);
    Some(arena.subst_gate_global(roots, gid, &replacement))
}

fn propose_nested_assoc_tunnel(
    arena: &mut R1csArena,
    roots: &[LinForm],
    reach: &[usize],
    rng: &mut SplitMix64,
) -> Option<Vec<LinForm>> {
    let p = arena.p;
    let mut cands: Vec<(usize, bool, usize, u64)> = Vec::new();
    for &gid in reach {
        let g = &arena.gates[gid];
        for &(t, c) in &g.left.terms {
            if let Term::Prod(inner) = t {
                cands.push((gid, false, inner, c));
            }
        }
        for &(t, c) in &g.right.terms {
            if let Term::Prod(inner) = t {
                cands.push((gid, true, inner, c));
            }
        }
    }
    if cands.is_empty() {
        return None;
    }
    let (gid, on_right, inner_gid, coeff) = cands[rng.gen_usize(cands.len())];
    let outer = arena.gates[gid].clone();
    let inner = arena.gates[inner_gid].clone();
    let (sum_side, a_factor) = if on_right {
        (outer.right, outer.left)
    } else {
        (outer.left, outer.right)
    };
    let b_rest = sum_side.sub(&LinForm::single_term(Term::Prod(inner_gid), coeff, p), p);
    let ab = arena.mul(&a_factor, &b_rest);
    let re_assoc = if rng.gen_bool(0.5) {
        let ac = arena.mul(&a_factor, &inner.left);
        arena.mul(&ac, &inner.right)
    } else {
        let ad = arena.mul(&a_factor, &inner.right);
        arena.mul(&ad, &inner.left)
    };
    let replacement = ab.add_scaled(&re_assoc, coeff, p);
    if replacement == LinForm::single_term(Term::Prod(gid), 1, p) {
        return None;
    }
    Some(arena.subst_gate_global(roots, gid, &replacement))
}

#[derive(Clone)]
struct PtReplica {
    roots: Vec<LinForm>,
    energy: f64,
    beta: f64,
}

pub fn optimize_r1cs_parallel_tempering(
    p: u64,
    num_inputs: usize,
    input_names: &[String],
    output_names: &[String],
    asts: &[Ast],
    num_replicas: usize,
    steps_per_replica: usize,
    seed: u64,
) -> R1csSystem {
    let mut arena = R1csArena::new(p);
    let init_roots: Vec<LinForm> = asts.iter().map(|a| arena.lower_ast(a)).collect();
    let init_sys = compile_arena_roots(&arena, num_inputs, input_names, output_names, &init_roots);
    let gate_cap = (init_sys.num_constraints() + 28).max(40);

    let mut best_roots = init_roots.clone();
    let mut best_sys = init_sys.clone();

    let mut rng = SplitMix64::new(seed);
    let eval_energy = |arena: &R1csArena, roots: &[LinForm]| -> f64 {
        let sys = compile_arena_roots(arena, num_inputs, input_names, output_names, roots);
        sys.mdl_cost
    };

    let t_min = 0.05_f64;
    let t_max = 65.0_f64;
    let mut replicas = Vec::with_capacity(num_replicas);
    for r in 0..num_replicas {
        let frac = if num_replicas > 1 {
            (r as f64) / ((num_replicas - 1) as f64)
        } else {
            0.0
        };
        let temp = t_min * (t_max / t_min).powf(frac);
        let mut rep_roots = init_roots.clone();
        if r >= 4 {
            let scramble_steps = 3 + (r % 4) * 2;
            for _ in 0..scramble_steps {
                let reach = arena.reachable_gates(&rep_roots);
                if let Some(next_r) = propose_associativity(&mut arena, &rep_roots, &reach, &mut rng) {
                    if arena.reachable_gates(&next_r).len() <= gate_cap {
                        rep_roots = next_r;
                    }
                }
            }
        }
        let rep_e = eval_energy(&arena, &rep_roots);
        if rep_e < best_sys.mdl_cost - 1e-12 {
            best_roots = rep_roots.clone();
            best_sys = compile_arena_roots(&arena, num_inputs, input_names, output_names, &best_roots);
        }
        replicas.push(PtReplica {
            roots: rep_roots,
            energy: rep_e,
            beta: 1.0 / temp,
        });
    }

    for step in 0..steps_per_replica {
        for r in 0..num_replicas {
            if let Some(cand_roots) = propose_algebraic_move(&mut arena, &replicas[r].roots, &mut rng) {
                if arena.reachable_gates(&cand_roots).len() <= gate_cap {
                    let cand_e = eval_energy(&arena, &cand_roots);
                    let de = cand_e - replicas[r].energy;
                    if de <= 0.0 || rng.gen_f64() < (-replicas[r].beta * de).exp() {
                        replicas[r].roots = cand_roots;
                        replicas[r].energy = cand_e;
                        if cand_e < best_sys.mdl_cost - 1e-12 {
                            best_roots = replicas[r].roots.clone();
                            best_sys = compile_arena_roots(
                                &arena,
                                num_inputs,
                                input_names,
                                output_names,
                                &best_roots,
                            );
                        }
                    }
                }
            }
        }

        if step % 5 == 0 && num_replicas >= 2 {
            let parity = (step / 5) % 2;
            let mut i = parity;
            while i + 1 < num_replicas {
                let log_accept =
                    (replicas[i].beta - replicas[i + 1].beta) * (replicas[i].energy - replicas[i + 1].energy);
                if log_accept >= 0.0 || rng.gen_f64() < log_accept.exp() {
                    let tmp_roots = replicas[i].roots.clone();
                    let tmp_e = replicas[i].energy;
                    replicas[i].roots = replicas[i + 1].roots.clone();
                    replicas[i].energy = replicas[i + 1].energy;
                    replicas[i + 1].roots = tmp_roots;
                    replicas[i + 1].energy = tmp_e;
                }
                i += 2;
            }
        }

        if (step + 1) % 1200 == 0 && arena.gates.len() > 5000 {
            let mut new_arena = R1csArena::new(p);
            let rebuild = |old_arena: &R1csArena, new_arena: &mut R1csArena, roots: &[LinForm]| -> Vec<LinForm> {
                let reach = old_arena.reachable_gates(roots);
                let mut map: HashMap<usize, LinForm> = HashMap::with_capacity(reach.len());
                let rebuild_lf = |lf: &LinForm, map: &HashMap<usize, LinForm>| -> LinForm {
                    let mut acc = LinForm::constant(lf.const_term, p);
                    for &(t, c) in &lf.terms {
                        match t {
                            Term::Input(idx) => {
                                acc = acc.add(&LinForm::single_term(Term::Input(idx), c, p), p);
                            }
                            Term::Prod(gid) => {
                                acc = acc.add_scaled(&map[&gid], c, p);
                            }
                        }
                    }
                    acc
                };
                for gid in reach {
                    let g = &old_arena.gates[gid];
                    let nl = rebuild_lf(&g.left, &map);
                    let nr = rebuild_lf(&g.right, &map);
                    let pr = new_arena.mul(&nl, &nr);
                    map.insert(gid, pr);
                }
                roots.iter().map(|r| rebuild_lf(r, &map)).collect()
            };
            best_roots = rebuild(&arena, &mut new_arena, &best_roots);
            for rep in &mut replicas {
                rep.roots = rebuild(&arena, &mut new_arena, &rep.roots);
            }
            arena = new_arena;
        }
    }

    let mut improved = true;
    while improved {
        improved = false;
        let mut quench_rng = SplitMix64::new(0xC0FFEE_1234_5678);
        for _ in 0..1000 {
            if let Some(cand_roots) = propose_algebraic_move(&mut arena, &best_roots, &mut quench_rng) {
                let cand_sys = compile_arena_roots(&arena, num_inputs, input_names, output_names, &cand_roots);
                if cand_sys.mdl_cost < best_sys.mdl_cost - 1e-12 {
                    best_roots = cand_roots;
                    best_sys = cand_sys;
                    improved = true;
                    break;
                }
            }
        }
    }

    best_sys
}

// ============================================================================
// Suite 1 & Cryptographic Gadgets: RV32IM / leanISA / Poseidon2 / Keccak
// ============================================================================

pub struct ZkVmR1csGadget {
    pub name: &'static str,
    pub description: &'static str,
    pub prime: u64,
    pub prime_name: &'static str,
    pub input_names: Vec<String>,
    pub output_names: Vec<String>,
    pub asts: Vec<Ast>,
    pub steps_per_replica: usize,
}

fn build_minterm_mux_ast(m_bits: usize) -> Ast {
    // Selector bits: vars 0..m_bits; branch values r_i: vars m_bits..(m_bits + 2^m_bits)
    let k = 1usize << m_bits;
    let mut sum_opt: Option<Ast> = None;
    for i in 0..k {
        let mut minterm_opt: Option<Ast> = None;
        for bit in 0..m_bits {
            let b_var = Ast::v(bit);
            let is_one = ((i >> (m_bits - 1 - bit)) & 1) == 1;
            let lit = if is_one {
                b_var
            } else {
                Ast::sub(Ast::c(1), b_var)
            };
            minterm_opt = Some(match minterm_opt {
                None => lit,
                Some(prev) => Ast::mul(prev, lit),
            });
        }
        let term = Ast::mul(minterm_opt.unwrap(), Ast::v(m_bits + i));
        sum_opt = Some(match sum_opt {
            None => term,
            Some(prev) => Ast::add(prev, term),
        });
    }
    sum_opt.unwrap()
}

fn power_chain_ast(var_idx: usize, exp: usize) -> Ast {
    let mut cur = Ast::v(var_idx);
    for _ in 1..exp {
        cur = Ast::mul(cur, Ast::v(var_idx));
    }
    cur
}

pub fn build_eth_zkvm_r1cs_gadgets() -> Vec<ZkVmR1csGadget> {
    let mut gadgets = Vec::new();

    // 1. RV32I 8-Way Core ALU Opcode Multiplexer (ADD, SUB, XOR, OR, AND, SLT, SLL, SRL)
    {
        let mut in_names = vec!["b0".into(), "b1".into(), "b2".into()];
        for op in ["r_add", "r_sub", "r_xor", "r_or", "r_and", "r_slt", "r_sll", "r_srl"] {
            in_names.push(op.into());
        }
        gadgets.push(ZkVmR1csGadget {
            name: "rv32i_alu_mux8",
            description: "RV32I 3-bit 8-opcode step-transition mux (ADD/SUB/XOR/OR/AND/SLT/SLL/SRL) from flat minterms",
            prime: KOALABEAR_P,
            prime_name: "KoalaBear",
            input_names: in_names,
            output_names: vec!["rd_next".into()],
            asts: vec![build_minterm_mux_ast(3)],
            steps_per_replica: 2_800,
        });
    }

    // 2. RV32IM 16-Way Full Step-Transition Instruction Decoder + M-Extension Mux
    {
        let mut in_names = vec!["b0".into(), "b1".into(), "b2".into(), "b3".into()];
        for i in 0..16 {
            in_names.push(format!("op_r{}", i));
        }
        gadgets.push(ZkVmR1csGadget {
            name: "rv32im_full_decode16",
            description: "RV32IM 4-bit 16-opcode ALU + MUL/MULH/DIV/REM step-transition mux from flat minterms",
            prime: KOALABEAR_P,
            prime_name: "KoalaBear",
            input_names: in_names,
            output_names: vec!["rd_next".into()],
            asts: vec![build_minterm_mux_ast(4)],
            steps_per_replica: 4_500,
        });
    }

    // 3. leanISA Composite Branch Condition & PC Selector (BEQ / BNE / BLTU / BGEU)
    //    take = br * ((1-f1)*(1-f0)*z + (1-f1)*f0*(1-z) + f1*(1-f0)*lt + f1*f0*(1-lt))
    //    pc_next = take * pc_jump + (1 - take) * (pc + 4)
    {
        let br = Ast::v(0);
        let f0 = Ast::v(1);
        let f1 = Ast::v(2);
        let z = Ast::v(3);
        let lt = Ast::v(4);
        let pc = Ast::v(5);
        let pc_jump = Ast::v(6);

        let one = Ast::c(1);
        let nf0 = Ast::sub(one.clone(), f0.clone());
        let nf1 = Ast::sub(one.clone(), f1.clone());
        let nz = Ast::sub(one.clone(), z.clone());
        let nlt = Ast::sub(one.clone(), lt.clone());

        // Expanded flat AIR minterms for branch-taken flag `take`
        let m_beq = Ast::mul(Ast::mul(br.clone(), Ast::mul(nf1.clone(), nf0.clone())), z);
        let m_bne = Ast::mul(Ast::mul(br.clone(), Ast::mul(nf1, f0.clone())), nz);
        let m_bltu = Ast::mul(Ast::mul(br.clone(), Ast::mul(f1.clone(), nf0)), lt);
        let m_bgeu = Ast::mul(Ast::mul(br, Ast::mul(f1, f0)), nlt);
        let take = Ast::add(Ast::add(m_beq, m_bne), Ast::add(m_bltu, m_bgeu));

        let pc_plus_4 = Ast::add(pc, Ast::c(4));
        let pc_next = Ast::add(
            Ast::mul(take.clone(), pc_jump),
            Ast::mul(Ast::sub(one, take), pc_plus_4),
        );

        gadgets.push(ZkVmR1csGadget {
            name: "leanisa_branch_cond4",
            description: "leanISA / RV32I composite branch decoder (BEQ/BNE/BLTU/BGEU) + PC mux pc' = take*pc_jump + (1-take)*(pc+4)",
            prime: KOALABEAR_P,
            prime_name: "KoalaBear",
            input_names: vec![
                "br".into(),
                "f0".into(),
                "f1".into(),
                "z".into(),
                "lt".into(),
                "pc".into(),
                "pc_jump".into(),
            ],
            output_names: vec!["pc_next".into()],
            asts: vec![pc_next],
            steps_per_replica: 3_000,
        });
    }

    // 4. Poseidon2 KoalaBear Degree-3 S-box y = x^3 (gcd(3, p_KB - 1) = 1)
    gadgets.push(ZkVmR1csGadget {
        name: "poseidon2_koalabear_x3",
        description: "Lean Ethereum Poseidon2 S-box y = x^3 over KoalaBear (gcd(3, p-1) = 1)",
        prime: KOALABEAR_P,
        prime_name: "KoalaBear",
        input_names: vec!["x".into()],
        output_names: vec!["y".into()],
        asts: vec![power_chain_ast(0, 3)],
        steps_per_replica: 800,
    });

    // 5. Poseidon2 BabyBear Degree-7 S-box y = x^7 (gcd(3, p_BB - 1) = 3 => x^7 required)
    gadgets.push(ZkVmR1csGadget {
        name: "poseidon2_babybear_x7",
        description: "RISC-V zkVM Poseidon2 S-box y = x^7 over BabyBear (p = 2^31 - 2^27 + 1)",
        prime: BABYBEAR_P,
        prime_name: "BabyBear",
        input_names: vec!["x".into()],
        output_names: vec!["y".into()],
        asts: vec![power_chain_ast(0, 7)],
        steps_per_replica: 1_800,
    });

    // 6. Ethereum L1 Keccak-f Chi Row (5-lane non-linear boolean step over KoalaBear):
    //    y_i = a_i XOR ((NOT a_{i+1}) AND a_{i+2}) = a_i + (1 - a_{i+1})*a_{i+2} - 2*a_i*((1 - a_{i+1})*a_{i+2})
    {
        let mut outs = Vec::new();
        for i in 0..5 {
            let ai = Ast::v(i);
            let ai1 = Ast::v((i + 1) % 5);
            let ai2 = Ast::v((i + 2) % 5);
            let not_ai1 = Ast::sub(Ast::c(1), ai1);
            let and_term1 = Ast::mul(not_ai1.clone(), ai2.clone());
            // Naive lowering expands XOR(a, b) = a + b - 2*a*b with unshared duplicate `not_ai1 * ai2`!
            let and_term2 = Ast::mul(not_ai1, ai2);
            let xor_expr = Ast::sub(
                Ast::add(ai.clone(), and_term1),
                Ast::mul(Ast::c(2), Ast::mul(ai, and_term2)),
            );
            outs.push(xor_expr);
        }
        gadgets.push(ZkVmR1csGadget {
            name: "keccak_chi_row5",
            description: "Ethereum L1 Keccak-f 5-lane non-linear chi row y_i = a_i ^ (~a_{i+1} & a_{i+2}) over KoalaBear",
            prime: KOALABEAR_P,
            prime_name: "KoalaBear",
            input_names: vec!["a0".into(), "a1".into(), "a2".into(), "a3".into(), "a4".into()],
            output_names: vec!["y0".into(), "y1".into(), "y2".into(), "y3".into(), "y4".into()],
            asts: outs,
            steps_per_replica: 1_800,
        });
    }

    gadgets
}
