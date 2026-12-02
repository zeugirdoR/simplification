//! ZK-SNARK (`R1CS`) Quadratic Constraint Minimization via `Sim` Coupled Parallel Tempering
//! and Rissanen Two-Part MDL (`L(D) + L(F | D)`) over F_p (p = 2^61 - 1).

use std::collections::{BTreeMap, HashMap, HashSet};
use crate::rng::{Fp, SplitMix64};

pub const COST_PER_CONSTRAINT: f64 = 20.0;
pub const COST_PER_R1CS_NNZ: f64 = 0.05;

/// Unoptimized input expression AST for a ZK-SNARK gadget.
#[derive(Clone, Debug)]
pub enum Ast {
    Const(Fp),
    Var(usize),
    Add(Box<Ast>, Box<Ast>),
    Sub(Box<Ast>, Box<Ast>),
    Mul(Box<Ast>, Box<Ast>),
}

impl Ast {
    pub fn c(v: i64) -> Self {
        Ast::Const(Fp::from_i64(v))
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

    pub fn eval(&self, inputs: &[Fp]) -> Fp {
        match self {
            Ast::Const(c) => *c,
            Ast::Var(i) => inputs[*i],
            Ast::Add(a, b) => a.eval(inputs).add(b.eval(inputs)),
            Ast::Sub(a, b) => a.eval(inputs).sub(b.eval(inputs)),
            Ast::Mul(a, b) => a.eval(inputs).mul(b.eval(inputs)),
        }
    }
}

/// Term inside a canonical Affine Linear Form over F_p.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Term {
    Input(usize),
    Prod(usize),
}

/// Canonical Affine Linear Form: `const_term + sum_i coeff_i * term_i`
/// with `terms` strictly sorted by `Term` and all `coeff_i != 0`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LinForm {
    pub const_term: Fp,
    pub terms: Vec<(Term, Fp)>,
}

impl LinForm {
    pub fn zero() -> Self {
        Self {
            const_term: Fp::ZERO,
            terms: Vec::new(),
        }
    }

    pub fn constant(c: Fp) -> Self {
        Self {
            const_term: c,
            terms: Vec::new(),
        }
    }

    pub fn single_term(t: Term, c: Fp) -> Self {
        if c.is_zero() {
            Self::zero()
        } else {
            Self {
                const_term: Fp::ZERO,
                terms: vec![(t, c)],
            }
        }
    }

    pub fn is_zero(&self) -> bool {
        self.const_term.is_zero() && self.terms.is_empty()
    }

    pub fn is_const(&self) -> bool {
        self.terms.is_empty()
    }

    /// Number of additive components (including nonzero constant).
    pub fn num_components(&self) -> usize {
        (if self.const_term.is_zero() { 0 } else { 1 }) + self.terms.len()
    }

    pub fn scale(&self, factor: Fp) -> Self {
        if factor.is_zero() {
            return Self::zero();
        }
        if factor == Fp::ONE {
            return self.clone();
        }
        let const_term = self.const_term.mul(factor);
        let mut terms = Vec::with_capacity(self.terms.len());
        for &(t, c) in &self.terms {
            let nc = c.mul(factor);
            if !nc.is_zero() {
                terms.push((t, nc));
            }
        }
        Self { const_term, terms }
    }

    pub fn add(&self, rhs: &LinForm) -> Self {
        self.add_scaled(rhs, Fp::ONE)
    }

    pub fn sub(&self, rhs: &LinForm) -> Self {
        self.add_scaled(rhs, Fp::ONE.neg())
    }

    pub fn add_scaled(&self, rhs: &LinForm, rhs_scale: Fp) -> Self {
        if rhs_scale.is_zero() {
            return self.clone();
        }
        let const_term = self.const_term.add(rhs.const_term.mul(rhs_scale));
        let mut terms = Vec::with_capacity(self.terms.len() + rhs.terms.len());
        let (mut i, mut j) = (0, 0);
        while i < self.terms.len() && j < rhs.terms.len() {
            let (ti, ci) = self.terms[i];
            let (tj, cj) = rhs.terms[j];
            if ti < tj {
                terms.push((ti, ci));
                i += 1;
            } else if tj < ti {
                let sc = cj.mul(rhs_scale);
                if !sc.is_zero() {
                    terms.push((tj, sc));
                }
                j += 1;
            } else {
                let sum = ci.add(cj.mul(rhs_scale));
                if !sum.is_zero() {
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
            let sc = cj.mul(rhs_scale);
            if !sc.is_zero() {
                terms.push((tj, sc));
            }
            j += 1;
        }
        Self { const_term, terms }
    }

    /// Normalize a non-constant linear form to monic form: returns `(lead_coeff, monic_form)`.
    pub fn normalize_monic(&self) -> (Fp, LinForm) {
        debug_assert!(!self.terms.is_empty());
        let lead = self.terms[0].1;
        if lead == Fp::ONE {
            (Fp::ONE, self.clone())
        } else {
            let inv = lead.inv();
            (lead, self.scale(inv))
        }
    }
}

/// Canonical monic commutative multiplication gate: `left * right` with `left <= right`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ProdGate {
    pub left: LinForm,
    pub right: LinForm,
}

/// Hash-consed DAG arena of `ProdGate`s.
/// Invariant: for `gates[id]`, every `Term::Prod(child)` inside `left` or `right` has `child < id`.
#[derive(Clone, Debug, Default)]
pub struct R1csArena {
    pub gates: Vec<ProdGate>,
    gate_map: HashMap<ProdGate, usize>,
}

impl R1csArena {
    pub fn new() -> Self {
        Self::default()
    }

    /// Multiply two arbitrary `LinForm`s:
    /// - Constant * LinForm is folded for free (0 R1CS constraints).
    /// - Non-constant * Non-constant normalizes both to monic, sorts for commutativity, and hash-conses.
    pub fn mul(&mut self, a: &LinForm, b: &LinForm) -> LinForm {
        if a.is_zero() || b.is_zero() {
            return LinForm::zero();
        }
        if a.is_const() {
            return b.scale(a.const_term);
        }
        if b.is_const() {
            return a.scale(b.const_term);
        }
        let (ca, ma) = a.normalize_monic();
        let (cb, mb) = b.normalize_monic();
        let scale = ca.mul(cb);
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
        LinForm::single_term(Term::Prod(id), scale)
    }

    pub fn lower_ast(&mut self, ast: &Ast) -> LinForm {
        match ast {
            Ast::Const(c) => LinForm::constant(*c),
            Ast::Var(i) => LinForm::single_term(Term::Input(*i), Fp::ONE),
            Ast::Add(a, b) => {
                let la = self.lower_ast(a);
                let lb = self.lower_ast(b);
                la.add(&lb)
            }
            Ast::Sub(a, b) => {
                let la = self.lower_ast(a);
                let lb = self.lower_ast(b);
                la.sub(&lb)
            }
            Ast::Mul(a, b) => {
                let la = self.lower_ast(a);
                let lb = self.lower_ast(b);
                self.mul(&la, &lb)
            }
        }
    }

    /// Collect reachable `ProdGate` IDs in topological order (`child < parent`).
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

    /// Globally substitute `Term::Prod(target_gid) -> replacement` across `roots`.
    pub fn subst_gate_global(
        &mut self,
        roots: &[LinForm],
        target_gid: usize,
        replacement: &LinForm,
    ) -> Vec<LinForm> {
        let reachable = self.reachable_gates(roots);
        if !reachable.contains(&target_gid) {
            return roots.to_vec();
        }
        let mut gate_subst: HashMap<usize, LinForm> = HashMap::new();
        gate_subst.insert(target_gid, replacement.clone());

        let apply_lf = |lf: &LinForm, gate_subst: &HashMap<usize, LinForm>| -> LinForm {
            let mut out = LinForm::constant(lf.const_term);
            for &(t, c) in &lf.terms {
                match t {
                    Term::Input(i) => {
                        out = out.add(&LinForm::single_term(Term::Input(i), c));
                    }
                    Term::Prod(gid) => {
                        if let Some(rep) = gate_subst.get(&gid) {
                            out = out.add_scaled(rep, c);
                        } else {
                            out = out.add(&LinForm::single_term(Term::Prod(gid), c));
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

/// Exported sparse R1CS system `(A w) o (B w) = C w` over F_p.
/// Witness layout: `w = [1, x_0..x_{n-1}, aux_0..aux_{s-1}, out_0..out_{m-1}]`.
/// Every constraint `r` causally determines witness column `solve_col[r]`.
#[derive(Clone, Debug)]
pub struct R1csSystem {
    pub num_inputs: usize,
    pub num_outputs: usize,
    pub num_witness: usize,
    pub output_cols: Vec<usize>,
    pub witness_names: Vec<String>,
    pub solve_col: Vec<usize>,
    pub a_rows: Vec<Vec<(usize, Fp)>>,
    pub b_rows: Vec<Vec<(usize, Fp)>>,
    pub c_rows: Vec<Vec<(usize, Fp)>>,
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

    /// Causally compute the witness vector `w` from `inputs` using ONLY `(A, B, C)` and `solve_col`,
    /// check `(A_r . w) * (B_r . w) == (C_r . w) mod p` on every row, and return output values.
    pub fn execute_and_verify(&self, inputs: &[Fp]) -> Result<Vec<Fp>, String> {
        if inputs.len() != self.num_inputs {
            return Err("input length mismatch".to_string());
        }
        let mut w = vec![Fp::ZERO; self.num_witness];
        let mut assigned = vec![false; self.num_witness];
        w[0] = Fp::ONE;
        assigned[0] = true;
        for (i, &val) in inputs.iter().enumerate() {
            w[1 + i] = val;
            assigned[1 + i] = true;
        }

        let dot_known = |row: &[(usize, Fp)], w: &[Fp], assigned: &[bool]| -> Result<Fp, String> {
            let mut s = Fp::ZERO;
            for &(col, coeff) in row {
                if !assigned[col] {
                    return Err(format!("unassigned column {} in A/B row", col));
                }
                s = s.add(coeff.mul(w[col]));
            }
            Ok(s)
        };

        for r in 0..self.num_constraints() {
            let aval = dot_known(&self.a_rows[r], &w, &assigned)?;
            let bval = dot_known(&self.b_rows[r], &w, &assigned)?;
            let prod = aval.mul(bval);

            let scol = self.solve_col[r];
            let mut c_known = Fp::ZERO;
            let mut s_coeff = Fp::ZERO;
            for &(col, coeff) in &self.c_rows[r] {
                if col == scol {
                    s_coeff = coeff;
                } else {
                    if !assigned[col] {
                        return Err(format!(
                            "row {} references unassigned non-pivot col {} in C",
                            r, col
                        ));
                    }
                    c_known = c_known.add(coeff.mul(w[col]));
                }
            }
            if s_coeff.is_zero() {
                return Err(format!("row {} has zero pivot coefficient on col {}", r, scol));
            }
            w[scol] = prod.sub(c_known).mul(s_coeff.inv());
            assigned[scol] = true;

            // Double-check R1CS equation (A_r . w) * (B_r . w) == (C_r . w)
            let c_full = dot_known(&self.c_rows[r], &w, &assigned)?;
            if prod != c_full {
                return Err(format!("R1CS constraint {} failed!", r));
            }
        }

        let mut outs = Vec::with_capacity(self.num_outputs);
        for &ocol in &self.output_cols {
            if !assigned[ocol] {
                return Err(format!("output column {} was never assigned", ocol));
            }
            outs.push(w[ocol]);
        }
        Ok(outs)
    }
}

/// Compile a raw sequence of non-normalized `(L_left, L_right)` gates and output `LinForm`s into `R1csSystem`.
/// Used uniformly by Naïve lowering, Greedy CSE lowering, and `Sim` DAG compilation!
pub fn compile_gates_to_r1cs(
    num_inputs: usize,
    input_names: &[String],
    output_names: &[String],
    raw_gates: &[(LinForm, LinForm)],
    outputs: &[LinForm],
) -> R1csSystem {
    let k = raw_gates.len();
    let m = outputs.len();

    // Reorder independent gates so each output can pivot on a distinct gate whose dependencies precede it.
    // Build dependency sets for each gate 0..k.
    let mut deps: Vec<HashSet<usize>> = vec![HashSet::new(); k];
    for (idx, (l, r)) in raw_gates.iter().enumerate() {
        for &(t, _) in l.terms.iter().chain(r.terms.iter()) {
            if let Term::Prod(p) = t {
                deps[idx].insert(p);
                let sub = deps[p].clone();
                deps[idx].extend(sub);
            }
        }
    }

    // Check which gates appear in each output.
    let mut out_gates: Vec<Vec<(usize, Fp)>> = Vec::with_capacity(m);
    for out in outputs {
        let mut gs = Vec::new();
        for &(t, c) in &out.terms {
            if let Term::Prod(p) = t {
                gs.push((p, c));
            }
        }
        out_gates.push(gs);
    }

    // Choose distinct pivot gates for outputs if possible: prefer gates used exclusively by one output,
    // and ensure that if output j pivots on gate p_j, all other gates in output j are ordered BEFORE p_j!
    // Simple exact topological scheduling:
    // Find a valid pivot assignment `pivot_for_out[j] = Some(gate_id)` via backtracking (m <= 2 in all gadgets!).
    let mut pivot_for_out: Vec<Option<usize>> = vec![None; m];
    fn find_pivots(
        j: usize,
        m: usize,
        out_gates: &[Vec<(usize, Fp)>],
        base_deps: &[HashSet<usize>],
        chosen: &mut Vec<Option<usize>>,
    ) -> bool {
        if j == m {
            // Check acyclicity of augmented dependency graph: for each output q with pivot p_q,
            // every other gate g in out_gates[q] must satisfy g -> p_q (i.e. p_q depends on g).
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
        // Try gates for output j, preferring unit (+/-1) coefficients so C-rows stay integer-clean!
        let mut ordered_cands: Vec<(usize, Fp)> = out_gates[j].iter().rev().copied().collect();
        ordered_cands.sort_by_key(|&(_, coeff)| {
            if coeff == Fp::ONE || coeff == Fp::ONE.neg() {
                0usize
            } else if coeff.to_signed_i64().is_some() {
                1usize
            } else {
                2usize
            }
        });
        for (g, _) in ordered_cands {
            if !chosen[..j].contains(&Some(g)) {
                chosen[j] = Some(g);
                if find_pivots(j + 1, m, out_gates, base_deps, chosen) {
                    return true;
                }
            }
        }
        false
    }

    let all_pivoted = find_pivots(0, m, &out_gates, &deps, &mut pivot_for_out);
    if !all_pivoted {
        pivot_for_out = vec![None; m];
    }

    // Build topological order respecting base_deps + pivot ordering constraints.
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

    // Map gates to witness columns or eliminated output expressions!
    // Witness columns:
    // 0: "1"
    // 1..=num_inputs: input_names
    // next `num_aux`: unpivoted gates w_aux
    // last `m`: output_names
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

    // Express every gate `gid` as a linear combination over witness columns `0..num_witness`:
    // - If `gid` is unpivoted, `expr[gid] = 1 * w_col(gid)`.
    // - If `gid` is pivoted by output `q`:
    //   `out_q = c0 + sum_i a_i x_i + alpha * gid + sum_{other g} beta_g * expr[g]`
    //   => `gid = alpha^{-1} * (y_q - c0 - sum_i a_i x_i - sum_{other g} beta_g * expr[g])`!
    // Because `topo` places all `other g` in `out_q` BEFORE `gid`, `expr[g]` is ALREADY computed!
    let mut gate_col_expr: Vec<BTreeMap<usize, Fp>> = vec![BTreeMap::new(); k];

    let eval_lf_to_cols = |lf: &LinForm, gate_col_expr: &[BTreeMap<usize, Fp>]| -> BTreeMap<usize, Fp> {
        let mut map: BTreeMap<usize, Fp> = BTreeMap::new();
        if !lf.const_term.is_zero() {
            map.insert(0, lf.const_term);
        }
        for &(t, c) in &lf.terms {
            match t {
                Term::Input(i) => {
                    let col = 1 + i;
                    let nv = map.get(&col).copied().unwrap_or(Fp::ZERO).add(c);
                    if nv.is_zero() {
                        map.remove(&col);
                    } else {
                        map.insert(col, nv);
                    }
                }
                Term::Prod(gid) => {
                    for (&col, &gc) in &gate_col_expr[gid] {
                        let nv = map.get(&col).copied().unwrap_or(Fp::ZERO).add(c.mul(gc));
                        if nv.is_zero() {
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
            // Reconstruct gid expression from outputs[q]
            let out_lf = &outputs[q];
            let mut alpha = Fp::ZERO;
            let mut rest_lf = LinForm::constant(out_lf.const_term);
            for &(t, c) in &out_lf.terms {
                if t == Term::Prod(gid) {
                    alpha = c;
                } else {
                    rest_lf.terms.push((t, c));
                }
            }
            let inv_alpha = alpha.inv();
            let rest_map = eval_lf_to_cols(&rest_lf, &gate_col_expr);
            let mut gexpr = BTreeMap::new();
            let out_col = output_cols[q];
            gexpr.insert(out_col, inv_alpha);
            for (col, rc) in rest_map {
                let term = rc.mul(inv_alpha).neg();
                if !term.is_zero() {
                    gexpr.insert(col, term);
                }
            }
            gate_col_expr[gid] = gexpr;
            out_col
        } else {
            let col = gate_aux_col[gid].unwrap();
            let mut gexpr = BTreeMap::new();
            gexpr.insert(col, Fp::ONE);
            gate_col_expr[gid] = gexpr;
            col
        };

        let cmap = gate_col_expr[gid].clone();
        let a_vec: Vec<(usize, Fp)> = amap.into_iter().collect();
        let b_vec: Vec<(usize, Fp)> = bmap.into_iter().collect();
        let c_vec: Vec<(usize, Fp)> = cmap.into_iter().collect();

        formulas_human.push(format!(
            "({}) * ({}) = {}",
            format_sparse_row(&a_vec, &witness_names),
            format_sparse_row(&b_vec, &witness_names),
            format_sparse_row(&c_vec, &witness_names),
        ));

        a_rows.push(a_vec);
        b_rows.push(b_vec);
        c_rows.push(c_vec);
        solve_col.push(scol);
    }

    // Fallback if any output was not pivoted (e.g., purely linear output or shared single gate):
    // emit `1 * out_expr = y_q`.
    if !all_pivoted {
        for (q, out_lf) in outputs.iter().enumerate() {
            let amap = vec![(0usize, Fp::ONE)];
            let bmap: Vec<(usize, Fp)> = eval_lf_to_cols(out_lf, &gate_col_expr).into_iter().collect();
            let ocol = output_cols[q];
            let cmap = vec![(ocol, Fp::ONE)];
            formulas_human.push(format!(
                "1 * ({}) = {}",
                format_sparse_row(&bmap, &witness_names),
                witness_names[ocol]
            ));
            a_rows.push(amap);
            b_rows.push(bmap);
            c_rows.push(cmap);
            solve_col.push(ocol);
        }
    }

    let mut sys = R1csSystem {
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

pub fn format_sparse_row(row: &[(usize, Fp)], names: &[String]) -> String {
    if row.is_empty() {
        return "0".to_string();
    }
    let mut parts = Vec::new();
    for (idx, &(col, coeff)) in row.iter().enumerate() {
        let name = &names[col];
        let signed = coeff.to_signed_i64();
        if col == 0 {
            let s = match signed {
                Some(v) => format!("{}", v),
                None => format!("{}", coeff.0),
            };
            if idx == 0 {
                parts.push(s);
            } else if let Some(v) = signed {
                if v < 0 {
                    parts.push(format!("- {}", -v));
                } else {
                    parts.push(format!("+ {}", v));
                }
            } else {
                parts.push(format!("+ {}", coeff.0));
            }
        } else if let Some(v) = signed {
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
        } else if idx == 0 {
            parts.push(format!("{}*{}", coeff.0, name));
        } else {
            parts.push(format!("+ {}*{}", coeff.0, name));
        }
    }
    parts.join(" ")
}

/// Baseline 1: Naïve syntax-directed R1CS lowering (no CSE, no algebraic rewriting;
/// linear ops and scalar mults are still folded for free as in standard R1CS).
pub fn compile_naive_r1cs(
    num_inputs: usize,
    input_names: &[String],
    output_names: &[String],
    asts: &[Ast],
) -> R1csSystem {
    let mut raw_gates: Vec<(LinForm, LinForm)> = Vec::new();
    fn lower_naive(ast: &Ast, raw_gates: &mut Vec<(LinForm, LinForm)>) -> LinForm {
        match ast {
            Ast::Const(c) => LinForm::constant(*c),
            Ast::Var(i) => LinForm::single_term(Term::Input(*i), Fp::ONE),
            Ast::Add(a, b) => {
                let la = lower_naive(a, raw_gates);
                let lb = lower_naive(b, raw_gates);
                la.add(&lb)
            }
            Ast::Sub(a, b) => {
                let la = lower_naive(a, raw_gates);
                let lb = lower_naive(b, raw_gates);
                la.sub(&lb)
            }
            Ast::Mul(a, b) => {
                let la = lower_naive(a, raw_gates);
                let lb = lower_naive(b, raw_gates);
                if la.is_zero() || lb.is_zero() {
                    LinForm::zero()
                } else if la.is_const() {
                    lb.scale(la.const_term)
                } else if lb.is_const() {
                    la.scale(lb.const_term)
                } else {
                    let gid = raw_gates.len();
                    raw_gates.push((la, lb));
                    LinForm::single_term(Term::Prod(gid), Fp::ONE)
                }
            }
        }
    }
    let outputs: Vec<LinForm> = asts.iter().map(|a| lower_naive(a, &mut raw_gates)).collect();
    compile_gates_to_r1cs(num_inputs, input_names, output_names, &raw_gates, &outputs)
}

/// Baseline 2: Greedy Common-Subexpression Elimination (`CSE`) with commutative & scalar normalization
/// (exact hash-consing of identical multiplication gates, without algebraic associativity/factoring/Karatsuba).
pub fn compile_cse_r1cs(
    num_inputs: usize,
    input_names: &[String],
    output_names: &[String],
    asts: &[Ast],
) -> R1csSystem {
    let mut arena = R1csArena::new();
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

    // Rescale any single-use gate whose monic normalization introduced modular fractions in its child!
    let k = raw_gates.len();
    let mut uses: Vec<Vec<Fp>> = vec![Vec::new(); k];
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
    let mut gate_rescale: Vec<Fp> = vec![Fp::ONE; k];
    for gid in 0..k {
        if uses[gid].len() == 1 {
            let c = uses[gid][0];
            if c != Fp::ONE && c != Fp::ONE.neg() {
                // Absorb scalar `c` into the side of `raw_gates[gid]` that has more non-integer coefficients
                let non_small_l = raw_gates[gid]
                    .0
                    .terms
                    .iter()
                    .filter(|&&(_, sc)| sc.to_signed_i64().is_none())
                    .count();
                let non_small_r = raw_gates[gid]
                    .1
                    .terms
                    .iter()
                    .filter(|&&(_, sc)| sc.to_signed_i64().is_none())
                    .count();
                if non_small_l > 0 || non_small_r > 0 {
                    if non_small_l >= non_small_r {
                        raw_gates[gid].0 = raw_gates[gid].0.scale(c);
                    } else {
                        raw_gates[gid].1 = raw_gates[gid].1.scale(c);
                    }
                    gate_rescale[gid] = c.inv();
                }
            }
        }
        // Apply earlier `gate_rescale` to `raw_gates[gid]`'s own terms
        let apply_rescale = |lf: &mut LinForm, gate_rescale: &[Fp]| {
            for &mut (t, ref mut coeff) in &mut lf.terms {
                if let Term::Prod(child) = t {
                    *coeff = coeff.mul(gate_rescale[child]);
                }
            }
        };
        apply_rescale(&mut raw_gates[gid].0, &gate_rescale);
        apply_rescale(&mut raw_gates[gid].1, &gate_rescale);
    }
    for out in &mut mapped_roots {
        for &mut (t, ref mut coeff) in &mut out.terms {
            if let Term::Prod(child) = t {
                *coeff = coeff.mul(gate_rescale[child]);
            }
        }
    }

    compile_gates_to_r1cs(num_inputs, input_names, output_names, &raw_gates, &mapped_roots)
}

// ============================================================================
// `Sim` Coupled Parallel Tempering + Two-Part MDL Rewriter over R1csArena
// ============================================================================

/// Propose one exact equivalence-preserving algebraic move on `roots` over `F_p`.
/// Zero gadget-specific templates: uses only commutative-algebra axioms:
///   1. Distributive Factoring: `sum_{k in S} c_k (F * B_k) -> F * (sum_{k in S} c_k B_k)`
///   2. Partial Distributive Split: `(A_1 + A_2) * B -> A_1 * B + A_2 * B`
///   3. Binary Associativity: `(A * B) * C -> A * (B * C)` or `B * (A * C)`
///   4. Bilinear / Karatsuba Completion: `c_1(A * D) + c_2(B * C) -> (A + B)(c_2 C + c_1 D) - c_2(A * C) - c_1(B * D)`
///      (and sign variant `(A - B)(c_2 C - c_1 D) - c_2(A * C) + c_1(B * D)`)
///   5. Binomial Polarization: `2 c (A * B) -> c ((A + B)^2 - A^2 - B^2)`
fn propose_algebraic_move(
    arena: &mut R1csArena,
    roots: &[LinForm],
    rng: &mut SplitMix64,
) -> Option<Vec<LinForm>> {
    let reach = arena.reachable_gates(roots);
    // Collect candidate linear forms to transform: either one of `roots` or one of `gates[gid]`
    // (either transforming a gate itself via assoc/split, or transforming a `LinForm` inside a gate or root).
    let move_kind = rng.gen_usize(100);

    if move_kind < 34 {
        // Move 1: Distributive Factoring on a LinForm (root or gate child)
        propose_distributive_factor(arena, roots, &reach, rng)
    } else if move_kind < 56 {
        // Move 3: Associativity on a reachable ProdGate `(A * B) * C -> A * (B * C)`
        propose_associativity(arena, roots, &reach, rng)
    } else if move_kind < 74 {
        // Move 2: Partial/Full Distributive Split `(A_1 + A_2) * B -> A_1 * B + A_2 * B`
        propose_distributive_split(arena, roots, &reach, rng)
    } else if move_kind < 86 {
        // Move 6: 1-Step Estrin/Associative Tunneling `A * (B_rest + c*(C*D)) -> A*B_rest + c*((A*C)*D)`
        propose_nested_assoc_tunnel(arena, roots, &reach, rng)
    } else if move_kind < 96 {
        // Move 4: General Bilinear / Karatsuba Completion on two product terms in a LinForm
        propose_bilinear_completion(arena, roots, &reach, rng)
    } else {
        // Move 5: Binomial Polarization `c (A * B) -> (c/2) ((A + B)^2 - A^2 - B^2)`
        propose_binomial_polarization(arena, roots, &reach, rng)
    }
}

/// Helper: pick a random `LinForm` target (either `Root(idx)` or `GateSide(gid, is_right)`)
/// that has at least `min_prod_terms` product terms.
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

/// Move 1: Distributive Factoring `sum_{k in S} c_k (F * B_k) -> F * (sum_{k in S} c_k B_k)`.
fn propose_distributive_factor(
    arena: &mut R1csArena,
    roots: &[LinForm],
    reach: &[usize],
    rng: &mut SplitMix64,
) -> Option<Vec<LinForm>> {
    let locs = collect_lf_locs(arena, roots, reach, 2);
    if locs.is_empty() {
        return None;
    }
    let loc = locs[rng.gen_usize(locs.len())];
    let lf = get_lf(arena, roots, loc);

    // Map each factor `F` -> list of `(term_index_in_lf, gid, coeff, cofactor_B)`
    let mut factor_groups: HashMap<LinForm, Vec<(usize, Fp, LinForm)>> = HashMap::new();
    for (t_idx, &(t, coeff)) in lf.terms.iter().enumerate() {
        if let Term::Prod(gid) = t {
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

    let mut candidates: Vec<(LinForm, Vec<(usize, Fp, LinForm)>)> = factor_groups
        .into_iter()
        .filter(|(_, v)| v.len() >= 2)
        .collect();
    if candidates.is_empty() {
        return None;
    }
    candidates.sort_by(|a, b| b.1.len().cmp(&a.1.len()));

    // Prefer highest-fanout common factor (50%) or uniform exploration across all common factors (50%).
    let pick_idx = if rng.gen_bool(0.5) {
        0
    } else {
        rng.gen_usize(candidates.len())
    };
    let (factor_f, group) = &candidates[pick_idx];
    // Either factor ALL matching terms (65%) or a random subset of size >= 2 (35%) so balanced trees are reachable!
    let selected: Vec<(usize, Fp, LinForm)> = if group.len() == 2 || rng.gen_bool(0.65) {
        group.clone()
    } else {
        // Pick 2 distinct entries at random
        let i1 = rng.gen_usize(group.len());
        let mut i2 = rng.gen_usize(group.len() - 1);
        if i2 >= i1 {
            i2 += 1;
        }
        vec![group[i1].clone(), group[i2].clone()]
    };

    let selected_indices: HashSet<usize> = selected.iter().map(|&(idx, _, _)| idx).collect();
    let mut base = LinForm::constant(lf.const_term);
    for (idx, &(t, c)) in lf.terms.iter().enumerate() {
        if !selected_indices.contains(&idx) {
            base.terms.push((t, c));
        }
    }

    let mut sum_b = LinForm::zero();
    for &(_, coeff, ref b_lf) in &selected {
        sum_b = sum_b.add_scaled(b_lf, coeff);
    }
    let factored = arena.mul(factor_f, &sum_b);
    let new_lf = base.add(&factored);
    if new_lf == lf {
        return None;
    }
    Some(replace_lf_at_loc(arena, roots, loc, new_lf))
}

/// Move 3: Associativity `(A * B) * C -> A * (B * C)` or `B * (A * C)`.
fn propose_associativity(
    arena: &mut R1csArena,
    roots: &[LinForm],
    reach: &[usize],
    rng: &mut SplitMix64,
) -> Option<Vec<LinForm>> {
    // Collect gates `gid` where `left` or `right` is `0 + c * Prod(inner_gid)` (pure single product).
    let mut assoc_cands: Vec<(usize, bool, usize, Fp)> = Vec::new();
    for &gid in reach {
        let g = &arena.gates[gid];
        if g.left.const_term.is_zero() && g.left.terms.len() == 1 {
            if let (Term::Prod(inner), c) = g.left.terms[0] {
                assoc_cands.push((gid, false, inner, c));
            }
        }
        if g.right.const_term.is_zero() && g.right.terms.len() == 1 {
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

    // (inner.left * inner.right) * other -> either inner.left * (inner.right * other) or inner.right * (inner.left * other)
    let new_prod = if rng.gen_bool(0.5) {
        let bc = arena.mul(&inner.right, &other);
        arena.mul(&inner.left, &bc).scale(scale_c)
    } else {
        let ac = arena.mul(&inner.left, &other);
        arena.mul(&inner.right, &ac).scale(scale_c)
    };

    if new_prod == LinForm::single_term(Term::Prod(gid), Fp::ONE) {
        return None;
    }
    Some(arena.subst_gate_global(roots, gid, &new_prod))
}

/// Move 2: Partial Distributive Split `(A_1 + A_2) * B -> A_1 * B + A_2 * B`.
fn propose_distributive_split(
    arena: &mut R1csArena,
    roots: &[LinForm],
    reach: &[usize],
    rng: &mut SplitMix64,
) -> Option<Vec<LinForm>> {
    // Pick a gate `gid` where `left` or `right` has >= 2 additive components (including constant).
    let mut split_cands: Vec<(usize, bool)> = Vec::new();
    for &gid in reach {
        let g = &arena.gates[gid];
        if g.left.num_components() >= 2 {
            split_cands.push((gid, false));
        }
        if g.right.num_components() >= 2 {
            split_cands.push((gid, true));
        }
    }
    if split_cands.is_empty() {
        return None;
    }
    let (gid, split_right) = split_cands[rng.gen_usize(split_cands.len())];
    let g = arena.gates[gid].clone();
    let (target, other) = if split_right {
        (g.right, g.left)
    } else {
        (g.left, g.right)
    };

    // Either full distributive expansion (35%), strip constant (40%), or peel 1 random term (25%).
    if target.num_components() >= 3 && rng.gen_bool(0.35) {
        let mut acc = if !target.const_term.is_zero() {
            other.scale(target.const_term)
        } else {
            LinForm::zero()
        };
        for &(t, c) in &target.terms {
            let single = LinForm::single_term(t, c);
            let m = arena.mul(&single, &other);
            acc = acc.add(&m);
        }
        return Some(arena.subst_gate_global(roots, gid, &acc));
    }

    let (part1, part2) = if !target.const_term.is_zero() && rng.gen_bool(0.6) {
        let p1 = LinForm::constant(target.const_term);
        let p2 = LinForm {
            const_term: Fp::ZERO,
            terms: target.terms.clone(),
        };
        (p1, p2)
    } else if !target.terms.is_empty() {
        let pick = rng.gen_usize(target.terms.len());
        let (t, c) = target.terms[pick];
        let p1 = LinForm::single_term(t, c);
        let p2 = target.sub(&p1);
        (p1, p2)
    } else {
        return None;
    };

    let m1 = arena.mul(&part1, &other);
    let m2 = arena.mul(&part2, &other);
    let replacement = m1.add(&m2);
    Some(arena.subst_gate_global(roots, gid, &replacement))
}

/// Move 4: General Bilinear / Karatsuba Completion on two product terms in a `LinForm`:
/// `c_1 (A * D) + c_2 (B * C) = (A + B)(c_2 C + c_1 D) - c_2 (A * C) - c_1 (B * D)`
/// (and sign flip `B -> -B, C -> -C`: `(A - B)(c_1 D - c_2 C) + c_2 (A * C) + c_1 (B * D)`).
fn propose_bilinear_completion(
    arena: &mut R1csArena,
    roots: &[LinForm],
    reach: &[usize],
    rng: &mut SplitMix64,
) -> Option<Vec<LinForm>> {
    let locs = collect_lf_locs(arena, roots, reach, 2);
    if locs.is_empty() {
        return None;
    }
    let loc = locs[rng.gen_usize(locs.len())];
    let lf = get_lf(arena, roots, loc);

    let prod_positions: Vec<(usize, usize, Fp)> = lf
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

    // Identity: c1*(a*d) + c2*(b*c) = (a + s*b)*(s*c2*c + c1*d) - s*c2*(a*c) - s*c1*(b*d) for s in {+1, -1}
    let s = if rng.gen_bool(0.5) {
        Fp::ONE
    } else {
        Fp::ONE.neg()
    };
    let sc1 = s.mul(c1);
    let sc2 = s.mul(c2);

    let lhs_factor = a.add_scaled(&b, s);
    let rhs_factor = d.scale(c1).add_scaled(&c, sc2);
    let m_karatsuba = arena.mul(&lhs_factor, &rhs_factor);
    let m_ac = arena.mul(&a, &c);
    let m_bd = arena.mul(&b, &d);

    let mut base = LinForm::constant(lf.const_term);
    for (idx, &(t, coeff)) in lf.terms.iter().enumerate() {
        if idx != idx1 && idx != idx2 {
            base.terms.push((t, coeff));
        }
    }
    let new_lf = base
        .add(&m_karatsuba)
        .add_scaled(&m_ac, sc2.neg())
        .add_scaled(&m_bd, sc1.neg());

    if new_lf == lf {
        return None;
    }
    Some(replace_lf_at_loc(arena, roots, loc, new_lf))
}

/// Move 5: Binomial Polarization `c * (A * B) -> (c / 2) * ((A + B)^2 - A^2 - B^2)`.
fn propose_binomial_polarization(
    arena: &mut R1csArena,
    roots: &[LinForm],
    reach: &[usize],
    rng: &mut SplitMix64,
) -> Option<Vec<LinForm>> {
    if reach.is_empty() {
        return None;
    }
    let gid = reach[rng.gen_usize(reach.len())];
    let g = arena.gates[gid].clone();
    if g.left == g.right {
        return None;
    }
    let inv2 = Fp::from_i64(2).inv();
    let sum = g.left.add(&g.right);
    let sq_sum = arena.mul(&sum, &sum);
    let sq_a = arena.mul(&g.left, &g.left);
    let sq_b = arena.mul(&g.right, &g.right);
    let replacement = sq_sum.sub(&sq_a).sub(&sq_b).scale(inv2);
    Some(arena.subst_gate_global(roots, gid, &replacement))
}

/// Move 6: 1-Step Associative-Distributive Tunneling:
/// `A * (B_rest + c * (C * D)) -> A * B_rest + c * ((A * C) * D)` (or `((A * D) * C)`).
/// Bridges nested Horner chains and quadratic-basis (Estrin / Paterson-Stockmeyer) schemes across 0-energy barriers.
fn propose_nested_assoc_tunnel(
    arena: &mut R1csArena,
    roots: &[LinForm],
    reach: &[usize],
    rng: &mut SplitMix64,
) -> Option<Vec<LinForm>> {
    let mut cands: Vec<(usize, bool, usize, Fp)> = Vec::new();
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
    let b_rest = sum_side.sub(&LinForm::single_term(Term::Prod(inner_gid), coeff));
    let ab = arena.mul(&a_factor, &b_rest);
    let re_assoc = if rng.gen_bool(0.5) {
        let ac = arena.mul(&a_factor, &inner.left);
        arena.mul(&ac, &inner.right)
    } else {
        let ad = arena.mul(&a_factor, &inner.right);
        arena.mul(&ad, &inner.left)
    };
    let replacement = ab.add_scaled(&re_assoc, coeff);
    if replacement == LinForm::single_term(Term::Prod(gid), Fp::ONE) {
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

/// Run `Sim` Coupled Parallel Tempering + Two-Part MDL to compress a ZK-SNARK gadget into minimal R1CS.
pub fn optimize_r1cs_parallel_tempering(
    num_inputs: usize,
    input_names: &[String],
    output_names: &[String],
    asts: &[Ast],
    num_replicas: usize,
    steps_per_replica: usize,
    seed: u64,
) -> R1csSystem {
    let mut arena = R1csArena::new();
    let init_roots: Vec<LinForm> = asts.iter().map(|a| arena.lower_ast(a)).collect();
    let init_sys = compile_arena_roots(&arena, num_inputs, input_names, output_names, &init_roots);

    let mut best_roots = init_roots.clone();
    let mut best_sys = init_sys.clone();

    let mut rng = SplitMix64::new(seed);
    let eval_energy = |arena: &R1csArena, roots: &[LinForm]| -> f64 {
        let sys = compile_arena_roots(arena, num_inputs, input_names, output_names, roots);
        sys.mdl_cost
    };

    // Geometric inverse-temperature ladder: T_min = 0.05 up to T_max = 75.0
    // Upper-half replicas receive a brief random associative parenthesization scramble so replicas
    // explore multiple factoring orders (e.g., Paterson-Stockmeyer vs univariate Horner).
    let t_min = 0.05_f64;
    let t_max = 75.0_f64;
    let mut replicas = Vec::with_capacity(num_replicas);
    for r in 0..num_replicas {
        let frac = if num_replicas > 1 {
            (r as f64) / ((num_replicas - 1) as f64)
        } else {
            0.0
        };
        let temp = t_min * (t_max / t_min).powf(frac);
        let mut rep_roots = init_roots.clone();
        if r >= 2 {
            let scramble_steps = 4 + (r % 6) * 3;
            for _ in 0..scramble_steps {
                let reach = arena.reachable_gates(&rep_roots);
                if let Some(next_r) = propose_associativity(&mut arena, &rep_roots, &reach, &mut rng) {
                    if arena.reachable_gates(&next_r).len() <= 14 {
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
                // Bound runaway hot-replica bloat (> 40 reachable gates)
                if arena.reachable_gates(&cand_roots).len() <= 40 {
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

        // Coupled Parallel Tempering adjacent replica swap every 5 steps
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

        // Periodic arena garbage collection so memory stays tiny
        if (step + 1) % 1500 == 0 && arena.gates.len() > 4000 {
            let mut new_arena = R1csArena::new();
            let rebuild = |old_arena: &R1csArena, new_arena: &mut R1csArena, roots: &[LinForm]| -> Vec<LinForm> {
                let reach = old_arena.reachable_gates(roots);
                let mut map: HashMap<usize, LinForm> = HashMap::with_capacity(reach.len());
                let rebuild_lf = |lf: &LinForm, map: &HashMap<usize, LinForm>| -> LinForm {
                    let mut acc = LinForm::constant(lf.const_term);
                    for &(t, c) in &lf.terms {
                        match t {
                            Term::Input(idx) => {
                                acc = acc.add(&LinForm::single_term(Term::Input(idx), c));
                            }
                            Term::Prod(gid) => {
                                acc = acc.add_scaled(&map[&gid], c);
                            }
                        }
                    }
                    acc
                };
                for gid in reach {
                    let g = &old_arena.gates[gid];
                    let nl = rebuild_lf(&g.left, &map);
                    let nr = rebuild_lf(&g.right, &map);
                    let p = new_arena.mul(&nl, &nr);
                    map.insert(gid, p);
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

    // Final deterministic greedy valley-quench polish from best_roots
    let mut improved = true;
    while improved {
        improved = false;
        let mut quench_rng = SplitMix64::new(0xC0FFEE_1234_5678);
        for _ in 0..800 {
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
// Benchmark Suite: 7 Realistic ZK-SNARK Gadgets over F_p
// ============================================================================

pub struct ZkGadgetSpec {
    pub name: &'static str,
    pub description: &'static str,
    pub input_names: Vec<String>,
    pub output_names: Vec<String>,
    pub asts: Vec<Ast>,
}

fn power_chain_ast(var_idx: usize, exp: usize) -> Ast {
    assert!(exp >= 1);
    let mut cur = Ast::v(var_idx);
    for _ in 1..exp {
        cur = Ast::mul(cur, Ast::v(var_idx));
    }
    cur
}

pub fn build_zk_gadgets() -> Vec<ZkGadgetSpec> {
    let mut gadgets = Vec::new();

    // 1. Poseidon S-box x^5
    gadgets.push(ZkGadgetSpec {
        name: "poseidon_sbox_x5",
        description: "Poseidon ZK-hash power S-box y = x^5",
        input_names: vec!["x".into()],
        output_names: vec!["y".into()],
        asts: vec![power_chain_ast(0, 5)],
    });

    // 2. Rescue-Prime S-box x^7
    gadgets.push(ZkGadgetSpec {
        name: "rescue_sbox_x7",
        description: "Rescue-Prime ZK-hash power S-box y = x^7",
        input_names: vec!["x".into()],
        output_names: vec!["y".into()],
        asts: vec![power_chain_ast(0, 7)],
    });

    // 3. MiMC S-box x^11
    gadgets.push(ZkGadgetSpec {
        name: "mimc_sbox_x11",
        description: "MiMC cryptographic power S-box y = x^11",
        input_names: vec!["x".into()],
        output_names: vec!["y".into()],
        asts: vec![power_chain_ast(0, 11)],
    });

    // 4. Elementary Symmetric Polynomial e_2(x1, x2, x3, x4) = sum_{1<=i<j<=4} x_i x_j
    {
        let (x1, x2, x3, x4) = (Ast::v(0), Ast::v(1), Ast::v(2), Ast::v(3));
        let e2 = Ast::add(
            Ast::add(
                Ast::add(Ast::mul(x1.clone(), x2.clone()), Ast::mul(x1.clone(), x3.clone())),
                Ast::add(Ast::mul(x1, x4.clone()), Ast::mul(x2.clone(), x3.clone())),
            ),
            Ast::add(Ast::mul(x2, x4.clone()), Ast::mul(x3, x4)),
        );
        gadgets.push(ZkGadgetSpec {
            name: "elementary_sym_e2_4vars",
            description: "Degree-2 elementary symmetric polynomial sum_{1<=i<j<=4} x_i x_j",
            input_names: vec!["x1".into(), "x2".into(), "x3".into(), "x4".into()],
            output_names: vec!["e2".into()],
            asts: vec![e2],
        });
    }

    // 5. 2-Bit ZK Lookup / 4-Way Mux: s0*s1*v3 + s0*(1-s1)*v2 + (1-s0)*s1*v1 + (1-s0)*(1-s1)*v0
    {
        let (s0, s1) = (Ast::v(0), Ast::v(1));
        let (v0, v1, v2, v3) = (Ast::v(2), Ast::v(3), Ast::v(4), Ast::v(5));
        let one = Ast::c(1);
        let ns0 = Ast::sub(one.clone(), s0.clone());
        let ns1 = Ast::sub(one, s1.clone());
        let t3 = Ast::mul(Ast::mul(s0.clone(), s1.clone()), v3);
        let t2 = Ast::mul(Ast::mul(s0, ns1.clone()), v2);
        let t1 = Ast::mul(Ast::mul(ns0.clone(), s1), v1);
        let t0 = Ast::mul(Ast::mul(ns0, ns1), v0);
        let mux4 = Ast::add(Ast::add(t3, t2), Ast::add(t1, t0));
        gadgets.push(ZkGadgetSpec {
            name: "zk_mux4_dot_product",
            description: "4-input 2-bit ZK lookup multiplexer s0*s1*v3 + s0*(1-s1)*v2 + (1-s0)*s1*v1 + (1-s0)*(1-s1)*v0",
            input_names: vec!["s0".into(), "s1".into(), "v0".into(), "v1".into(), "v2".into(), "v3".into()],
            output_names: vec!["out".into()],
            asts: vec![mux4],
        });
    }

    // 6. Expanded Degree-4 Bivariate Polynomial Verification Gadget P(x, y) in F_p[x, y]
    {
        // Dense degree-4 bivariate polynomial with prime coefficients:
        // P(x, y) = 1 + 2x + 3y + 5x^2 + 7xy + 11y^2
        //         + 13x^3 + 17x^2 y + 19x y^2 + 23y^3
        //         + 29x^4 + 31x^3 y + 37x^2 y^2 + 41x y^3 + 43y^4
        let monom = |c: i64, dx: usize, dy: usize| -> Ast {
            let mut factors: Vec<Ast> = Vec::new();
            for _ in 0..dx {
                factors.push(Ast::v(0));
            }
            for _ in 0..dy {
                factors.push(Ast::v(1));
            }
            if factors.is_empty() {
                Ast::c(c)
            } else {
                let mut prod = factors.remove(0);
                for f in factors {
                    prod = Ast::mul(prod, f);
                }
                Ast::mul(Ast::c(c), prod)
            }
        };
        let terms = vec![
            monom(1, 0, 0),
            monom(2, 1, 0),
            monom(3, 0, 1),
            monom(5, 2, 0),
            monom(7, 1, 1),
            monom(11, 0, 2),
            monom(13, 3, 0),
            monom(17, 2, 1),
            monom(19, 1, 2),
            monom(23, 0, 3),
            monom(29, 4, 0),
            monom(31, 3, 1),
            monom(37, 2, 2),
            monom(41, 1, 3),
            monom(43, 0, 4),
        ];
        let mut poly = terms[0].clone();
        for t in terms.into_iter().skip(1) {
            poly = Ast::add(poly, t);
        }
        gadgets.push(ZkGadgetSpec {
            name: "poly_horner_bivariate",
            description: "Expanded dense degree-4 bivariate polynomial verification gadget in F_p[x, y] (15 monomials)",
            input_names: vec!["x".into(), "y".into()],
            output_names: vec!["p_xy".into()],
            asts: vec![poly],
        });
    }

    // 7. Twisted Edwards Elliptic-Curve Point Addition Numerators:
    //    Nx = x1*y2 + y1*x2,  Ny = y1*y2 - a*x1*x2  (with BabyJubJub constant a = 168700)
    {
        let (x1, y1, x2, y2) = (Ast::v(0), Ast::v(1), Ast::v(2), Ast::v(3));
        let a_curve = Ast::c(168700);
        let nx = Ast::add(Ast::mul(x1.clone(), y2.clone()), Ast::mul(y1.clone(), x2.clone()));
        let ny = Ast::sub(Ast::mul(y1, y2), Ast::mul(a_curve, Ast::mul(x1, x2)));
        gadgets.push(ZkGadgetSpec {
            name: "edwards_curve_add_num",
            description: "Twisted Edwards curve addition numerators Nx = x1*y2 + y1*x2, Ny = y1*y2 - 168700*x1*x2",
            input_names: vec!["x1".into(), "y1".into(), "x2".into(), "y2".into()],
            output_names: vec!["Nx".into(), "Ny".into()],
            asts: vec![nx, ny],
        });
    }

    gadgets
}
