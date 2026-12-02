//! Flexible Rissanen Minimum Description Length (MDL) Loss Functionals
//! including exact `clean_latex` (`lenl` from `sim.sage`), fast AST token MDL,
//! Rissanen universal integer/DAG coding, and automatic Two-Part MDL dictionary discovery.

use crate::arena::{Arena, Node, NodeId, OpKind, Rat, SymId};
use crate::poly::{canonical_poly_signature, MultiPoly, PolyContextVars};
use crate::rng::FxHashMap;

/// Core interface for any simplicity / description-length metric in `Sim`.
pub trait MdlLoss: Send + Sync {
    /// Single-part description length `L(F)` of expression `root`.
    fn energy(&self, arena: &Arena, root: NodeId) -> f64;

    /// Full Rissanen Two-Part MDL: `L(D) + L(F | D)`.
    fn two_part_energy(&self, arena: &Arena, root: NodeId, dict: &[(SymId, NodeId)]) -> f64 {
        let mut total = self.energy(arena, root);
        for &(sym, def) in dict {
            let sym_node_cost = self.sym_cost(arena, sym);
            total += self.dict_header_cost() + sym_node_cost + self.energy(arena, def);
        }
        total
    }

    fn dict_header_cost(&self) -> f64 {
        4.0
    }

    fn sym_cost(&self, _arena: &Arena, _sym: SymId) -> f64 {
        1.0
    }
}

/// Fast & configurable reproduction of Carlos Rodriguez's `lenl(ex, specials, multiplier)`
/// from `sim.sage`, offering both zero-allocation AST evaluation (default, ~100x faster)
/// and exact `clean_latex` string evaluation.
#[derive(Clone, Debug)]
pub struct LatexSimLoss {
    /// Penalty weight for `\sqrt` (corresponds to `multiplier` in `sim.sage`, default `2.0`,
    /// or `10.0` in `my2circs.ipynb` to merge separate square roots!).
    pub sqrt_multiplier: f64,
    /// Custom penalties/multipliers on specific symbol names (e.g. `"C" -> 5.0`).
    pub special_syms: FxHashMap<String, f64>,
    /// Custom operator costs.
    pub op_costs: FxHashMap<OpKind, f64>,
    /// Fixed overhead per auxiliary definition in Two-Part MDL (`z_k := expr`).
    pub header_cost: f64,
    /// If true, renders full LaTeX string and runs exact `clean_latex` character count.
    /// If false (default), evaluates the calibrated zero-allocation AST functional directly.
    pub exact_string_mode: bool,
}

impl Default for LatexSimLoss {
    fn default() -> Self {
        Self {
            sqrt_multiplier: 2.0,
            special_syms: FxHashMap::default(),
            op_costs: FxHashMap::default(),
            header_cost: 5.0,
            exact_string_mode: false,
        }
    }
}

impl LatexSimLoss {
    pub fn with_sqrt_multiplier(mut self, m: f64) -> Self {
        self.sqrt_multiplier = m;
        self
    }

    pub fn with_exact_latex(mut self, exact: bool) -> Self {
        self.exact_string_mode = exact;
        self
    }

    pub fn with_special_sym(mut self, sym: &str, mult: f64) -> Self {
        self.special_syms.insert(sym.to_string(), mult);
        self
    }

    /// Exact port of `clean_latex(ex, specials, multiplier)` in `sim.sage` (lines 291-340).
    pub fn clean_latex_len(&self, latex_str: &str) -> usize {
        let mut s = latex_str.to_string();
        // 1. Replace `\sqrt` with `#` * sqrt_multiplier
        let sqrt_rep = "#".repeat(self.sqrt_multiplier.round().max(0.0) as usize);
        s = s.replace("\\sqrt", &sqrt_rep);

        // 2. Replace special symbol substrings
        for (spec, &mult) in &self.special_syms {
            let rep = "#".repeat(mult.round().max(0.0) as usize);
            s = s.replace(spec, &rep);
        }

        // 3. Remove `\left` and `\right` sizing commands (keep parens `(` `)`) and spacing `\,`
        s = s.replace("\\left", "");
        s = s.replace("\\right", "");
        s = s.replace("\\,", "");

        // 4. Scan single pass: strip whitespace, `{`, `}`, `,`, and collapse `\command` -> `#`
        let bytes = s.as_bytes();
        let mut count = 0usize;
        let mut i = 0;
        while i < bytes.len() {
            let b = bytes[i];
            if b.is_ascii_whitespace() || b == b'{' || b == b'}' || b == b',' {
                i += 1;
            } else if b == b'\\' {
                i += 1;
                while i < bytes.len() && bytes[i].is_ascii_alphabetic() {
                    i += 1;
                }
                count += 1; // `#`
            } else {
                count += 1;
                i += 1;
            }
        }
        count
    }

    fn ast_cost(&self, arena: &Arena, id: NodeId, parent_prec: u8) -> f64 {
        match arena.get(id) {
            Node::Rat(r) => rat_latex_cost(*r),
            Node::Sym(sid) => {
                let name = arena.sym_name(*sid);
                if let Some(&m) = self.special_syms.get(name) {
                    return m;
                }
                // Treat each mathematical variable (`\alpha`, `a_1`, `x`) as 1 atomic symbol token!
                1.0
            }
            Node::Add(terms) => {
                let mut sum = (terms.len().saturating_sub(1)) as f64; // `+` / `-` operators
                for &t in terms.iter() {
                    sum += self.ast_cost(arena, t, 1);
                }
                if parent_prec >= 2 {
                    sum += 2.0; // `(` `)`
                }
                sum
            }
            Node::Mul(factors) => {
                let mut has_den = false;
                let mut num_count = 0usize;
                let mut den_count = 0usize;
                let mut sum = 0.0;
                for &f in factors.iter() {
                    match arena.get(f) {
                        Node::Rat(r) => {
                            if r.is_neg_one() {
                                sum += 1.0; // `-`
                            } else {
                                if r.num.abs() != 1 {
                                    sum += int_digits(r.num.abs()) as f64;
                                    if r.num < 0 {
                                        sum += 1.0;
                                    }
                                    num_count += 1;
                                }
                                if r.den != 1 {
                                    has_den = true;
                                    sum += int_digits(r.den) as f64;
                                    den_count += 1;
                                }
                            }
                        }
                        Node::Op { op: OpKind::Pow, args } => {
                            if let Node::Rat(re) = *arena.get(args[1]) {
                                if re.num < 0 {
                                    has_den = true;
                                    den_count += 1;
                                    let pos = re.checked_neg().unwrap_or(Rat::ONE);
                                    sum += self.pow_rat_cost(arena, args[0], pos);
                                    continue;
                                }
                            }
                            num_count += 1;
                            sum += self.ast_cost(arena, f, 2);
                        }
                        _ => {
                            num_count += 1;
                            sum += self.ast_cost(arena, f, 2);
                        }
                    }
                }
                if has_den {
                    sum += 1.0; // `\frac` -> `#`
                    if num_count == 0 {
                        sum += 1.0; // numerator `1`
                    }
                    // Single denominator sum doesn't need outer parens inside `\frac{..}{den}`!
                    if den_count == 1 {
                        // check if single denominator was an Add that paid +2 parens
                        for &f in factors.iter() {
                            if let Node::Op { op: OpKind::Pow, args } = arena.get(f) {
                                if let Node::Rat(re) = *arena.get(args[1]) {
                                    if re.is_neg_one() && matches!(arena.get(args[0]), Node::Add(_)) {
                                        sum = (sum - 2.0).max(1.0);
                                    }
                                }
                            }
                        }
                    }
                }
                sum
            }
            Node::Op { op: OpKind::Pow, args } => {
                if let Node::Rat(re) = *arena.get(args[1]) {
                    if re.num < 0 {
                        let pos = re.checked_neg().unwrap_or(Rat::ONE);
                        let base_is_add = pos.is_one() && matches!(arena.get(args[0]), Node::Add(_));
                        let mut c = 2.0 + self.pow_rat_cost(arena, args[0], pos); // `\frac` + `1`
                        if base_is_add {
                            c = (c - 2.0).max(2.0);
                        }
                        return c;
                    }
                    return self.pow_rat_cost(arena, args[0], re);
                }
                1.0 + self.ast_cost(arena, args[0], 3) + self.ast_cost(arena, args[1], 0)
            }
            Node::Op { op, args } => {
                let base_c = self.op_costs.get(op).copied().unwrap_or(match op {
                    OpKind::Gp => 0.5,
                    OpKind::Wedge | OpKind::Cyclo => 2.0,
                    OpKind::Custom(idx) => arena.custom_op_meta(*idx).cost,
                    _ => 3.0, // `\sin(...)` -> `#(` + `)`
                });
                let mut sum = base_c;
                for &a in args.iter() {
                    sum += self.ast_cost(arena, a, 0);
                }
                sum
            }
        }
    }

    fn pow_rat_cost(&self, arena: &Arena, base: NodeId, pos_exp: Rat) -> f64 {
        if pos_exp.is_one() {
            return self.ast_cost(arena, base, 2);
        }
        if pos_exp.den == 2 {
            let inner = if pos_exp.num == 1 {
                self.ast_cost(arena, base, 0)
            } else {
                1.0 + (int_digits(pos_exp.num) as f64) + self.ast_cost(arena, base, 3)
            };
            return self.sqrt_multiplier + inner;
        }
        1.0 + rat_latex_cost(pos_exp) + self.ast_cost(arena, base, 3)
    }
}

impl MdlLoss for LatexSimLoss {
    fn energy(&self, arena: &Arena, root: NodeId) -> f64 {
        if self.exact_string_mode {
            let tex = arena.to_latex(root);
            self.clean_latex_len(&tex) as f64
        } else {
            self.ast_cost(arena, root, 0)
        }
    }

    fn dict_header_cost(&self) -> f64 {
        self.header_cost
    }
}

/// Information-theoretic Rissanen Universal Code Loss (in bits):
/// - Integers encoded with Rissanen's universal prior `L*(n) = 1 + log2|n| + log2(1 + log2|n|)`
/// - Operators & symbols weighted by Shannon codelength `-log2 P(s)`
/// - Configurable DAG sharing discount `dag_discount in [0.0, 1.0]`
#[derive(Clone, Debug)]
pub struct RissanenUniversalLoss {
    pub dag_discount: f64,
    pub radical_bits: f64,
    pub transcendental_bits: f64,
    pub header_bits: f64,
}

impl Default for RissanenUniversalLoss {
    fn default() -> Self {
        Self {
            dag_discount: 0.35,
            radical_bits: 6.5,
            transcendental_bits: 5.5,
            header_bits: 8.0,
        }
    }
}

/// Rissanen's universal prior codelength `L*(n)` in bits for an integer `n`.
pub fn rissanen_int_bits(n: i64) -> f64 {
    if n == 0 {
        return 1.5;
    }
    let a = (n.unsigned_abs() as f64).max(1.0);
    let sign_bit = if n < 0 { 1.0 } else { 0.3 };
    let l1 = a.log2();
    let l2 = (1.0 + l1).log2();
    1.0 + sign_bit + l1 + l2
}

impl RissanenUniversalLoss {
    fn local_node_bits(&self, arena: &Arena, id: NodeId) -> f64 {
        match arena.get(id) {
            Node::Rat(r) => {
                if r.den == 1 {
                    rissanen_int_bits(r.num)
                } else {
                    1.5 + rissanen_int_bits(r.num) + rissanen_int_bits(r.den)
                }
            }
            Node::Sym(_) => 3.0,
            Node::Add(xs) => 2.0 + 1.2 * ((xs.len() - 1) as f64),
            Node::Mul(xs) => 2.0 + 1.1 * ((xs.len() - 1) as f64),
            Node::Op { op: OpKind::Pow, args } => {
                if let Node::Rat(re) = *arena.get(args[1]) {
                    if re.den == 2 {
                        return self.radical_bits;
                    }
                }
                2.5
            }
            Node::Op { op, .. } => match op {
                OpKind::Custom(idx) => arena.custom_op_meta(*idx).cost,
                OpKind::Gp => 2.0,
                OpKind::Wedge | OpKind::Cyclo => 3.5,
                _ => self.transcendental_bits,
            },
        }
    }
}

impl MdlLoss for RissanenUniversalLoss {
    fn energy(&self, arena: &Arena, root: NodeId) -> f64 {
        let (order, counts) = arena.postorder_with_counts(root);
        let mut sub_tree_bits: FxHashMap<NodeId, f64> = FxHashMap::default();
        let mut unique_sum = 0.0;
        let ptr_bits = ((order.len().max(2)) as f64).log2();

        for &id in &order {
            let loc = self.local_node_bits(arena, id);
            let children_sum: f64 = match arena.get(id) {
                Node::Rat(_) | Node::Sym(_) => 0.0,
                Node::Add(xs) | Node::Mul(xs) | Node::Op { args: xs, .. } => {
                    xs.iter().map(|c| sub_tree_bits[c]).sum()
                }
            };
            sub_tree_bits.insert(id, loc + children_sum);
            let mult = counts[&id];
            unique_sum += loc + if mult > 1 {
                ((mult - 1) as f64) * ptr_bits * 0.5
            } else {
                0.0
            };
        }
        let tree_total = sub_tree_bits[&root];
        (1.0 - self.dag_discount) * tree_total + self.dag_discount * unique_sum
    }

    fn dict_header_cost(&self) -> f64 {
        self.header_bits
    }

    fn sym_cost(&self, _arena: &Arena, _sym: SymId) -> f64 {
        3.0
    }
}

/// Custom user closure loss function (`Fn(&Arena, NodeId) -> f64`).
pub struct CustomLoss<F: Fn(&Arena, NodeId) -> f64 + Send + Sync> {
    pub func: F,
    pub header_cost: f64,
}

impl<F: Fn(&Arena, NodeId) -> f64 + Send + Sync> MdlLoss for CustomLoss<F> {
    fn energy(&self, arena: &Arena, root: NodeId) -> f64 {
        (self.func)(arena, root)
    }
    fn dict_header_cost(&self) -> f64 {
        self.header_cost
    }
}

/// Automatic Two-Part Rissanen MDL Dictionary Discovery!
/// Greedily & iteratively identifies compound subexpressions `d_k` (including linear shifts
/// like `alpha - 1` and negated counterparts `-alpha + 1`!) that strictly reduce
/// `L_total(F, D) = L(D) + L(F | D)` when abbreviated to fresh symbols `z_k := d_k`.
pub fn auto_discover_dictionary(
    arena: &mut Arena,
    mut root: NodeId,
    loss: &dyn MdlLoss,
    var_prefix: &str,
    max_defs: usize,
) -> (NodeId, Vec<(SymId, NodeId)>, f64) {
    let mut dict: Vec<(SymId, NodeId)> = Vec::new();
    let mut current_total = loss.two_part_energy(arena, root, &dict);

    for step_idx in 0..max_defs {
        let (order, _) = arena.postorder_with_counts(root);
        let fresh_name = format!("{}{}", var_prefix, step_idx + 1);
        let fresh_sym_id = arena.intern_sym(&fresh_name);
        let fresh_node = arena.intern(Node::Sym(fresh_sym_id));
        let neg_fresh_node = arena.q_neg(fresh_node);

        // Precompute canonical polynomial signatures for `Add` nodes in `order`
        // so algebraically identical polynomials written in different factored forms
        // (e.g. `p1a*p1b - p1ab*(p1a + p1b)` vs `p1b*(p1a - p1ab) - p1a*p1ab`) unify under `a_k`!
        let mut poly_vars = PolyContextVars::new();
        let mut node_poly_sig: FxHashMap<NodeId, (MultiPoly, i8)> = FxHashMap::default();
        let mut poly_buckets: FxHashMap<MultiPoly, Vec<(NodeId, i8)>> = FxHashMap::default();
        for &nid in &order {
            if nid != root && matches!(arena.get(nid), Node::Add(_)) {
                if let Some((p_abs, sgn)) = canonical_poly_signature(arena, nid, &mut poly_vars) {
                    if !p_abs.is_constant() {
                        node_poly_sig.insert(nid, (p_abs.clone(), sgn));
                        poly_buckets.entry(p_abs).or_default().push((nid, sgn));
                    }
                }
            }
        }

        let mut best_cand: Option<(NodeId, NodeId, f64)> = None;

        for &cand in &order {
            if cand == root {
                continue;
            }
            // Only consider non-trivial compound sub-DAGs (sums, multi-factor products, radicals,
            // symbolic-exponent powers, compound-base powers — NOT bare `Sym^int` like `x^2`!)
            let is_nontrivial = match arena.get(cand) {
                Node::Rat(_) | Node::Sym(_) => false,
                Node::Add(xs) => xs.len() >= 2,
                Node::Mul(xs) => {
                    !(xs.len() == 2
                        && matches!(arena.get(xs[0]), Node::Rat(r) if r.is_neg_one())
                        && matches!(arena.get(xs[1]), Node::Sym(_)))
                }
                Node::Op { op: OpKind::Pow, args } => {
                    !(matches!(arena.get(args[0]), Node::Sym(_))
                        && matches!(arena.get(args[1]), Node::Rat(r) if r.is_integer()))
                }
                Node::Op { .. } => true,
            };
            if !is_nontrivial {
                continue;
            }

            // Canonicalize additive sign so `alpha - 1` is preferred over `-alpha + 1` as dictionary definition
            let mut flipped_cand = false;
            let canon_cand = if let Node::Add(terms) = arena.get(cand).clone() {
                let mut first_neg = false;
                for &t in terms.iter() {
                    if !matches!(arena.get(t), Node::Rat(_)) {
                        let (c, _) = arena.split_coeff(t);
                        first_neg = c.is_negative();
                        break;
                    }
                }
                if first_neg {
                    flipped_cand = true;
                    let neg = arena.neg(cand);
                    arena.quench(neg)
                } else {
                    cand
                }
            } else {
                cand
            };

            let mut subs = vec![(canon_cand, fresh_node)];
            if let Some((p_abs, orig_sgn)) = node_poly_sig.get(&cand) {
                let canon_sgn = if flipped_cand { -*orig_sgn } else { *orig_sgn };
                if let Some(bucket) = poly_buckets.get(p_abs) {
                    if bucket.len() > 1 {
                        // Reverse post-order so outer equivalent nodes replace before inner ones
                        for &(other_id, other_sgn) in bucket.iter().rev() {
                            if other_id != cand && other_id != canon_cand {
                                let rep = if other_sgn == canon_sgn {
                                    fresh_node
                                } else {
                                    neg_fresh_node
                                };
                                subs.push((other_id, rep));
                            }
                        }
                    }
                }
            }

            let new_root = arena.apply_subs_dict(root, &subs);
            if new_root == root {
                continue;
            }
            let mut trial_dict = dict.clone();
            trial_dict.push((fresh_sym_id, canon_cand));
            let trial_total = loss.two_part_energy(arena, new_root, &trial_dict);

            if trial_total + 1e-9 < current_total {
                if best_cand.map_or(true, |(_, _, best_e)| trial_total < best_e) {
                    best_cand = Some((canon_cand, new_root, trial_total));
                }
            }
        }

        if let Some((chosen_def, new_root, new_total)) = best_cand {
            dict.push((fresh_sym_id, chosen_def));
            root = new_root;
            current_total = new_total;
        } else {
            break;
        }
    }

    (root, dict, current_total)
}

fn int_digits(n: i64) -> usize {
    let mut x = n.unsigned_abs();
    let mut d = 1;
    while x >= 10 {
        x /= 10;
        d += 1;
    }
    d
}

fn rat_latex_cost(r: Rat) -> f64 {
    let sign = if r.num < 0 { 1.0 } else { 0.0 };
    if r.den == 1 {
        sign + (int_digits(r.num.abs()) as f64)
    } else {
        // `\frac{num}{den}` -> `#` + digits(num) + digits(den)
        sign + 1.0 + (int_digits(r.num.abs()) as f64) + (int_digits(r.den) as f64)
    }
}
