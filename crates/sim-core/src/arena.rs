//! Hash-consed Expression DAG Arena with exact rational arithmetic, canonical
//! Associative-Commutative normalization (`quench`), and LaTeX rendering.

use crate::rng::FxHashMap;
use std::fmt;

/// Compact 32-bit handle into the hash-consed Arena.
/// Structural equality of arbitrarily large formulas is `a == b` (1 CPU cycle).
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct NodeId(pub u32);

impl fmt::Debug for NodeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "#{}", self.0)
    }
}

/// Interned symbol identifier (variables, basis blades, proposition names, etc.).
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct SymId(pub u32);

/// Exact reduced rational number `num / den` with `den > 0` and `gcd(|num|, den) == 1`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Rat {
    pub num: i64,
    pub den: i64,
}

impl PartialOrd for Rat {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Rat {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        let lhs = (self.num as i128) * (other.den as i128);
        let rhs = (other.num as i128) * (self.den as i128);
        lhs.cmp(&rhs)
    }
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    if a == 0 { 1 } else { a }
}

impl Rat {
    pub const ZERO: Rat = Rat { num: 0, den: 1 };
    pub const ONE: Rat = Rat { num: 1, den: 1 };
    pub const NEG_ONE: Rat = Rat { num: -1, den: 1 };
    pub const HALF: Rat = Rat { num: 1, den: 2 };
    pub const NEG_HALF: Rat = Rat { num: -1, den: 2 };
    pub const TWO: Rat = Rat { num: 2, den: 1 };

    pub fn new(num: i64, den: i64) -> Option<Self> {
        if den == 0 {
            return None;
        }
        Self::from_i128(num as i128, den as i128)
    }

    pub fn int(n: i64) -> Self {
        Self { num: n, den: 1 }
    }

    pub fn from_i128(mut n: i128, mut d: i128) -> Option<Self> {
        if d == 0 {
            return None;
        }
        if n == 0 {
            return Some(Self::ZERO);
        }
        if d < 0 {
            n = -n;
            d = -d;
        }
        let g = gcd_u128(n.unsigned_abs(), d.unsigned_abs()) as i128;
        let rn = n / g;
        let rd = d / g;
        if rn < (i64::MIN as i128)
            || rn > (i64::MAX as i128)
            || rd > (i64::MAX as i128)
            || rd <= 0
        {
            None
        } else {
            Some(Self {
                num: rn as i64,
                den: rd as i64,
            })
        }
    }

    #[inline]
    pub fn is_zero(self) -> bool {
        self.num == 0
    }

    #[inline]
    pub fn is_one(self) -> bool {
        self.num == 1 && self.den == 1
    }

    #[inline]
    pub fn is_neg_one(self) -> bool {
        self.num == -1 && self.den == 1
    }

    #[inline]
    pub fn is_integer(self) -> bool {
        self.den == 1
    }

    #[inline]
    pub fn is_negative(self) -> bool {
        self.num < 0
    }

    pub fn checked_add(self, rhs: Self) -> Option<Self> {
        let n = (self.num as i128)
            .checked_mul(rhs.den as i128)?
            .checked_add((rhs.num as i128).checked_mul(self.den as i128)?)?;
        let d = (self.den as i128).checked_mul(rhs.den as i128)?;
        Self::from_i128(n, d)
    }

    pub fn checked_sub(self, rhs: Self) -> Option<Self> {
        let neg_rhs = Self::from_i128(-(rhs.num as i128), rhs.den as i128)?;
        self.checked_add(neg_rhs)
    }

    pub fn checked_mul(self, rhs: Self) -> Option<Self> {
        let n = (self.num as i128).checked_mul(rhs.num as i128)?;
        let d = (self.den as i128).checked_mul(rhs.den as i128)?;
        Self::from_i128(n, d)
    }

    pub fn checked_div(self, rhs: Self) -> Option<Self> {
        if rhs.num == 0 {
            return None;
        }
        let n = (self.num as i128).checked_mul(rhs.den as i128)?;
        let d = (self.den as i128).checked_mul(rhs.num as i128)?;
        Self::from_i128(n, d)
    }

    pub fn checked_neg(self) -> Option<Self> {
        Self::from_i128(-(self.num as i128), self.den as i128)
    }

    pub fn checked_pow_int(self, exp: i64) -> Option<Self> {
        if exp == 0 {
            return Some(Self::ONE);
        }
        if self.num == 0 {
            return if exp > 0 { Some(Self::ZERO) } else { None };
        }
        let abs_e = exp.unsigned_abs();
        if abs_e > 40 {
            return None;
        }
        let mut n: i128 = 1;
        let mut d: i128 = 1;
        let bn = self.num as i128;
        let bd = self.den as i128;
        for _ in 0..abs_e {
            n = n.checked_mul(bn)?;
            d = d.checked_mul(bd)?;
        }
        if exp > 0 {
            Self::from_i128(n, d)
        } else {
            Self::from_i128(d, n)
        }
    }

    /// Exact rational square root if both numerator and denominator are perfect squares.
    pub fn exact_sqrt(self) -> Option<Self> {
        if self.num < 0 {
            return None;
        }
        let sn = (self.num as f64).sqrt().round() as i64;
        let sd = (self.den as f64).sqrt().round() as i64;
        if sn.checked_mul(sn) == Some(self.num) && sd.checked_mul(sd) == Some(self.den) {
            Self::new(sn, sd)
        } else {
            None
        }
    }

    pub fn to_f64(self) -> f64 {
        (self.num as f64) / (self.den as f64)
    }
}

impl fmt::Display for Rat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

/// Extensible operator kinds for algebra, trigonometry, geometric algebra, ANT, and Lean.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum OpKind {
    Pow,
    Sin,
    Cos,
    Tan,
    Arcsin,
    Arccos,
    Arctan,
    Exp,
    Log,
    Conj,
    /// Non-commutative Clifford / Geometric Algebra product
    Gp,
    /// Exterior (wedge) product
    Wedge,
    /// Cyclotomic primitive root power `Cyclo(n, k)` = `\zeta_n^k`
    Cyclo,
    /// Domain-registered custom operator (ANT convolutions, Lean tactics/constructors, etc.)
    Custom(u16),
}

/// Canonical DAG node stored in the Arena.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Node {
    Rat(Rat),
    Sym(SymId),
    /// Canonical n-ary associative-commutative sum (`len >= 2`, sorted).
    Add(Box<[NodeId]>),
    /// Canonical n-ary associative-commutative product (`len >= 2`, sorted).
    Mul(Box<[NodeId]>),
    /// General operator application (`Pow(base, exp)`, `Sin(x)`, `Gp(a, b)`, `Custom`, etc.).
    Op {
        op: OpKind,
        args: Box<[NodeId]>,
    },
}

#[derive(Clone, Debug)]
pub struct CustomOpMeta {
    pub name: String,
    pub latex_name: String,
    pub cost: f64,
    pub commutative: bool,
}

/// Optional domain assumptions on symbols (e.g. `alpha > 2` in `Sim.pdf`, `C > tau > delta > 0` in `my2circs.ipynb`).
#[derive(Clone, Copy, PartialEq, Debug, Default)]
pub struct SymAssumptions {
    pub positive: bool,
    pub real: bool,
    pub integer: bool,
    pub nonzero: bool,
    /// Optional strict lower bound `sym > lower_bound` (enables proving `alpha - 2 > 0`, `C - tau > 0`, etc.!).
    pub lower_bound: Option<f64>,
    /// Optional strict upper bound `sym < upper_bound` (for interval positivity).
    pub upper_bound: Option<f64>,
}

/// High-speed hash-consed DAG Arena for mathematical expressions and proof terms.
#[derive(Clone)]
pub struct Arena {
    nodes: Vec<Node>,
    intern_map: FxHashMap<Node, NodeId>,
    sym_names: Vec<String>,
    sym_latex: Vec<String>,
    sym_map: FxHashMap<String, SymId>,
    sym_assumptions: Vec<SymAssumptions>,
    custom_ops: Vec<CustomOpMeta>,
    custom_op_map: FxHashMap<String, u16>,
    quench_cache: FxHashMap<NodeId, NodeId>,
    pub zero: NodeId,
    pub one: NodeId,
    pub neg_one: NodeId,
    pub two: NodeId,
    pub half: NodeId,
}

impl Default for Arena {
    fn default() -> Self {
        Self::new()
    }
}

impl Arena {
    pub fn new() -> Self {
        let mut a = Self {
            nodes: Vec::with_capacity(4096),
            intern_map: FxHashMap::default(),
            sym_names: Vec::new(),
            sym_latex: Vec::new(),
            sym_map: FxHashMap::default(),
            sym_assumptions: Vec::new(),
            custom_ops: Vec::new(),
            custom_op_map: FxHashMap::default(),
            quench_cache: FxHashMap::default(),
            zero: NodeId(0),
            one: NodeId(0),
            neg_one: NodeId(0),
            two: NodeId(0),
            half: NodeId(0),
        };
        a.zero = a.intern(Node::Rat(Rat::ZERO));
        a.one = a.intern(Node::Rat(Rat::ONE));
        a.neg_one = a.intern(Node::Rat(Rat::NEG_ONE));
        a.two = a.intern(Node::Rat(Rat::TWO));
        a.half = a.intern(Node::Rat(Rat::HALF));
        a
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    #[inline]
    pub fn get(&self, id: NodeId) -> &Node {
        &self.nodes[id.0 as usize]
    }

    #[inline]
    pub fn get_rat(&self, id: NodeId) -> Option<Rat> {
        if let Node::Rat(r) = self.nodes[id.0 as usize] {
            Some(r)
        } else {
            None
        }
    }

    #[inline]
    pub fn get_int(&self, id: NodeId) -> Option<i64> {
        if let Node::Rat(r) = self.nodes[id.0 as usize] {
            if r.is_integer() {
                return Some(r.num);
            }
        }
        None
    }

    pub fn intern(&mut self, node: Node) -> NodeId {
        if let Some(&id) = self.intern_map.get(&node) {
            return id;
        }
        let id = NodeId(self.nodes.len() as u32);
        self.nodes.push(node.clone());
        self.intern_map.insert(node, id);
        id
    }

    pub fn rat(&mut self, r: Rat) -> NodeId {
        self.intern(Node::Rat(r))
    }

    pub fn int(&mut self, n: i64) -> NodeId {
        self.rat(Rat::int(n))
    }

    pub fn frac(&mut self, num: i64, den: i64) -> NodeId {
        let r = Rat::new(num, den).expect("non-zero denominator");
        self.rat(r)
    }

    pub fn sym(&mut self, name: &str) -> NodeId {
        let sid = self.intern_sym(name);
        self.intern(Node::Sym(sid))
    }

    pub fn intern_sym(&mut self, name: &str) -> SymId {
        if let Some(&sid) = self.sym_map.get(name) {
            return sid;
        }
        let sid = SymId(self.sym_names.len() as u32);
        self.sym_names.push(name.to_string());
        self.sym_latex.push(default_sym_latex(name));
        self.sym_assumptions.push(SymAssumptions {
            real: true,
            ..Default::default()
        });
        self.sym_map.insert(name.to_string(), sid);
        sid
    }

    pub fn set_sym_latex(&mut self, name: &str, latex: &str) {
        let sid = self.intern_sym(name);
        self.sym_latex[sid.0 as usize] = latex.to_string();
    }

    pub fn set_sym_assumptions(&mut self, name: &str, assume: SymAssumptions) {
        let sid = self.intern_sym(name);
        self.sym_assumptions[sid.0 as usize] = assume;
    }

    pub fn sym_name(&self, sid: SymId) -> &str {
        &self.sym_names[sid.0 as usize]
    }

    pub fn sym_latex(&self, sid: SymId) -> &str {
        &self.sym_latex[sid.0 as usize]
    }

    pub fn sym_assumptions(&self, sid: SymId) -> SymAssumptions {
        self.sym_assumptions[sid.0 as usize]
    }

    pub fn sym_count(&self) -> usize {
        self.sym_names.len()
    }

    pub fn register_custom_op(
        &mut self,
        name: &str,
        latex_name: &str,
        cost: f64,
        commutative: bool,
    ) -> OpKind {
        if let Some(&idx) = self.custom_op_map.get(name) {
            return OpKind::Custom(idx);
        }
        let idx = self.custom_ops.len() as u16;
        self.custom_ops.push(CustomOpMeta {
            name: name.to_string(),
            latex_name: latex_name.to_string(),
            cost,
            commutative,
        });
        self.custom_op_map.insert(name.to_string(), idx);
        OpKind::Custom(idx)
    }

    pub fn custom_op_meta(&self, idx: u16) -> &CustomOpMeta {
        &self.custom_ops[idx as usize]
    }

    pub fn custom_op_by_name(&self, name: &str) -> Option<OpKind> {
        self.custom_op_map.get(name).copied().map(OpKind::Custom)
    }

    /// Raw constructors (without full recursive quench, useful when constructing rule patterns/outputs).
    pub fn raw_add(&mut self, mut terms: Vec<NodeId>) -> NodeId {
        if terms.is_empty() {
            return self.zero;
        }
        if terms.len() == 1 {
            return terms[0];
        }
        terms.sort_unstable();
        self.intern(Node::Add(terms.into_boxed_slice()))
    }

    pub fn raw_mul(&mut self, mut factors: Vec<NodeId>) -> NodeId {
        if factors.is_empty() {
            return self.one;
        }
        if factors.len() == 1 {
            return factors[0];
        }
        factors.sort_unstable();
        self.intern(Node::Mul(factors.into_boxed_slice()))
    }

    pub fn raw_op(&mut self, op: OpKind, mut args: Vec<NodeId>) -> NodeId {
        if let OpKind::Custom(idx) = op {
            if self.custom_ops[idx as usize].commutative {
                args.sort_unstable();
            }
        }
        self.intern(Node::Op {
            op,
            args: args.into_boxed_slice(),
        })
    }

    pub fn pow(&mut self, base: NodeId, exp: NodeId) -> NodeId {
        self.raw_op(OpKind::Pow, vec![base, exp])
    }

    pub fn sqrt(&mut self, x: NodeId) -> NodeId {
        let h = self.half;
        self.pow(x, h)
    }

    pub fn inv(&mut self, x: NodeId) -> NodeId {
        let m1 = self.neg_one;
        self.pow(x, m1)
    }

    pub fn neg(&mut self, x: NodeId) -> NodeId {
        let m1 = self.neg_one;
        self.raw_mul(vec![m1, x])
    }

    pub fn add2(&mut self, a: NodeId, b: NodeId) -> NodeId {
        self.raw_add(vec![a, b])
    }

    pub fn sub2(&mut self, a: NodeId, b: NodeId) -> NodeId {
        let nb = self.neg(b);
        self.raw_add(vec![a, nb])
    }

    pub fn mul2(&mut self, a: NodeId, b: NodeId) -> NodeId {
        self.raw_mul(vec![a, b])
    }

    pub fn div2(&mut self, a: NodeId, b: NodeId) -> NodeId {
        let ib = self.inv(b);
        self.raw_mul(vec![a, ib])
    }

    pub fn q_add(&mut self, terms: Vec<NodeId>) -> NodeId {
        let raw = self.raw_add(terms);
        self.quench(raw)
    }

    pub fn q_mul(&mut self, factors: Vec<NodeId>) -> NodeId {
        let raw = self.raw_mul(factors);
        self.quench(raw)
    }

    pub fn q_add2(&mut self, a: NodeId, b: NodeId) -> NodeId {
        let raw = self.add2(a, b);
        self.quench(raw)
    }

    pub fn q_sub2(&mut self, a: NodeId, b: NodeId) -> NodeId {
        let raw = self.sub2(a, b);
        self.quench(raw)
    }

    pub fn q_mul2(&mut self, a: NodeId, b: NodeId) -> NodeId {
        let raw = self.mul2(a, b);
        self.quench(raw)
    }

    pub fn q_div2(&mut self, a: NodeId, b: NodeId) -> NodeId {
        let raw = self.div2(a, b);
        self.quench(raw)
    }

    pub fn q_pow(&mut self, base: NodeId, exp: NodeId) -> NodeId {
        let raw = self.pow(base, exp);
        self.quench(raw)
    }

    pub fn q_neg(&mut self, x: NodeId) -> NodeId {
        let raw = self.neg(x);
        self.quench(raw)
    }

    pub fn q_inv(&mut self, x: NodeId) -> NodeId {
        let raw = self.inv(x);
        self.quench(raw)
    }

    pub fn q_sqrt(&mut self, x: NodeId) -> NodeId {
        let raw = self.sqrt(x);
        self.quench(raw)
    }

    /// Estimate a sound strict lower bound `> lb` for real expressions using interval arithmetic on symbol assumptions.
    pub fn strict_lower_bound(&self, id: NodeId) -> Option<f64> {
        let (lb, _ub) = self.interval_bounds(id)?;
        Some(lb)
    }

    pub fn interval_bounds(&self, id: NodeId) -> Option<(f64, f64)> {
        match self.get(id) {
            Node::Rat(r) => {
                let v = r.to_f64();
                Some((v, v))
            }
            Node::Sym(sid) => {
                let a = self.sym_assumptions[sid.0 as usize];
                let lb = a.lower_bound.unwrap_or(if a.positive { 1e-6 } else { f64::NEG_INFINITY });
                let ub = a.upper_bound.unwrap_or(f64::INFINITY);
                Some((lb, ub))
            }
            Node::Add(terms) => {
                let mut lb = 0.0;
                let mut ub = 0.0;
                for &t in terms.iter() {
                    let (tl, tu) = self.interval_bounds(t)?;
                    lb += tl;
                    ub += tu;
                }
                if lb.is_nan() || ub.is_nan() {
                    None
                } else {
                    Some((lb, ub))
                }
            }
            Node::Mul(factors) => {
                let mut lb = 1.0;
                let mut ub = 1.0;
                for &f in factors.iter() {
                    let (fl, fu) = self.interval_bounds(f)?;
                    let prods = [lb * fl, lb * fu, ub * fl, ub * fu];
                    if prods.iter().any(|x| x.is_nan()) {
                        return None;
                    }
                    lb = prods.iter().copied().fold(f64::INFINITY, f64::min);
                    ub = prods.iter().copied().fold(f64::NEG_INFINITY, f64::max);
                }
                Some((lb, ub))
            }
            Node::Op { op: OpKind::Pow, args } => {
                let (bl, bu) = self.interval_bounds(args[0])?;
                if let Node::Rat(re) = *self.get(args[1]) {
                    let e = re.to_f64();
                    if bl > 0.0 {
                        let p1 = bl.powf(e);
                        let p2 = bu.powf(e);
                        return Some((p1.min(p2), p1.max(p2)));
                    }
                    if re.is_integer() && re.num % 2 == 0 && re.num > 0 {
                        if bl > 0.0 || bu < 0.0 {
                            let p1 = bl.abs().powi(re.num as i32);
                            let p2 = bu.abs().powi(re.num as i32);
                            return Some((p1.min(p2), p1.max(p2)));
                        }
                        return Some((0.0, bl.abs().max(bu.abs()).powi(re.num as i32)));
                    }
                }
                None
            }
            _ => None,
        }
    }

    /// Check if an expression is provably positive under symbol assumptions & interval arithmetic.
    pub fn is_provably_positive(&self, id: NodeId) -> bool {
        if let Some((lb, _)) = self.interval_bounds(id) {
            if lb > 0.0 {
                return true;
            }
        }
        match self.get(id) {
            Node::Rat(r) => r.num > 0,
            Node::Sym(sid) => {
                let a = self.sym_assumptions[sid.0 as usize];
                a.positive || a.lower_bound.map_or(false, |l| l > 0.0)
            }
            Node::Add(terms) => terms.iter().all(|&t| self.is_provably_positive(t)),
            Node::Mul(factors) => factors.iter().all(|&f| self.is_provably_positive(f)),
            Node::Op { op: OpKind::Pow, args } => {
                if self.is_provably_positive(args[0]) {
                    return true;
                }
                if let Node::Rat(r) = self.get(args[1]) {
                    if r.is_integer() && r.num % 2 == 0 && self.is_provably_nonzero(args[0]) {
                        return true;
                    }
                }
                false
            }
            Node::Op { op: OpKind::Exp, .. } => true,
            _ => false,
        }
    }

    pub fn is_provably_nonzero(&self, id: NodeId) -> bool {
        if self.is_provably_positive(id) {
            return true;
        }
        match self.get(id) {
            Node::Rat(r) => !r.is_zero(),
            Node::Sym(sid) => {
                let a = self.sym_assumptions[sid.0 as usize];
                a.nonzero || a.positive
            }
            Node::Mul(factors) => factors.iter().all(|&f| self.is_provably_nonzero(f)),
            Node::Op { op: OpKind::Pow, args } => self.is_provably_nonzero(args[0]),
            _ => false,
        }
    }

    /// Fast 1-Step Tunneling Canonicalizer (`quench`):
    /// - Flattens nested `Add` and `Mul`
    /// - Evaluates exact rational arithmetic & powers (`0 + x -> x`, `1 * x -> x`, `(x^a)^b -> x^(a*b)` when valid)
    /// - Collects like terms in `Add` (`c1 * M + c2 * M -> (c1 + c2) * M`, canceling `X - X -> 0` immediately!)
    /// - Collects identical bases in `Mul` (`B^e1 * B^e2 -> B^(e1 + e2)`, canceling `B * B^(-1) -> 1` immediately!)
    pub fn quench(&mut self, root: NodeId) -> NodeId {
        if let Some(&cached) = self.quench_cache.get(&root) {
            return cached;
        }
        let res = match self.get(root).clone() {
            Node::Rat(_) | Node::Sym(_) => root,
            Node::Op { op, args } => {
                let qargs: Vec<NodeId> = args.iter().map(|&c| self.quench(c)).collect();
                self.quench_op(op, qargs)
            }
            Node::Add(terms) => {
                let qterms: Vec<NodeId> = terms.iter().map(|&c| self.quench(c)).collect();
                self.quench_add(qterms)
            }
            Node::Mul(factors) => {
                let qfactors: Vec<NodeId> = factors.iter().map(|&c| self.quench(c)).collect();
                self.quench_mul(qfactors)
            }
        };
        if self.quench_cache.len() > 250_000 {
            self.quench_cache.clear();
        }
        self.quench_cache.insert(root, res);
        res
    }

    fn quench_op(&mut self, op: OpKind, args: Vec<NodeId>) -> NodeId {
        match op {
            OpKind::Pow => {
                let base = args[0];
                let exp = args[1];
                if let Node::Rat(re) = *self.get(exp) {
                    if re.is_zero() {
                        return self.one;
                    }
                    if re.is_one() {
                        return base;
                    }
                    if let Node::Rat(rb) = *self.get(base) {
                        if re.is_integer() {
                            if let Some(val) = rb.checked_pow_int(re.num) {
                                return self.rat(val);
                            }
                        } else if re.den == 2 {
                            if let Some(sq) = rb.exact_sqrt() {
                                if let Some(val) = sq.checked_pow_int(re.num) {
                                    return self.rat(val);
                                }
                            }
                        }
                    }
                }
                if base == self.one {
                    return self.one;
                }
                // Collapse nested powers `(x^a)^b -> x^(a*b)` when `b` is an integer, OR `x > 0`.
                if let Node::Op {
                    op: OpKind::Pow,
                    args: inner,
                } = self.get(base).clone()
                {
                    let inner_base = inner[0];
                    let inner_exp = inner[1];
                    let exp_is_int = matches!(self.get(exp), Node::Rat(r) if r.is_integer());
                    if exp_is_int || self.is_provably_positive(inner_base) {
                        let prod_exp = self.quench_mul(vec![inner_exp, exp]);
                        return self.quench_op(OpKind::Pow, vec![inner_base, prod_exp]);
                    }
                }
                // Distribute small integer powers over products `(-delta / C)^2 -> delta^2 / C^2`
                // and pull positive square factors out of `sqrt(...)` (`sqrt((C^2 - tau^2) / (4 * C^2)) -> sqrt(C^2 - tau^2) / (2 * C)`)!
                if !self.has_wildcard(base) && !self.has_wildcard(exp) {
                    if let Node::Rat(re) = *self.get(exp) {
                        if re.is_integer() && re.num.abs() <= 6 {
                            if let Node::Mul(mfactors) = self.get(base).clone() {
                                let mut pfactors = Vec::with_capacity(mfactors.len());
                                for &mf in mfactors.iter() {
                                    let pf = self.quench_op(OpKind::Pow, vec![mf, exp]);
                                    pfactors.push(pf);
                                }
                                return self.quench_mul(pfactors);
                            }
                        } else if re == Rat::HALF {
                            if let Node::Mul(mfactors) = self.get(base).clone() {
                                let mut outside = Vec::new();
                                let mut inside = Vec::new();
                                for &mf in mfactors.iter() {
                                    match self.get(mf).clone() {
                                        Node::Rat(r) if r.num > 0 => {
                                            if let Some(sq) = r.exact_sqrt() {
                                                outside.push(self.rat(sq));
                                            } else {
                                                inside.push(mf);
                                            }
                                        }
                                        Node::Op { op: OpKind::Pow, args: pargs } => {
                                            if let Some(pe) = self.get_int(pargs[1]) {
                                                if pe % 2 == 0 && self.is_provably_positive(pargs[0]) {
                                                    let half_e = self.int(pe / 2);
                                                    let out_p = self.quench_op(OpKind::Pow, vec![pargs[0], half_e]);
                                                    outside.push(out_p);
                                                    continue;
                                                }
                                            }
                                            inside.push(mf);
                                        }
                                        _ => inside.push(mf),
                                    }
                                }
                                if !outside.is_empty() {
                                    if !inside.is_empty() {
                                        let in_mul = self.quench_mul(inside);
                                        let h = self.half;
                                        let sq_rem = self.raw_op(OpKind::Pow, vec![in_mul, h]);
                                        outside.push(sq_rem);
                                    }
                                    return self.quench_mul(outside);
                                }
                            }
                        }
                    }
                }
                self.raw_op(OpKind::Pow, vec![base, exp])
            }
            OpKind::Log => {
                let x = args[0];
                if x == self.one {
                    return self.zero;
                }
                if let Node::Op {
                    op: OpKind::Exp,
                    args: inner,
                } = self.get(x).clone()
                {
                    return inner[0];
                }
                self.raw_op(OpKind::Log, args)
            }
            OpKind::Exp => {
                let x = args[0];
                if x == self.zero {
                    return self.one;
                }
                if let Node::Op {
                    op: OpKind::Log,
                    args: inner,
                } = self.get(x).clone()
                {
                    return inner[0];
                }
                self.raw_op(OpKind::Exp, args)
            }
            OpKind::Sin => {
                let x = args[0];
                if x == self.zero {
                    return self.zero;
                }
                if !self.has_wildcard(x) {
                    if let Some((sign_hp, rem)) = self.extract_half_pi_shift(x) {
                        // sin(rem + pi/2) = cos(rem); sin(rem - pi/2) = -cos(rem)
                        let c = self.quench_op(OpKind::Cos, vec![rem]);
                        return if sign_hp > 0 {
                            c
                        } else {
                            self.quench_mul(vec![self.neg_one, c])
                        };
                    }
                    if let Node::Op { op: OpKind::Arcsin, args: inner } = self.get(x).clone() {
                        return inner[0];
                    }
                    if let Node::Op { op: OpKind::Arccos, args: inner } = self.get(x).clone() {
                        let u = inner[0];
                        let two = self.two;
                        let u2 = self.quench_op(OpKind::Pow, vec![u, two]);
                        let neg_u2 = self.quench_mul(vec![self.neg_one, u2]);
                        let one_minus_u2 = self.quench_add(vec![self.one, neg_u2]);
                        let h = self.half;
                        return self.quench_op(OpKind::Pow, vec![one_minus_u2, h]);
                    }
                }
                // Parity: sin(-u) -> -sin(u)
                if let Some(pos_u) = self.strip_leading_minus(x) {
                    let s = self.quench_op(OpKind::Sin, vec![pos_u]);
                    return self.quench_mul(vec![self.neg_one, s]);
                }
                self.raw_op(OpKind::Sin, args)
            }
            OpKind::Cos => {
                let x = args[0];
                if x == self.zero {
                    return self.one;
                }
                if !self.has_wildcard(x) {
                    if let Some((sign_hp, rem)) = self.extract_half_pi_shift(x) {
                        // cos(rem + pi/2) = -sin(rem); cos(rem - pi/2) = sin(rem)
                        let s = self.quench_op(OpKind::Sin, vec![rem]);
                        return if sign_hp > 0 {
                            self.quench_mul(vec![self.neg_one, s])
                        } else {
                            s
                        };
                    }
                    if let Node::Op { op: OpKind::Arccos, args: inner } = self.get(x).clone() {
                        return inner[0];
                    }
                    if let Node::Op { op: OpKind::Arcsin, args: inner } = self.get(x).clone() {
                        let u = inner[0];
                        let two = self.two;
                        let u2 = self.quench_op(OpKind::Pow, vec![u, two]);
                        let neg_u2 = self.quench_mul(vec![self.neg_one, u2]);
                        let one_minus_u2 = self.quench_add(vec![self.one, neg_u2]);
                        let h = self.half;
                        return self.quench_op(OpKind::Pow, vec![one_minus_u2, h]);
                    }
                }
                // Parity: cos(-u) -> cos(u)
                if let Some(pos_u) = self.strip_leading_minus(x) {
                    return self.quench_op(OpKind::Cos, vec![pos_u]);
                }
                self.raw_op(OpKind::Cos, args)
            }
            _ => self.raw_op(op, args),
        }
    }

    pub fn has_wildcard(&self, id: NodeId) -> bool {
        match self.get(id) {
            Node::Rat(_) => false,
            Node::Sym(sid) => self.sym_name(*sid).starts_with('?'),
            Node::Add(xs) | Node::Mul(xs) | Node::Op { args: xs, .. } => {
                xs.iter().any(|&c| self.has_wildcard(c))
            }
        }
    }

    /// Detect `rem + (+1/2 or -1/2) * pi` inside `x` regardless of factor `NodeId` order!
    fn extract_half_pi_shift(&mut self, x: NodeId) -> Option<(i64, NodeId)> {
        let Node::Add(terms) = self.get(x).clone() else {
            return None;
        };
        let pi_sid = *self.sym_map.get("pi")?;
        let mut shift_sign: Option<i64> = None;
        let mut rem = Vec::with_capacity(terms.len() - 1);
        for &t in terms.iter() {
            if shift_sign.is_none() {
                let (c, body) = self.split_coeff(t);
                if c.den == 2 && c.num.abs() == 1 {
                    if let Node::Sym(s) = self.get(body) {
                        if *s == pi_sid {
                            shift_sign = Some(c.num);
                            continue;
                        }
                    }
                }
            }
            rem.push(t);
        }
        let sgn = shift_sign?;
        let rem_node = self.quench_add(rem);
        Some((sgn, rem_node))
    }

    /// If `id` has a negative rational coefficient (or leading `-` in an `Add`), return `-id` when simpler.
    fn strip_leading_minus(&mut self, id: NodeId) -> Option<NodeId> {
        match self.get(id).clone() {
            Node::Rat(r) if r.num < 0 => r.checked_neg().map(|nr| self.rat(nr)),
            Node::Mul(factors) => {
                if let Node::Rat(r) = *self.get(factors[0]) {
                    if r.num < 0 {
                        let nr = r.checked_neg()?;
                        let mut nf = Vec::with_capacity(factors.len());
                        if !nr.is_one() {
                            nf.push(self.rat(nr));
                        }
                        nf.extend_from_slice(&factors[1..]);
                        return Some(self.raw_mul(nf));
                    }
                }
                None
            }
            _ => None,
        }
    }

    /// Split a term `t` into `(rational_coeff, monomial_body)` for like-term collection in `Add`.
    pub fn split_coeff(&mut self, id: NodeId) -> (Rat, NodeId) {
        match self.get(id).clone() {
            Node::Rat(r) => (r, self.one),
            Node::Mul(factors) => {
                let mut coeff = Rat::ONE;
                let mut rest = Vec::with_capacity(factors.len());
                for &f in factors.iter() {
                    if let Node::Rat(r) = *self.get(f) {
                        if let Some( prod ) = coeff.checked_mul(r) {
                            coeff = prod;
                            continue;
                        }
                    }
                    rest.push(f);
                }
                let body = self.raw_mul(rest);
                (coeff, body)
            }
            _ => (Rat::ONE, id),
        }
    }

    fn quench_add(&mut self, terms: Vec<NodeId>) -> NodeId {
        let mut flat = Vec::with_capacity(terms.len() + 4);
        for t in terms {
            if let Node::Add(sub) = self.get(t).clone() {
                flat.extend_from_slice(&sub);
            } else {
                flat.push(t);
            }
        }

        let mut const_sum = Rat::ZERO;
        let mut coeff_map: FxHashMap<NodeId, Rat> = FxHashMap::default();
        let mut overflow_terms: Vec<NodeId> = Vec::new();

        for t in flat {
            if let Node::Rat(r) = *self.get(t) {
                if let Some(s) = const_sum.checked_add(r) {
                    const_sum = s;
                } else {
                    overflow_terms.push(t);
                }
                continue;
            }
            let (c, body) = self.split_coeff(t);
            if body == self.one {
                if let Some(s) = const_sum.checked_add(c) {
                    const_sum = s;
                } else {
                    overflow_terms.push(t);
                }
            } else if let Some(existing) = coeff_map.get_mut(&body) {
                if let Some(nc) = existing.checked_add(c) {
                    *existing = nc;
                } else {
                    overflow_terms.push(t);
                }
            } else {
                coeff_map.insert(body, c);
            }
        }

        let mut out = overflow_terms;
        if !const_sum.is_zero() {
            out.push(self.rat(const_sum));
        }
        let mut pairs: Vec<(NodeId, Rat)> = coeff_map.into_iter().collect();
        pairs.sort_unstable_by_key(|(b, _)| *b);

        for (body, c) in pairs {
            if c.is_zero() {
                continue;
            } else if c.is_one() {
                out.push(body);
            } else {
                let cr = self.rat(c);
                let term = if let Node::Mul(bf) = self.get(body).clone() {
                    let mut v = Vec::with_capacity(bf.len() + 1);
                    v.push(cr);
                    v.extend_from_slice(&bf);
                    self.raw_mul(v)
                } else {
                    self.raw_mul(vec![cr, body])
                };
                out.push(term);
            }
        }

        self.raw_add(out)
    }

    /// Split a factor `f` into `(base, exponent)` for identical-base exponent merging in `Mul`.
    pub fn split_base_exp(&self, id: NodeId) -> (NodeId, NodeId) {
        if let Node::Op { op: OpKind::Pow, args } = self.get(id) {
            (args[0], args[1])
        } else {
            (id, self.one)
        }
    }

    fn quench_mul(&mut self, factors: Vec<NodeId>) -> NodeId {
        let mut flat = Vec::with_capacity(factors.len() + 4);
        for f in factors {
            if let Node::Mul(sub) = self.get(f).clone() {
                flat.extend_from_slice(&sub);
            } else {
                flat.push(f);
            }
        }

        let mut const_prod = Rat::ONE;
        let mut base_exps: Vec<(NodeId, Vec<NodeId>)> = Vec::new();
        let mut base_idx: FxHashMap<NodeId, usize> = FxHashMap::default();
        let mut overflow_factors: Vec<NodeId> = Vec::new();

        for f in flat {
            if let Node::Rat(r) = *self.get(f) {
                if r.is_zero() {
                    return self.zero;
                }
                if let Some(p) = const_prod.checked_mul(r) {
                    const_prod = p;
                } else {
                    overflow_factors.push(f);
                }
                continue;
            }
            let (mut base, exp) = self.split_base_exp(f);
            // Canonicalize negative sum bases under integer powers: `(-A + B)^n` vs `(A - B)^n`!
            if let Node::Rat(re) = *self.get(exp) {
                if re.is_integer() {
                    if let Some(flipped_base) = self.canonical_sign_sum(base) {
                        base = flipped_base;
                        if re.num.rem_euclid(2) == 1 {
                            const_prod = const_prod.checked_neg().unwrap_or(const_prod);
                        }
                    }
                }
            }
            if let Some(&idx) = base_idx.get(&base) {
                base_exps[idx].1.push(exp);
            } else {
                let idx = base_exps.len();
                base_idx.insert(base, idx);
                base_exps.push((base, vec![exp]));
            }
        }

        let mut out = overflow_factors;
        for (base, exps) in base_exps {
            let sum_exp = if exps.len() == 1 {
                exps[0]
            } else {
                self.quench_add(exps)
            };
            if sum_exp == self.zero {
                continue;
            }
            let pow_node = self.quench_op(OpKind::Pow, vec![base, sum_exp]);
            if let Node::Rat(r) = *self.get(pow_node) {
                if r.is_zero() {
                    return self.zero;
                }
                if let Some(p) = const_prod.checked_mul(r) {
                    const_prod = p;
                    continue;
                }
            }
            if let Node::Mul(sub) = self.get(pow_node).clone() {
                for &sf in sub.iter() {
                    if let Node::Rat(r) = *self.get(sf) {
                        if let Some(p) = const_prod.checked_mul(r) {
                            const_prod = p;
                            continue;
                        }
                    }
                    out.push(sf);
                }
            } else {
                out.push(pow_node);
            }
        }

        if const_prod.is_zero() {
            return self.zero;
        }
        if out.is_empty() {
            return self.rat(const_prod);
        }
        // Pynac/GiNaC canonical rule: distribute pure rational scalar `c * (t_1 + ... + t_k)`
        // when there are no other symbolic factors (`out.len() == 1`), enabling immediate linear
        // cancellation in exponents (`-(alpha-1) + (alpha-1) -> 0`) and negated dict matching (`1 - alpha -> -a1`)!
        if !const_prod.is_one() {
            if out.len() == 1 && !self.has_wildcard(out[0]) {
                if let Node::Add(sum_terms) = self.get(out[0]).clone() {
                    let cr = self.rat(const_prod);
                    let scaled: Vec<NodeId> = sum_terms
                        .iter()
                        .map(|&st| self.quench_mul(vec![cr, st]))
                        .collect();
                    return self.quench_add(scaled);
                }
            }
            out.push(self.rat(const_prod));
        }
        self.raw_mul(out)
    }

    /// Canonicalize sign of an `Add` so `(-alpha + 1)` and `(alpha - 1)` recognize their shared base!
    fn canonical_sign_sum(&mut self, id: NodeId) -> Option<NodeId> {
        if let Node::Add(terms) = self.get(id).clone() {
            // Find the first non-constant term in symbol order; if its coefficient is negative, flip sign!
            for &t in terms.iter() {
                if matches!(self.get(t), Node::Rat(_)) {
                    continue;
                }
                let (c, _) = self.split_coeff(t);
                if c.is_negative() {
                    let mut flipped = Vec::with_capacity(terms.len());
                    for &term in terms.iter() {
                        let neg_t = self.quench_mul(vec![self.neg_one, term]);
                        flipped.push(neg_t);
                    }
                    return Some(self.quench_add(flipped));
                } else {
                    return None;
                }
            }
        }
        None
    }

    /// Replace `target` sub-DAG with `replacement` throughout `root` (and quench).
    pub fn replace_subexpr(&mut self, root: NodeId, target: NodeId, replacement: NodeId) -> NodeId {
        let mut memo = FxHashMap::default();
        let raw = self.replace_rec(root, target, replacement, &mut memo);
        self.quench(raw)
    }

    fn replace_rec(
        &mut self,
        cur: NodeId,
        target: NodeId,
        replacement: NodeId,
        memo: &mut FxHashMap<NodeId, NodeId>,
    ) -> NodeId {
        if cur == target {
            return replacement;
        }
        if let Some(&res) = memo.get(&cur) {
            return res;
        }
        let res = match self.get(cur).clone() {
            Node::Rat(_) | Node::Sym(_) => cur,
            Node::Add(terms) => {
                let mut changed = false;
                let mut nt = Vec::with_capacity(terms.len());
                for &t in terms.iter() {
                    let rt = self.replace_rec(t, target, replacement, memo);
                    changed |= rt != t;
                    nt.push(rt);
                }
                if changed { self.raw_add(nt) } else { cur }
            }
            Node::Mul(factors) => {
                let mut changed = false;
                let mut nf = Vec::with_capacity(factors.len());
                for &f in factors.iter() {
                    let rf = self.replace_rec(f, target, replacement, memo);
                    changed |= rf != f;
                    nf.push(rf);
                }
                if changed { self.raw_mul(nf) } else { cur }
            }
            Node::Op { op, args } => {
                let mut changed = false;
                let mut na = Vec::with_capacity(args.len());
                for &a in args.iter() {
                    let ra = self.replace_rec(a, target, replacement, memo);
                    changed |= ra != a;
                    na.push(ra);
                }
                if changed { self.raw_op(op, na) } else { cur }
            }
        };
        memo.insert(cur, res);
        res
    }

    /// Apply a simultaneous substitution dictionary `subs: [(pattern_node, replacement_node)]`
    /// including negated additive patterns (just like `dic1` in `Sim.pdf`!).
    pub fn apply_subs_dict(&mut self, mut root: NodeId, subs: &[(NodeId, NodeId)]) -> NodeId {
        for &(pat, rep) in subs {
            root = self.replace_subexpr(root, pat, rep);
            // Also check negated additive pattern: if `alpha - 1 -> a1`, then `-alpha + 1 -> -a1`!
            if matches!(self.get(pat), Node::Add(_)) {
                let neg_pat = self.quench_mul(vec![self.neg_one, pat]);
                let neg_rep = self.quench_mul(vec![self.neg_one, rep]);
                root = self.replace_subexpr(root, neg_pat, neg_rep);
            }
        }
        root
    }

    /// Collect all distinct reachable `NodeId`s in post-order (children before parents),
    /// along with occurrence counts in the tree/DAG.
    pub fn postorder_with_counts(&self, root: NodeId) -> (Vec<NodeId>, FxHashMap<NodeId, usize>) {
        let mut order = Vec::new();
        let mut visited = FxHashMap::default();
        let mut counts = FxHashMap::default();
        self.traverse_counts(root, &mut visited, &mut counts, &mut order);
        (order, counts)
    }

    fn traverse_counts(
        &self,
        id: NodeId,
        visited: &mut FxHashMap<NodeId, bool>,
        counts: &mut FxHashMap<NodeId, usize>,
        order: &mut Vec<NodeId>,
    ) {
        *counts.entry(id).or_insert(0) += 1;
        if visited.contains_key(&id) {
            return;
        }
        visited.insert(id, true);
        match self.get(id) {
            Node::Rat(_) | Node::Sym(_) => {}
            Node::Add(xs) | Node::Mul(xs) | Node::Op { args: xs, .. } => {
                for &c in xs.iter() {
                    self.traverse_counts(c, visited, counts, order);
                }
            }
        }
        order.push(id);
    }

    /// Render a SageMath-style LaTeX representation of `id`.
    /// Negative rational powers become `\frac{num}{den}`, while symbolic negative powers stay inline `a_{1}^{-a_{1}}`!
    pub fn to_latex(&self, id: NodeId) -> String {
        self.fmt_latex(id, 0)
    }

    fn fmt_latex(&self, id: NodeId, parent_prec: u8) -> String {
        match self.get(id) {
            Node::Rat(r) => {
                if r.den == 1 {
                    let s = r.num.to_string();
                    if r.num < 0 && parent_prec >= 3 {
                        format!("\\left({}\\right)", s)
                    } else {
                        s
                    }
                } else if r.num < 0 {
                    let frac = format!("\\frac{{{}}}{{{}}}", -r.num, r.den);
                    if parent_prec >= 3 {
                        format!("\\left(-{}\\right)", frac)
                    } else {
                        format!("-{}", frac)
                    }
                } else {
                    format!("\\frac{{{}}}{{{}}}", r.num, r.den)
                }
            }
            Node::Sym(sid) => self.sym_latex(*sid).to_string(),
            Node::Add(terms) => {
                // Sort for human-clean display (symbols before constants, positive first if possible)
                let mut parts: Vec<(bool, String)> = Vec::with_capacity(terms.len());
                for &t in terms.iter() {
                    let s = self.fmt_latex(t, 1);
                    if let Some(rest) = s.strip_prefix('-') {
                        parts.push((true, rest.trim_start().to_string()));
                    } else {
                        parts.push((false, s));
                    }
                }
                // Try putting a positive term first if available
                if let Some(pos_idx) = parts.iter().position(|(neg, _)| !*neg) {
                    if pos_idx > 0 {
                        let p = parts.remove(pos_idx);
                        parts.insert(0, p);
                    }
                }
                let mut out = String::new();
                for (i, (neg, s)) in parts.into_iter().enumerate() {
                    if i == 0 {
                        if neg {
                            out.push('-');
                        }
                        out.push_str(&s);
                    } else if neg {
                        out.push_str(" - ");
                        out.push_str(&s);
                    } else {
                        out.push_str(" + ");
                        out.push_str(&s);
                    }
                }
                if parent_prec >= 2 {
                    format!("\\left({}\\right)", out)
                } else {
                    out
                }
            }
            Node::Mul(factors) => {
                // Partition into overall sign, rational coeff, numerator factors, denominator factors
                let mut sign_neg = false;
                let mut num_int: i64 = 1;
                let mut den_int: i64 = 1;
                let mut num_parts: Vec<String> = Vec::new();
                let mut den_parts: Vec<String> = Vec::new();

                for &f in factors.iter() {
                    match self.get(f) {
                        Node::Rat(r) => {
                            if r.num < 0 {
                                sign_neg = !sign_neg;
                            }
                            num_int = num_int.saturating_mul(r.num.abs());
                            den_int = den_int.saturating_mul(r.den);
                        }
                        Node::Op { op: OpKind::Pow, args } => {
                            if let Node::Rat(re) = *self.get(args[1]) {
                                if re.num < 0 {
                                    let pos_re = re.checked_neg().unwrap_or(Rat::ONE);
                                    den_parts.push(self.fmt_pow_rat(args[0], pos_re, 2));
                                    continue;
                                }
                            }
                            num_parts.push(self.fmt_latex(f, 2));
                        }
                        _ => {
                            num_parts.push(self.fmt_latex(f, 2));
                        }
                    }
                }

                let num_str = if num_parts.is_empty() {
                    num_int.to_string()
                } else if num_int == 1 {
                    num_parts.join(" ")
                } else {
                    format!("{} {}", num_int, num_parts.join(" "))
                };

                let core = if den_parts.is_empty() && den_int == 1 {
                    num_str
                } else {
                    let den_str = if den_parts.is_empty() {
                        den_int.to_string()
                    } else if den_int == 1 {
                        if den_parts.len() == 1 {
                            // Strip outer \left( \right) if whole denominator is a single parenthesized sum
                            strip_outer_latex_parens(&den_parts[0]).to_string()
                        } else {
                            den_parts.join(" ")
                        }
                    } else {
                        format!("{} {}", den_int, den_parts.join(" "))
                    };
                    let clean_num = if num_parts.len() == 1 && num_int == 1 {
                        strip_outer_latex_parens(&num_str).to_string()
                    } else {
                        num_str
                    };
                    format!("\\frac{{{}}}{{{}}}", clean_num, den_str)
                };

                if sign_neg {
                    if parent_prec >= 2 {
                        format!("\\left(-{}\\right)", core)
                    } else {
                        format!("-{}", core)
                    }
                } else {
                    core
                }
            }
            Node::Op { op: OpKind::Pow, args } => {
                if let Node::Rat(re) = *self.get(args[1]) {
                    if re.num < 0 {
                        let pos_re = re.checked_neg().unwrap_or(Rat::ONE);
                        let den = self.fmt_pow_rat(args[0], pos_re, 0);
                        return format!("\\frac{{1}}{{{}}}", strip_outer_latex_parens(&den));
                    }
                    return self.fmt_pow_rat(args[0], re, parent_prec);
                }
                let b = self.fmt_latex(args[0], 3);
                let e = self.fmt_latex(args[1], 0);
                format!("{}^{{{}}}", b, e)
            }
            Node::Op { op, args } => {
                let fn_tex = match op {
                    OpKind::Sin => "\\sin",
                    OpKind::Cos => "\\cos",
                    OpKind::Tan => "\\tan",
                    OpKind::Arcsin => "\\arcsin",
                    OpKind::Arccos => "\\arccos",
                    OpKind::Arctan => "\\arctan",
                    OpKind::Exp => "\\exp",
                    OpKind::Log => "\\log",
                    OpKind::Conj => "\\overline",
                    OpKind::Gp => {
                        let a = self.fmt_latex(args[0], 2);
                        let b = self.fmt_latex(args[1], 2);
                        return format!("{} {}", a, b);
                    }
                    OpKind::Wedge => {
                        let a = self.fmt_latex(args[0], 2);
                        let b = self.fmt_latex(args[1], 2);
                        return format!("{} \\wedge {}", a, b);
                    }
                    OpKind::Cyclo => {
                        let n = self.fmt_latex(args[0], 0);
                        let k = self.fmt_latex(args[1], 0);
                        return format!("\\zeta_{{{}}}^{{{}}}", n, k);
                    }
                    OpKind::Custom(idx) => &self.custom_ops[*idx as usize].latex_name,
                    OpKind::Pow => unreachable!(),
                };
                if *op == OpKind::Conj {
                    format!("\\overline{{{}}}", self.fmt_latex(args[0], 0))
                } else {
                    let inner: Vec<String> = args.iter().map(|&a| self.fmt_latex(a, 0)).collect();
                    format!("{}\\left({}\\right)", fn_tex, inner.join(", "))
                }
            }
        }
    }

    fn fmt_pow_rat(&self, base: NodeId, pos_exp: Rat, _prec: u8) -> String {
        if pos_exp.is_one() {
            return self.fmt_latex(base, 2);
        }
        if pos_exp.den == 2 {
            let inner = if pos_exp.num == 1 {
                self.fmt_latex(base, 0)
            } else {
                format!("{}^{{{}}}", self.fmt_latex(base, 3), pos_exp.num)
            };
            return format!("\\sqrt{{{}}}", inner);
        }
        let b = self.fmt_latex(base, 3);
        if pos_exp.den == 1 {
            format!("{}^{{{}}}", b, pos_exp.num)
        } else {
            format!("{}^{{\\frac{{{}}}{{{}}}}}", b, pos_exp.num, pos_exp.den)
        }
    }
}

fn strip_outer_latex_parens(s: &str) -> &str {
    if let Some(inner) = s.strip_prefix("\\left(").and_then(|x| x.strip_suffix("\\right)")) {
        // Verify balanced `\left(` and `\right)` inside `inner`
        let mut depth: i32 = 0;
        let bytes = inner.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            if inner[i..].starts_with("\\left(") {
                depth += 1;
                i += 6;
            } else if inner[i..].starts_with("\\right)") {
                depth -= 1;
                if depth < 0 {
                    return s;
                }
                i += 7;
            } else {
                i += 1;
            }
        }
        if depth == 0 {
            return inner;
        }
    }
    s
}

fn default_sym_latex(name: &str) -> String {
    const GREEK: &[&str] = &[
        "alpha", "beta", "gamma", "delta", "epsilon", "zeta", "eta", "theta", "iota", "kappa",
        "lambda", "mu", "nu", "xi", "pi", "rho", "sigma", "tau", "upsilon", "phi", "chi", "psi",
        "omega",
    ];
    if GREEK.contains(&name) {
        return format!("\\{}", name);
    }
    // Split trailing digits: e.g. `rho0` -> `\rho_{0}`, `a1` -> `a_{1}`, `e1` -> `e_{1}`
    let idx = name
        .find(|c: char| c.is_ascii_digit())
        .unwrap_or(name.len());
    if idx > 0 && idx < name.len() && name[idx..].chars().all(|c| c.is_ascii_digit()) {
        let stem = &name[..idx];
        let digits = &name[idx..];
        if GREEK.contains(&stem) {
            return format!("\\{}_{{{}}}", stem, digits);
        } else {
            return format!("{}_{{{}}}", stem, digits);
        }
    }
    name.to_string()
}
