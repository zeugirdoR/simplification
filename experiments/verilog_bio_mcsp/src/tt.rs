//! Instantaneous 64-bit / 256-bit / 1024-bit Truth-Table Logical Equivalence Checking (`LEC`),
//! support analysis, Khrapchenko complexity measure, and GF(2) linear-span solver.

/// Supports up to `MAX_VARS = 10` primary inputs (`2^10 = 1024` truth-table bits = `16` `u64` words).
/// For `n <= 6` inputs, only `words[0]` is active (1 CPU instruction per gate evaluation!).
/// For `n <= 8` inputs (256-bit truth table), `words[0..4]` are active.
/// For `n = 10` inputs (BitNet MAC slice), `words[0..16]` are active.
pub const MAX_WORDS: usize = 16;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct TruthTable {
    pub num_vars: u8,
    pub words: [u64; MAX_WORDS],
}

impl std::fmt::Debug for TruthTable {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "TT(n={}, 0x{:x})", self.num_vars, self.words[0])
    }
}

impl TruthTable {
    #[inline]
    pub fn active_words(num_vars: u8) -> usize {
        let bits = 1usize << (num_vars as usize);
        bits.div_ceil(64)
    }

    #[inline]
    pub fn word0_mask(num_vars: u8) -> u64 {
        if num_vars >= 6 {
            u64::MAX
        } else {
            (1u64 << (1usize << (num_vars as usize))) - 1
        }
    }

    #[inline]
    pub fn zero(num_vars: u8) -> Self {
        Self {
            num_vars,
            words: [0u64; MAX_WORDS],
        }
    }

    #[inline]
    pub fn one(num_vars: u8) -> Self {
        let mut tt = Self::zero(num_vars);
        let nw = Self::active_words(num_vars);
        let m0 = Self::word0_mask(num_vars);
        tt.words[0] = m0;
        for w in 1..nw {
            tt.words[w] = u64::MAX;
        }
        tt
    }

    /// Primary input `var_idx` (`0..num_vars`), where bit `idx` of the truth table
    /// corresponds to `(idx >> var_idx) & 1`.
    pub fn var(num_vars: u8, var_idx: u8) -> Self {
        assert!(var_idx < num_vars && num_vars <= 10);
        let mut tt = Self::zero(num_vars);
        let total_bits = 1usize << (num_vars as usize);
        for idx in 0..total_bits {
            if ((idx >> (var_idx as usize)) & 1) == 1 {
                tt.words[idx >> 6] |= 1u64 << (idx & 63);
            }
        }
        tt
    }

    /// Construct from a function `f(input_bits_mask) -> bool`.
    pub fn from_fn<F: Fn(usize) -> bool>(num_vars: u8, f: F) -> Self {
        assert!(num_vars <= 10);
        let mut tt = Self::zero(num_vars);
        let total_bits = 1usize << (num_vars as usize);
        for idx in 0..total_bits {
            if f(idx) {
                tt.words[idx >> 6] |= 1u64 << (idx & 63);
            }
        }
        tt
    }

    /// Construct from low 64-bit integer mask (for `n <= 6`).
    pub fn from_u64(num_vars: u8, mask: u64) -> Self {
        assert!(num_vars <= 6);
        let mut tt = Self::zero(num_vars);
        tt.words[0] = mask & Self::word0_mask(num_vars);
        tt
    }

    #[inline]
    pub fn eval(&self, idx: usize) -> bool {
        ((self.words[idx >> 6] >> (idx & 63)) & 1) == 1
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        let nw = Self::active_words(self.num_vars);
        for i in 0..nw {
            if self.words[i] != 0 {
                return false;
            }
        }
        true
    }

    #[inline]
    pub fn is_one(&self) -> bool {
        *self == Self::one(self.num_vars)
    }

    #[inline]
    pub fn popcount(&self) -> u32 {
        let nw = Self::active_words(self.num_vars);
        let mut s = 0u32;
        for i in 0..nw {
            s += self.words[i].count_ones();
        }
        s
    }

    /// Fast 64-bit Algebraic Normal Form (Möbius transform) word with degree <= 1
    /// (constant & linear) monomials cleared (`n <= 6`), for exact nonlinear subspace distance!
    #[inline]
    pub fn nonlinear_anf_u64(&self) -> u64 {
        debug_assert!(self.num_vars <= 6);
        let mut a = self.words[0] & Self::word0_mask(self.num_vars);
        let n = self.num_vars as usize;
        if n >= 1 {
            a ^= (a & 0x5555_5555_5555_5555) << 1;
        }
        if n >= 2 {
            a ^= (a & 0x3333_3333_3333_3333) << 2;
        }
        if n >= 3 {
            a ^= (a & 0x0F0F_0F0F_0F0F_0F0F) << 4;
        }
        if n >= 4 {
            a ^= (a & 0x00FF_00FF_00FF_00FF) << 8;
        }
        if n >= 5 {
            a ^= (a & 0x0000_FFFF_0000_FFFF) << 16;
        }
        if n >= 6 {
            a ^= (a & 0x0000_0000_FFFF_FFFF) << 32;
        }
        a &= Self::word0_mask(self.num_vars);
        // Clear constant (bit 0) and single-variable bits (1 << (1 << i))
        a &= !1u64;
        for i in 0..n {
            a &= !(1u64 << (1usize << i));
        }
        a
    }

    #[inline]
    pub fn bit_not(&self) -> Self {
        let mut out = Self::zero(self.num_vars);
        let nw = Self::active_words(self.num_vars);
        out.words[0] = (!self.words[0]) & Self::word0_mask(self.num_vars);
        for i in 1..nw {
            out.words[i] = !self.words[i];
        }
        out
    }

    #[inline]
    pub fn bit_and(&self, rhs: &Self) -> Self {
        let mut out = Self::zero(self.num_vars);
        let nw = Self::active_words(self.num_vars);
        for i in 0..nw {
            out.words[i] = self.words[i] & rhs.words[i];
        }
        out
    }

    #[inline]
    pub fn bit_or(&self, rhs: &Self) -> Self {
        let mut out = Self::zero(self.num_vars);
        let nw = Self::active_words(self.num_vars);
        for i in 0..nw {
            out.words[i] = self.words[i] | rhs.words[i];
        }
        out
    }

    #[inline]
    pub fn bit_xor(&self, rhs: &Self) -> Self {
        let mut out = Self::zero(self.num_vars);
        let nw = Self::active_words(self.num_vars);
        for i in 0..nw {
            out.words[i] = self.words[i] ^ rhs.words[i];
        }
        out
    }

    #[inline]
    pub fn bit_nor(&self, rhs: &Self) -> Self {
        self.bit_or(rhs).bit_not()
    }

    /// `sel ? when_one : when_zero`
    #[inline]
    pub fn bit_mux(&self, when_one: &Self, when_zero: &Self) -> Self {
        let mut out = Self::zero(self.num_vars);
        let nw = Self::active_words(self.num_vars);
        for i in 0..nw {
            let s = self.words[i];
            out.words[i] = (s & when_one.words[i]) | ((!s) & when_zero.words[i]);
        }
        out.words[0] &= Self::word0_mask(self.num_vars);
        out
    }

    /// Bitmask of primary inputs `0..num_vars` on which `self` actually depends.
    pub fn support_mask(&self) -> u16 {
        let n = self.num_vars as usize;
        let total = 1usize << n;
        let mut mask = 0u16;
        for v in 0..n {
            let step = 1usize << v;
            let mut dep = false;
            for idx in 0..total {
                if (idx & step) == 0 && self.eval(idx) != self.eval(idx | step) {
                    dep = true;
                    break;
                }
            }
            if dep {
                mask |= 1u16 << v;
            }
        }
        mask
    }

    /// Exact Khrapchenko combinatorial lower-bound measure `K(f) = |E(A, B)|^2 / (|A| * |B|)`
    /// for De Morgan `{AND2, OR2, NOT}` formula leaf size.
    pub fn khrapchenko_bound(&self) -> f64 {
        let n = self.num_vars as usize;
        let total = 1usize << n;
        let mut count_a = 0usize;
        let mut count_b = 0usize;
        let mut edges = 0usize;
        for x in 0..total {
            if self.eval(x) {
                count_a += 1;
                for bit in 0..n {
                    if !self.eval(x ^ (1usize << bit)) {
                        edges += 1;
                    }
                }
            } else {
                count_b += 1;
            }
        }
        if count_a == 0 || count_b == 0 {
            0.0
        } else {
            ((edges * edges) as f64) / ((count_a * count_b) as f64)
        }
    }

    /// Hex string representation of truth table (`MSB..LSB` hex nibbles).
    pub fn to_hex_string(&self) -> String {
        let total_bits = 1usize << (self.num_vars as usize);
        if total_bits < 4 {
            return format!("0x{:x}", self.words[0]);
        }
        let nibbles = total_bits / 4;
        let mut s = String::with_capacity(2 + nibbles);
        s.push_str("0x");
        for nib in (0..nibbles).rev() {
            let bit_pos = nib * 4;
            let val = (self.words[bit_pos >> 6] >> (bit_pos & 63)) & 0xF;
            s.push(char::from_digit(val as u32, 16).unwrap().to_ascii_uppercase());
        }
        s
    }
}

/// Fast exact `GF(2)` Gaussian-elimination basis over `TruthTable` vectors (up to 64 basis wires),
/// tracking exact linear combinations (`u64` combination masks) to test whether a target `TruthTable`
/// lies in the `XOR`-span of existing circuit wires!
#[derive(Clone)]
pub struct F2SpanBasis {
    num_vars: u8,
    pivots: Vec<(usize, TruthTable, u64)>, // (pivot_bit, reduced_tt, source_mask)
}

impl F2SpanBasis {
    pub fn new(num_vars: u8) -> Self {
        Self {
            num_vars,
            pivots: Vec::new(),
        }
    }

    /// Insert vector `tt` at basis index `basis_idx` (`0..64`). Returns `true` if linearly independent.
    pub fn insert(&mut self, mut tt: TruthTable, basis_idx: usize) -> bool {
        assert!(basis_idx < 64);
        let mut comb = 1u64 << basis_idx;
        for &(pbit, ref pvec, pcomb) in &self.pivots {
            if tt.eval(pbit) {
                tt = tt.bit_xor(pvec);
                comb ^= pcomb;
            }
        }
        if tt.is_zero() {
            return false;
        }
        // Find lowest set bit as pivot
        let nw = TruthTable::active_words(self.num_vars);
        let mut pbit = 0usize;
        for w in 0..nw {
            if tt.words[w] != 0 {
                pbit = (w << 6) + (tt.words[w].trailing_zeros() as usize);
                break;
            }
        }
        self.pivots.push((pbit, tt, comb));
        true
    }

    /// Project `target` onto the span: returns `(residual_tt, xor_combination_mask)`.
    /// If `residual_tt.is_zero()`, then `target` is the exact `XOR` of all basis vectors in `xor_combination_mask`!
    pub fn reduce(&self, mut target: TruthTable) -> (TruthTable, u64) {
        let mut comb = 0u64;
        for &(pbit, ref pvec, pcomb) in &self.pivots {
            if target.eval(pbit) {
                target = target.bit_xor(pvec);
                comb ^= pcomb;
            }
        }
        (target, comb)
    }
}
