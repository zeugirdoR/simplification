//! Shared exact rational arithmetic (`i128`), deterministic PRNG, JSON writer helpers,
//! and generic Coupled Multi-Replica Parallel Tempering (`Sim`) engine for domain-specific algebras.
#![allow(dead_code)]

use std::collections::VecDeque;
use std::fmt;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct BigRat {
    pub num: i128,
    pub den: i128,
}

pub fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    if a == 0 { 1 } else { a }
}

impl BigRat {
    pub const ZERO: Self = Self { num: 0, den: 1 };
    pub const ONE: Self = Self { num: 1, den: 1 };
    pub const NEG_ONE: Self = Self { num: -1, den: 1 };

    pub fn new(mut num: i128, mut den: i128) -> Self {
        assert!(den != 0, "Zero denominator in BigRat");
        if num == 0 {
            return Self::ZERO;
        }
        if den < 0 {
            num = -num;
            den = -den;
        }
        let g = gcd_i128(num, den);
        Self {
            num: num / g,
            den: den / g,
        }
    }

    pub fn from_i64(n: i64) -> Self {
        Self {
            num: n as i128,
            den: 1,
        }
    }

    pub fn is_zero(self) -> bool {
        self.num == 0
    }

    pub fn is_one(self) -> bool {
        self.num == 1 && self.den == 1
    }

    pub fn is_neg_one(self) -> bool {
        self.num == -1 && self.den == 1
    }

    pub fn abs(self) -> Self {
        Self {
            num: self.num.abs(),
            den: self.den,
        }
    }

    pub fn neg(self) -> Self {
        Self {
            num: -self.num,
            den: self.den,
        }
    }

    pub fn add(self, rhs: Self) -> Self {
        let g = gcd_i128(self.den, rhs.den);
        let d1 = self.den / g;
        let d2 = rhs.den / g;
        let num = self.num * d2 + rhs.num * d1;
        let den = d1 * rhs.den;
        Self::new(num, den)
    }

    pub fn sub(self, rhs: Self) -> Self {
        self.add(rhs.neg())
    }

    pub fn mul(self, rhs: Self) -> Self {
        if self.num == 0 || rhs.num == 0 {
            return Self::ZERO;
        }
        let g1 = gcd_i128(self.num, rhs.den);
        let g2 = gcd_i128(rhs.num, self.den);
        Self::new((self.num / g1) * (rhs.num / g2), (self.den / g2) * (rhs.den / g1))
    }

    pub fn div(self, rhs: Self) -> Self {
        assert!(rhs.num != 0, "Division by zero in BigRat");
        self.mul(Self::new(rhs.den, rhs.num))
    }

    pub fn mdl_bits(self) -> f64 {
        fn int_bits(n: i128) -> f64 {
            if n == 0 {
                return 1.0;
            }
            let a = (n.unsigned_abs() as f64).max(1.0);
            let s = if n < 0 { 1.0 } else { 0.0 };
            1.0 + s + a.log2()
        }
        if self.den == 1 {
            if self.num == 1 {
                0.0
            } else if self.num == -1 {
                1.0
            } else {
                int_bits(self.num)
            }
        } else {
            1.5 + int_bits(self.num) + int_bits(self.den)
        }
    }
}

impl fmt::Display for BigRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "({}/{})", self.num, self.den)
        }
    }
}

/// Fast deterministic SplitMix64 / Xorshift PRNG.
#[derive(Clone, Debug)]
pub struct FastRng {
    state: u64,
}

impl FastRng {
    pub fn new(seed: u64) -> Self {
        Self {
            state: seed ^ 0x9E37_79B9_7F4A_7C15,
        }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }

    pub fn gen_range(&mut self, upper: usize) -> usize {
        if upper <= 1 {
            0
        } else {
            (self.next_u64() as usize) % upper
        }
    }
}

/// Domain state trait for Coupled Multi-Replica Parallel Tempering (`Sim`) + Greedy comparison.
pub trait AnnealDomain {
    type State: Clone;

    /// Exact MDL energy `L(state)` (or Two-Part `L(D) + L(F | D)`).
    fn energy(&self, state: &Self::State) -> f64;

    /// Structural fingerprint hash to prevent immediate `A <-> B` Tabu oscillation.
    fn state_hash(&self, state: &Self::State) -> u64;

    /// Generate candidate neighbor moves from `state` at replica temperature `temp`.
    /// May return a stochastically sampled neighborhood or full local neighborhood.
    fn neighbors(&self, state: &Self::State, temp: f64, rng: &mut FastRng) -> Vec<(String, Self::State)>;
}

#[derive(Clone, Debug)]
pub struct PtConfig {
    pub replicas: usize,
    pub t_min: f64,
    pub t_max: f64,
    pub steps: usize,
    pub swap_interval: usize,
    pub tabu_len: usize,
    pub seed: u64,
}

impl Default for PtConfig {
    fn default() -> Self {
        Self {
            replicas: 6,
            t_min: 0.15,
            t_max: 18.0,
            steps: 1200,
            swap_interval: 20,
            tabu_len: 16,
            seed: 2026,
        }
    }
}

#[derive(Clone, Debug)]
pub struct PtResult<S> {
    pub initial_energy: f64,
    pub best_state: S,
    pub best_energy: f64,
    pub proposals: usize,
    pub accepted: usize,
    pub swaps: usize,
    pub max_barrier_crossed: f64,
    pub milestones: Vec<(usize, String, f64)>,
}

/// Strict deterministic greedy descent: always picks the steepest strictly-improving neighbor (`dE < -1e-9`),
/// terminating immediately in any local minimum surrounded by uphill barriers (`dE >= 0`).
pub fn run_greedy<D: AnnealDomain>(domain: &D, start: &D::State, max_iters: usize, seed: u64) -> PtResult<D::State> {
    let mut rng = FastRng::new(seed);
    let mut cur = start.clone();
    let init_e = domain.energy(&cur);
    let mut cur_e = init_e;
    let mut proposals = 0usize;
    let mut accepted = 0usize;
    let mut milestones = vec![(0, "init".to_string(), init_e)];

    for step in 1..=max_iters {
        // Sample broadly at temp = 0.0
        let mut best_next: Option<(String, D::State, f64)> = None;
        for _ in 0..4 {
            let cands = domain.neighbors(&cur, 0.0, &mut rng);
            proposals += cands.len();
            for (rule, ns) in cands {
                let ne = domain.energy(&ns);
                if ne + 1e-9 < cur_e {
                    if best_next.as_ref().map_or(true, |(_, _, be)| ne < *be) {
                        best_next = Some((rule, ns, ne));
                    }
                }
            }
        }
        if let Some((rule, ns, ne)) = best_next {
            cur = ns;
            cur_e = ne;
            accepted += 1;
            milestones.push((step, rule, cur_e));
        } else {
            break;
        }
    }

    PtResult {
        initial_energy: init_e,
        best_state: cur,
        best_energy: cur_e,
        proposals,
        accepted,
        swaps: 0,
        max_barrier_crossed: 0.0,
        milestones,
    }
}

/// Coupled Multi-Replica Parallel Tempering (`Sim`) with Tabu memory, stagnation reheating,
/// and cold-valley greedy polish.
pub fn run_parallel_tempering<D: AnnealDomain>(domain: &D, start: &D::State, cfg: &PtConfig) -> PtResult<D::State> {
    let mut rng = FastRng::new(cfg.seed);
    let init_e = domain.energy(start);
    let mut best_state = start.clone();
    let mut best_e = init_e;
    let mut milestones = vec![(0, "init".to_string(), init_e)];
    let mut proposals = 0usize;
    let mut accepted = 0usize;
    let mut swaps = 0usize;
    let mut max_peak_before_best = init_e;
    let mut max_barrier_crossed = 0.0f64;

    struct Rep<S> {
        temp: f64,
        beta: f64,
        state: S,
        energy: f64,
        peak_since_low: f64,
        low_mark: f64,
        tabu: VecDeque<u64>,
        stagnant: usize,
    }

    let n_rep = cfg.replicas.max(1);
    let mut reps: Vec<Rep<D::State>> = (0..n_rep)
        .map(|i| {
            let temp = if n_rep == 1 {
                cfg.t_min
            } else {
                let f = (i as f64) / ((n_rep - 1) as f64);
                cfg.t_min * (cfg.t_max / cfg.t_min).powf(f)
            };
            Rep {
                temp,
                beta: 1.0 / temp.max(1e-6),
                state: start.clone(),
                energy: init_e,
                peak_since_low: init_e,
                low_mark: init_e,
                tabu: VecDeque::with_capacity(cfg.tabu_len + 1),
                stagnant: 0,
            }
        })
        .collect();

    for step in 1..=cfg.steps {
        for r_idx in 0..n_rep {
            let cands = domain.neighbors(&reps[r_idx].state, reps[r_idx].temp, &mut rng);
            if cands.is_empty() {
                continue;
            }
            proposals += cands.len();

            // Pick a candidate weighted by Boltzmann factor exp(-beta * (E' - E_cur)),
            // filtering Tabu unless strictly improving global best!
            let cur_e = reps[r_idx].energy;
            let beta = reps[r_idx].beta;
            let mut filtered: Vec<(usize, f64, u64)> = Vec::with_capacity(cands.len());
            for (ci, (_, cs)) in cands.iter().enumerate() {
                let ce = domain.energy(cs);
                let ch = domain.state_hash(cs);
                if ce + 1e-9 < best_e || !reps[r_idx].tabu.contains(&ch) {
                    filtered.push((ci, ce, ch));
                }
            }
            if filtered.is_empty() {
                let ci = rng.gen_range(cands.len());
                let ce = domain.energy(&cands[ci].1);
                let ch = domain.state_hash(&cands[ci].1);
                filtered.push((ci, ce, ch));
            }

            // Pick one proposal uniformly from generated neighbors and apply exact Metropolis acceptance
            // (with steepest-neighbor bias on the coldest replica `r_idx == 0`).
            let chosen_pos = if r_idx == 0 {
                let mut min_i = 0;
                for i in 1..filtered.len() {
                    if filtered[i].1 < filtered[min_i].1 {
                        min_i = i;
                    }
                }
                min_i
            } else {
                rng.gen_range(filtered.len())
            };

            let (ci, cand_e, cand_h) = filtered[chosen_pos];
            let de = cand_e - cur_e;
            let accept = if de <= 0.0 {
                true
            } else {
                rng.next_f64() < (-beta * de).exp()
            };

            if accept {
                let (ref rule_name, ref next_s) = cands[ci];
                reps[r_idx].state = next_s.clone();
                reps[r_idx].energy = cand_e;
                if reps[r_idx].tabu.len() >= cfg.tabu_len && cfg.tabu_len > 0 {
                    reps[r_idx].tabu.pop_front();
                }
                if cfg.tabu_len > 0 {
                    reps[r_idx].tabu.push_back(cand_h);
                }
                accepted += 1;

                if cand_e > reps[r_idx].peak_since_low {
                    reps[r_idx].peak_since_low = cand_e;
                }
                if cand_e + 1e-9 < reps[r_idx].low_mark {
                    let barrier = reps[r_idx].peak_since_low - reps[r_idx].low_mark;
                    if barrier > max_barrier_crossed && cand_e + 1e-9 < init_e {
                        max_barrier_crossed = barrier;
                    }
                    reps[r_idx].low_mark = cand_e;
                    reps[r_idx].peak_since_low = cand_e;
                }

                if cand_e > max_peak_before_best {
                    max_peak_before_best = cand_e;
                }

                if cand_e + 1e-9 < best_e {
                    best_e = cand_e;
                    best_state = next_s.clone();
                    milestones.push((step, rule_name.clone(), best_e));
                    reps[r_idx].stagnant = 0;
                } else {
                    reps[r_idx].stagnant += 1;
                }
            } else {
                reps[r_idx].stagnant += 1;
            }

            // Reheat warm stagnant replicas back to best_state to launch fresh barrier crossings
            if r_idx > 0 && reps[r_idx].stagnant > 160 {
                reps[r_idx].state = best_state.clone();
                reps[r_idx].energy = best_e;
                reps[r_idx].low_mark = best_e;
                reps[r_idx].peak_since_low = best_e;
                reps[r_idx].stagnant = 0;
            }
        }

        // Parallel Tempering adjacent replica exchange
        if cfg.swap_interval > 0 && step % cfg.swap_interval == 0 && n_rep >= 2 {
            let parity = (step / cfg.swap_interval) % 2;
            let mut i = parity;
            while i + 1 < n_rep {
                let d_beta = reps[i].beta - reps[i + 1].beta;
                let d_e = reps[i].energy - reps[i + 1].energy;
                let log_acc = d_beta * d_e;
                if log_acc >= 0.0 || rng.next_f64() < log_acc.exp() {
                    let (left, right) = reps.split_at_mut(i + 1);
                    let ra = &mut left[i];
                    let rb = &mut right[0];
                    std::mem::swap(&mut ra.state, &mut rb.state);
                    std::mem::swap(&mut ra.energy, &mut rb.energy);
                    std::mem::swap(&mut ra.peak_since_low, &mut rb.peak_since_low);
                    std::mem::swap(&mut ra.low_mark, &mut rb.low_mark);
                    swaps += 1;
                }
                i += 2;
            }
        }
    }

    // Final cold-valley greedy polish from best_state
    let polished = run_greedy(domain, &best_state, 60, cfg.seed ^ 0x55AA);
    proposals += polished.proposals;
    accepted += polished.accepted;
    if polished.best_energy + 1e-9 < best_e {
        best_e = polished.best_energy;
        best_state = polished.best_state;
        milestones.push((cfg.steps + 1, "valley_polish".to_string(), best_e));
    }

    PtResult {
        initial_energy: init_e,
        best_state,
        best_energy: best_e,
        proposals,
        accepted,
        swaps,
        max_barrier_crossed,
        milestones,
    }
}

pub fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}
