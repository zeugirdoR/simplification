//! Next-Generation Symbolic Annealing Engine (`SimConfig`, `SimEngine`, `SimResult`):
//! - Metropolis-accepted Coupled Parallel Tempering local search (Replica Exchange)
//! - Boltzmann acceptance (`exp(-dE / T)`) with optional BitNet proposal `q(x'|x)` & tunneling potential
//! - Automatic Tree-Locus Energy-Weighted Sampling (replaces manual `subSim` `ops=(...)`)
//! - Short-term Tabu cycle prevention + Stagnation Reheating
//! - Bounded Micro-E-Graph valley polish + Rissanen Two-Part MDL automatic dictionary discovery

use crate::arena::{Arena, Node, NodeId, SymId};
use crate::egraph::micro_saturate;
use crate::mdl::{auto_discover_dictionary, MdlLoss};
use crate::poly::{poly_laurent_candidates, poly_simplify_ast};
use crate::rng::{FxHashMap, Rng};
use crate::rule::{RuleCategory, RuleSet};
use std::collections::VecDeque;

/// Pluggable proposal policy & compressibility critic (implemented by `CategoryGuide` and `BitNetGuide`).
pub trait ProposalGuide: Send + Sync {
    /// Unnormalized proposal weights over `rules` at `(root, locus)` and temperature `temp`.
    fn rule_weights(
        &self,
        arena: &Arena,
        root: NodeId,
        locus: NodeId,
        rules: &RuleSet,
        temp: f64,
    ) -> Vec<f64>;

    /// Estimated future MDL reduction `V(x) >= 0` for temperature-annealed barrier tunneling.
    fn tunneling_potential(&self, _arena: &Arena, _root: NodeId) -> f64 {
        0.0
    }
}

/// Default temperature-adaptive heuristic guide when running pure symbolic `Sim`.
#[derive(Clone, Debug, Default)]
pub struct CategoryGuide;

impl ProposalGuide for CategoryGuide {
    fn rule_weights(
        &self,
        _arena: &Arena,
        _root: NodeId,
        _locus: NodeId,
        rules: &RuleSet,
        temp: f64,
    ) -> Vec<f64> {
        rules
            .rules
            .iter()
            .map(|r| {
                let mult = match r.category() {
                    RuleCategory::Compress => {
                        if temp < 1.0 { 2.2 } else { 1.0 }
                    }
                    RuleCategory::Factor => {
                        if temp < 2.0 { 1.8 } else { 1.1 }
                    }
                    RuleCategory::Expand => {
                        if temp < 0.3 {
                            0.15
                        } else if temp > 4.0 {
                            1.8
                        } else {
                            0.85
                        }
                    }
                    RuleCategory::Radical | RuleCategory::Trig | RuleCategory::Domain => 1.25,
                };
                (r.base_weight() * mult).max(1e-4)
            })
            .collect()
    }
}

/// Configuration for `SimEngine`.
#[derive(Clone, Debug)]
pub struct SimConfig {
    /// Number of Parallel Tempering replicas spanning `[t_min, t_max]`.
    pub replicas: usize,
    /// Coldest replica temperature (near-greedy polisher).
    pub t_min: f64,
    /// Hottest replica temperature (barrier-crossing explorer).
    pub t_max: f64,
    /// Total MCMC proposal steps across the replica ensemble.
    pub steps: usize,
    /// Steps between adjacent-replica Metropolis exchange attempts.
    pub swap_interval: usize,
    /// Short-term Tabu queue length per replica to prevent `A <-> B` ping-pong.
    pub tabu_len: usize,
    /// Max states for bounded Micro-E-Graph local valley polish (`0` to disable).
    pub micro_egraph_budget: usize,
    /// Automatically invent Rissanen Two-Part MDL dictionary definitions (`z_k := subexpr`).
    pub enable_two_part_mdl: bool,
    /// Prefix for invented dictionary symbols (e.g. `"z"` or `"u"`).
    pub dict_prefix: String,
    /// Maximum number of invented dictionary definitions.
    pub max_dict_defs: usize,
    /// Weight of neural tunneling potential `V(x)` at finite `T` (`0.0` if unused).
    pub tunneling_kappa: f64,
    /// Deterministic RNG seed.
    pub seed: u64,
}

impl Default for SimConfig {
    fn default() -> Self {
        Self {
            replicas: 6,
            t_min: 0.15,
            t_max: 25.0,
            steps: 1200,
            swap_interval: 20,
            tabu_len: 12,
            micro_egraph_budget: 120,
            enable_two_part_mdl: false,
            dict_prefix: "u".to_string(),
            max_dict_defs: 6,
            tunneling_kappa: 0.35,
            seed: 8008,
        }
    }
}

/// Trace item recording a milestone improvement along the simplification trajectory.
#[derive(Clone, Debug)]
pub struct TraceStep {
    pub step: usize,
    pub rule_name: String,
    pub node: NodeId,
    pub energy: f64,
}

/// Output of `SimEngine::simplify`.
#[derive(Clone, Debug)]
pub struct SimResult {
    pub initial_node: NodeId,
    pub initial_energy: f64,
    pub best_node: NodeId,
    pub best_single_energy: f64,
    /// Invented or applied Two-Part MDL dictionary `[(z_k, definition_node)]`.
    pub dictionary: Vec<(SymId, NodeId)>,
    /// Final Two-Part MDL energy `L(D) + L(F | D)` (equals `best_single_energy` when `dictionary` is empty).
    pub final_two_part_energy: f64,
    pub proposals_evaluated: usize,
    pub accepted_moves: usize,
    pub replica_swaps: usize,
    pub trace: Vec<TraceStep>,
}

struct Replica {
    temp: f64,
    beta: f64,
    state: NodeId,
    energy: f64,
    eff_energy: f64,
    tabu: VecDeque<NodeId>,
    stagnant_steps: usize,
}

impl Replica {
    fn push_tabu(&mut self, id: NodeId, cap: usize) {
        if cap == 0 {
            return;
        }
        if self.tabu.len() >= cap {
            self.tabu.pop_front();
        }
        self.tabu.push_back(id);
    }
}

pub struct SimEngine<'a> {
    pub config: SimConfig,
    pub rules: &'a RuleSet,
    pub loss: &'a dyn MdlLoss,
    pub guide: &'a dyn ProposalGuide,
}

impl<'a> SimEngine<'a> {
    pub fn new(
        config: SimConfig,
        rules: &'a RuleSet,
        loss: &'a dyn MdlLoss,
        guide: &'a dyn ProposalGuide,
    ) -> Self {
        Self {
            config,
            rules,
            loss,
            guide,
        }
    }

    pub fn simplify(&self, arena: &mut Arena, start: NodeId) -> SimResult {
        let mut rng = Rng::from_seed(self.config.seed);
        let init_q = arena.quench(start);
        let init_energy = self.loss.energy(arena, init_q);

        let mut best_node = init_q;
        let mut best_energy = init_energy;
        let mut trace = vec![TraceStep {
            step: 0,
            rule_name: "quench_init".to_string(),
            node: init_q,
            energy: init_energy,
        }];

        if self.rules.is_empty() {
            let (dict_root, dict, two_e) = if self.config.enable_two_part_mdl {
                auto_discover_dictionary(
                    arena,
                    best_node,
                    self.loss,
                    &self.config.dict_prefix,
                    self.config.max_dict_defs,
                )
            } else {
                (best_node, Vec::new(), best_energy)
            };
            return SimResult {
                initial_node: init_q,
                initial_energy: init_energy,
                best_node: dict_root,
                best_single_energy: self.loss.energy(arena, dict_root),
                dictionary: dict,
                final_two_part_energy: two_e,
                proposals_evaluated: 0,
                accepted_moves: 0,
                replica_swaps: 0,
                trace,
            };
        }

        // Native Multivariate Polynomial GCD + Square-Free + Laurent Pre-Solve Quench!
        let has_poly_rule = self.rules.rules.iter().any(|r| r.name() == "poly_cancel_sqf");
        if self.config.steps == 0 {
            if has_poly_rule {
                let poly_node = poly_simplify_ast(arena, init_q);
                let poly_e = self.loss.energy(arena, poly_node);
                if poly_e <= best_energy {
                    best_node = poly_node;
                    best_energy = poly_e;
                    trace.push(TraceStep {
                        step: 0,
                        rule_name: "poly_cancel_sqf_only".to_string(),
                        node: best_node,
                        energy: best_energy,
                    });
                }
            }
            return SimResult {
                initial_node: init_q,
                initial_energy: init_energy,
                best_node,
                best_single_energy: best_energy,
                dictionary: Vec::new(),
                final_two_part_energy: best_energy,
                proposals_evaluated: 0,
                accepted_moves: 0,
                replica_swaps: 0,
                trace,
            };
        }

        let mut seed_pool: Vec<(NodeId, f64)> = Vec::new();
        if has_poly_rule && self.config.steps >= 25 {
            let poly_node = poly_simplify_ast(arena, init_q);
            let poly_e = self.loss.energy(arena, poly_node);
            if poly_e + 1e-9 < best_energy {
                best_energy = poly_e;
                best_node = poly_node;
                trace.push(TraceStep {
                    step: 0,
                    rule_name: "poly_cancel_sqf_init".to_string(),
                    node: best_node,
                    energy: best_energy,
                });
            }
            let laurent_cands = poly_laurent_candidates(arena, poly_node);
            let mut laurent_scored = Vec::with_capacity(laurent_cands.len());
            for lc in laurent_cands {
                let le = self.loss.energy(arena, lc);
                if le + 1e-9 < best_energy {
                    best_energy = le;
                    best_node = lc;
                    trace.push(TraceStep {
                        step: 0,
                        rule_name: "poly_laurent_init".to_string(),
                        node: best_node,
                        energy: best_energy,
                    });
                }
                laurent_scored.push((lc, le));
            }

            // Fast-path return if exact GCD reduction already collapsed to an atomic constant or symbol!
            if matches!(arena.get(best_node), Node::Rat(_) | Node::Sym(_)) {
                return SimResult {
                    initial_node: init_q,
                    initial_energy: init_energy,
                    best_node,
                    best_single_energy: best_energy,
                    dictionary: Vec::new(),
                    final_two_part_energy: best_energy,
                    proposals_evaluated: 1,
                    accepted_moves: 1,
                    replica_swaps: 0,
                    trace,
                };
            }

            seed_pool.push((best_node, best_energy));
            if poly_node != best_node && poly_e <= best_energy * 1.5 + 30.0 {
                seed_pool.push((poly_node, poly_e));
            }
            for (lc, le) in laurent_scored {
                if lc != best_node && le <= best_energy * 1.5 + 30.0 {
                    seed_pool.push((lc, le));
                }
            }
            if init_q != best_node && init_energy <= best_energy * 1.5 + 30.0 {
                seed_pool.push((init_q, init_energy));
            }
        }
        if seed_pool.is_empty() {
            seed_pool.push((best_node, best_energy));
        }

        // Build geometric temperature ladder `[t_min .. t_max]`
        let n_rep = self.config.replicas.max(1);
        let mut replicas: Vec<Replica> = Vec::with_capacity(n_rep);
        for i in 0..n_rep {
            let temp = if n_rep == 1 {
                self.config.t_min.max(1e-3)
            } else {
                let frac = (i as f64) / ((n_rep - 1) as f64);
                self.config.t_min * (self.config.t_max / self.config.t_min).powf(frac)
            };
            let (rep_state, rep_e) = seed_pool[i % seed_pool.len()];
            let pot = self.guide.tunneling_potential(arena, rep_state);
            let eff = rep_e - self.config.tunneling_kappa * temp.min(1.0) * pot;
            replicas.push(Replica {
                temp,
                beta: 1.0 / temp.max(1e-6),
                state: rep_state,
                energy: rep_e,
                eff_energy: eff,
                tabu: VecDeque::with_capacity(self.config.tabu_len + 1),
                stagnant_steps: 0,
            });
        }

        let mut proposals = 0usize;
        let mut accepts = 0usize;
        let mut swaps = 0usize;

        let total_iters = (self.config.steps / n_rep).max(1);
        for iter in 0..total_iters {
            for r_idx in 0..n_rep {
                proposals += 1;
                let cur_state = replicas[r_idx].state;
                let temp = replicas[r_idx].temp;

                // Sample subexpression locus weighted by structural complexity (automatic `subSim`!)
                let locus = sample_locus(arena, cur_state, &mut rng);

                // Sample transformation rule guided by `ProposalGuide` (CategoryGuide or BitNet b1.58!)
                let mut r_weights = self.guide.rule_weights(arena, cur_state, locus, self.rules, temp);
                let Some(mut chosen_rule) = rng.choose_weighted(&r_weights) else {
                    continue;
                };

                // Try up to 3 guided fallback rules (sampling from `r_weights` without replacement!)
                // if the top sampled rule has no match at `locus`.
                let mut cands = self.rules.apply_at(chosen_rule, arena, locus, &mut rng);
                if cands.is_empty() {
                    for _ in 0..3 {
                        r_weights[chosen_rule] = 0.0;
                        let Some(alt) = rng.choose_weighted(&r_weights) else {
                            break;
                        };
                        chosen_rule = alt;
                        let alt_cands = self.rules.apply_at(alt, arena, locus, &mut rng);
                        if !alt_cands.is_empty() {
                            cands = alt_cands;
                            break;
                        }
                    }
                }
                if cands.is_empty() {
                    replicas[r_idx].stagnant_steps += 1;
                    continue;
                }

                let cand_sub = cands[rng.gen_range(cands.len())];
                let next_state = if locus == cur_state {
                    cand_sub
                } else {
                    arena.replace_subexpr(cur_state, locus, cand_sub)
                };

                if next_state == cur_state {
                    replicas[r_idx].stagnant_steps += 1;
                    continue;
                }

                let next_energy = self.loss.energy(arena, next_state);

                // Always bypass Tabu if this sets a strict global best!
                let is_new_global_best = next_energy + 1e-9 < best_energy;
                if !is_new_global_best && replicas[r_idx].tabu.contains(&next_state) {
                    replicas[r_idx].stagnant_steps += 1;
                    continue;
                }

                let pot_next = self.guide.tunneling_potential(arena, next_state);
                let next_eff = next_energy - self.config.tunneling_kappa * temp.min(1.0) * pot_next;
                let d_eff = next_eff - replicas[r_idx].eff_energy;

                // Metropolis-accepted Coupled Parallel Tempering local search step (Boltzmann criterion)
                let accept = if d_eff <= 0.0 {
                    true
                } else {
                    let boltzmann = (-d_eff / temp).exp();
                    boltzmann > rng.next_f64()
                };

                if accept {
                    accepts += 1;
                    let prev = replicas[r_idx].state;
                    replicas[r_idx].push_tabu(prev, self.config.tabu_len);
                    replicas[r_idx].state = next_state;
                    replicas[r_idx].energy = next_energy;
                    replicas[r_idx].eff_energy = next_eff;
                    replicas[r_idx].stagnant_steps = 0;

                    if is_new_global_best {
                        best_energy = next_energy;
                        best_node = next_state;
                        trace.push(TraceStep {
                            step: proposals,
                            rule_name: self.rules.rules[chosen_rule].name().to_string(),
                            node: best_node,
                            energy: best_energy,
                        });
                    }
                } else {
                    replicas[r_idx].stagnant_steps += 1;
                    // Stagnation reheating / restart cold trapped replica from global best
                    if r_idx > 0 && replicas[r_idx].stagnant_steps > 80 {
                        replicas[r_idx].state = best_node;
                        replicas[r_idx].energy = best_energy;
                        let p = self.guide.tunneling_potential(arena, best_node);
                        replicas[r_idx].eff_energy =
                            best_energy - self.config.tunneling_kappa * temp.min(1.0) * p;
                        replicas[r_idx].stagnant_steps = 0;
                    }
                }
            }

            // Replica Exchange (Parallel Tempering swaps between adjacent temperatures)
            if n_rep > 1 && (iter + 1) % (self.config.swap_interval.max(1)) == 0 {
                let parity = (iter / self.config.swap_interval.max(1)) % 2;
                let mut r = parity;
                while r + 1 < n_rep {
                    let db = replicas[r].beta - replicas[r + 1].beta; // > 0 since r is colder
                    let de = replicas[r].energy - replicas[r + 1].energy;
                    let log_acc = db * de;
                    if log_acc >= 0.0 || log_acc.exp() > rng.next_f64() {
                        swaps += 1;
                        let s_tmp = replicas[r].state;
                        let e_tmp = replicas[r].energy;
                        replicas[r].state = replicas[r + 1].state;
                        replicas[r].energy = replicas[r + 1].energy;
                        replicas[r + 1].state = s_tmp;
                        replicas[r + 1].energy = e_tmp;

                        // Recompute effective energies at new temperatures
                        for k in [r, r + 1] {
                            let p = self.guide.tunneling_potential(arena, replicas[k].state);
                            replicas[k].eff_energy = replicas[k].energy
                                - self.config.tunneling_kappa * replicas[k].temp.min(1.0) * p;
                        }
                    }
                    r += 2;
                }
            }
        }

        // Valley Polish: Bounded Micro-E-Graph local saturation around `best_node`
        if self.config.micro_egraph_budget > 0 {
            let (polished, pol_e, explored) = micro_saturate(
                arena,
                best_node,
                self.rules,
                self.loss,
                self.config.micro_egraph_budget,
                &mut rng,
            );
            proposals += explored;
            if pol_e + 1e-9 < best_energy {
                best_node = polished;
                best_energy = pol_e;
                trace.push(TraceStep {
                    step: proposals,
                    rule_name: "micro_egraph_polish".to_string(),
                    node: best_node,
                    energy: best_energy,
                });
            }
        }

        // Post-anneal termwise square-free polish on additive splits before Two-Part MDL
        if has_poly_rule && self.config.steps >= 25 {
            if let Node::Add(ts) = arena.get(best_node).clone() {
                let nts: Vec<NodeId> = ts.iter().map(|&t| poly_simplify_ast(arena, t)).collect();
                let rebuilt = arena.q_add(nts);
                let reb_e = self.loss.energy(arena, rebuilt);
                if reb_e + 1e-9 < best_energy {
                    best_node = rebuilt;
                    best_energy = reb_e;
                    if self.config.micro_egraph_budget > 0 {
                        let (p2, pe2, ex2) = micro_saturate(
                            arena,
                            best_node,
                            self.rules,
                            self.loss,
                            self.config.micro_egraph_budget,
                            &mut rng,
                        );
                        proposals += ex2;
                        if pe2 + 1e-9 < best_energy {
                            best_node = p2;
                            best_energy = pe2;
                        }
                    }
                }
            }
        }

        // Optional Rissanen Two-Part MDL: discover optimal auxiliary variable dictionary `D`
        // AND run a brief post-dictionary polish on `F | D`!
        let (final_node, dict, final_two_part) = if self.config.enable_two_part_mdl {
            let (d_root, dict, _) = auto_discover_dictionary(
                arena,
                best_node,
                self.loss,
                &self.config.dict_prefix,
                self.config.max_dict_defs,
            );
            let polished_d = if !dict.is_empty() && self.config.micro_egraph_budget > 0 {
                let (p, _, _) = micro_saturate(
                    arena,
                    d_root,
                    self.rules,
                    self.loss,
                    self.config.micro_egraph_budget,
                    &mut rng,
                );
                p
            } else {
                d_root
            };
            let two_e = self.loss.two_part_energy(arena, polished_d, &dict);
            if two_e + 1e-9 < best_energy {
                trace.push(TraceStep {
                    step: proposals,
                    rule_name: format!("two_part_mdl_dict({})", dict.len()),
                    node: polished_d,
                    energy: two_e,
                });
                (polished_d, dict, two_e)
            } else {
                (best_node, Vec::new(), best_energy)
            }
        } else {
            (best_node, Vec::new(), best_energy)
        };

        let single_e = self.loss.energy(arena, final_node);
        SimResult {
            initial_node: init_q,
            initial_energy: init_energy,
            best_node: final_node,
            best_single_energy: single_e,
            dictionary: dict,
            final_two_part_energy: final_two_part,
            proposals_evaluated: proposals,
            accepted_moves: accepts,
            replica_swaps: swaps,
            trace,
        }
    }
}

/// Sample a compound subexpression locus `v` inside `root` with probability biased toward:
/// - Root node (~30% probability so global transforms like `1/(1/x)` or root factoring fire reliably)
/// - Compound subtrees weighted by `(subtree_nodes)^0.7` (automatic `subSim`!)
fn sample_locus(arena: &Arena, root: NodeId, rng: &mut Rng) -> NodeId {
    if rng.gen_bool(0.32) {
        return root;
    }
    let (order, _) = arena.postorder_with_counts(root);
    let mut size_map: FxHashMap<NodeId, usize> = FxHashMap::default();
    let mut cands: Vec<NodeId> = Vec::new();
    let mut weights: Vec<f64> = Vec::new();

    for &id in &order {
        let sz = match arena.get(id) {
            Node::Rat(_) | Node::Sym(_) => 1,
            Node::Add(xs) | Node::Mul(xs) | Node::Op { args: xs, .. } => {
                1 + xs.iter().map(|c| size_map[c]).sum::<usize>()
            }
        };
        size_map.insert(id, sz);
        if !matches!(arena.get(id), Node::Rat(_) | Node::Sym(_)) {
            cands.push(id);
            let mut w = (sz as f64).powf(0.7);
            if id == root {
                w *= 1.5;
            }
            weights.push(w);
        }
    }

    if cands.is_empty() {
        root
    } else if let Some(idx) = rng.choose_weighted(&weights) {
        cands[idx]
    } else {
        root
    }
}
