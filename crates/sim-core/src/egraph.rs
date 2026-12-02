//! Bounded Micro-E-Graph / Local Equivalence Saturation Polish (`micro_saturate`).
//!
//! Pure e-graphs (`egg`) explode exponentially in memory on deep non-monotonic paths,
//! while pure single-state Simulated Annealing can miss tiny 2-to-3 step local optima.
//! `micro_saturate` explores a bounded equivalence neighborhood (`max_states`) around a
//! low-temperature valley found by Parallel Tempering and extracts the exact global
//! Rissanen MDL minimum within that local pocket!

use crate::arena::{Arena, Node, NodeId};
use crate::mdl::MdlLoss;
use crate::rng::{FxHashSet, Rng};
use crate::rule::{RuleCategory, RuleSet};

/// Run a bounded local equivalence-graph BFS saturation around `start`,
/// returning `(best_node, best_energy, states_explored)`.
pub fn micro_saturate(
    arena: &mut Arena,
    start: NodeId,
    rules: &RuleSet,
    loss: &dyn MdlLoss,
    max_states: usize,
    rng: &mut Rng,
) -> (NodeId, f64, usize) {
    let start_q = arena.quench(start);
    let mut best_node = start_q;
    let mut best_energy = loss.energy(arena, start_q);

    if rules.is_empty() || max_states == 0 {
        return (best_node, best_energy, 1);
    }

    let mut visited: FxHashSet<NodeId> = FxHashSet::default();
    let mut frontier: Vec<(NodeId, f64)> = Vec::with_capacity(max_states.min(256));
    visited.insert(start_q);
    frontier.push((start_q, best_energy));

    while !frontier.is_empty() && visited.len() < max_states {
        // Best-first valley extraction: always expand the lowest-energy state in the local pocket first!
        let best_idx = frontier
            .iter()
            .enumerate()
            .min_by(|(_, a), (_, b)| a.1.partial_cmp(&b.1).unwrap_or(std::cmp::Ordering::Equal))
            .map(|(i, _)| i)
            .unwrap();
        let (cur, cur_e) = frontier.swap_remove(best_idx);

        // Prune branches that bloated far above best energy (bounded barrier slack)
        if cur_e > best_energy * 1.65 + 25.0 {
            continue;
        }

        let (loci, _) = arena.postorder_with_counts(cur);
        // Prioritize root and largest compound subexpressions
        for &locus in loci.iter().rev().take(12) {
            if matches!(arena.get(locus), Node::Rat(_) | Node::Sym(_)) {
                continue;
            }
            for r_idx in 0..rules.len() {
                // In micro-polish, focus on non-explosive rules (`Compress`, `Factor`, `Radical`, `Trig`, `Domain`)
                if rules.rules[r_idx].category() == RuleCategory::Expand && loci.len() > 20 {
                    continue;
                }
                let cands = rules.apply_at(r_idx, arena, locus, rng);
                for cand_sub in cands {
                    let next_root = if locus == cur {
                        cand_sub
                    } else {
                        arena.replace_subexpr(cur, locus, cand_sub)
                    };
                    let e = loss.energy(arena, next_root);
                    if e > cur_e + 6.0 {
                        continue;
                    }
                    if visited.insert(next_root) {
                        if e < best_energy {
                            best_energy = e;
                            best_node = next_root;
                        }
                        frontier.push((next_root, e));
                        if visited.len() >= max_states {
                            return (best_node, best_energy, visited.len());
                        }
                    }
                }
            }
        }
    }

    (best_node, best_energy, visited.len())
}
