"""
General Rissanen Two-Part MDL Anti-Unification (`LGG`) over repeated `have` blocks in Lean 4!
"""

import re
from typing import Dict, List, Tuple


def discover_two_part_mdl_antiunification(sig: str, body: str) -> List[Tuple[str, str]]:
    cands: List[Tuple[str, str]] = []
    matches = re.findall(
        r"have\s+[A-Za-z0-9_₀₁₂₃₄₅₆₇₈₉']+\s*:\s*([A-Za-z0-9_']+)\s+(-?\d+)\s*=\s*(-?\d+)\s*:=",
        body,
    )
    if len(matches) < 12:
        return cands

    fn = matches[0][0]
    pair_dict: Dict[int, int] = {}
    for _, ns, vs in matches:
        pair_dict[int(ns)] = int(vs)

    hyp_names = re.findall(r"\(([A-Za-z0-9_₀₁₂₃₄₅₆₇₈₉']+)\s*:\s*∀", sig)
    goal_m = re.search(r"\)\s*:\s*(.+?):=\s*by", sig, flags=re.DOTALL)
    goal_part = goal_m.group(1) if goal_m else sig
    m_goal_arg = re.search(rf"\b{re.escape(fn)}\s+(\d+)\b", goal_part)
    if not m_goal_arg:
        return cands
    target_n = int(m_goal_arg.group(1))

    # Pattern A: General Alternating / Periodic Arithmetic-Progression Recurrence!
    sorted_ns = sorted(pair_dict)
    gaps = [sorted_ns[i + 1] - sorted_ns[i] for i in range(min(30, len(sorted_ns) - 1))]
    if gaps:
        dom_d = max(set(gaps), key=gaps.count)
        per = 2 * dom_d
        prog0 = [n for n in sorted_ns if (n - target_n) % per == 0 and (n + per) in pair_dict]
        prog1 = [
            n for n in sorted_ns if (n - (target_n + dom_d)) % per == 0 and (n + per) in pair_dict
        ]
        if (
            len(prog0) >= 5
            and len(prog1) >= 5
            and all(pair_dict[n] == pair_dict[n + per] for n in prog0[:10])
            and all(pair_dict[n] == pair_dict[n + per] for n in prog1[:10])
        ):
            v0 = pair_dict[target_n]
            v1 = pair_dict[target_n + dom_d]
            top0 = max(n for n in sorted_ns if (n - target_n) % per == 0 and pair_dict[n] == v0)
            top1 = top0 - dom_d
            seed_ns = sorted([n for n in sorted_ns if n >= min(top0, v0, v1)], reverse=True)
            seed_lines = []
            prev_seed_names: List[str] = []
            for idx_s, s_n in enumerate(seed_ns):
                sname = f"hs_{idx_s}"
                h_insts = "\n  ".join([f"try have h_i_{idx_s}_{j} := {hn} {s_n} (by omega)" for j, hn in enumerate(hyp_names)])
                rw_lines = (
                    f"\n  try simp only [{', '.join(prev_seed_names)}] at *\n  try simp only [{', '.join(prev_seed_names)}] at *"
                    if prev_seed_names
                    else ""
                )
                seed_lines.append(
                    f"have {sname} : {fn} {s_n} = {pair_dict[s_n]} := by\n"
                    f"  {h_insts}\n"
                    f"  have heq_{idx_s} : ({s_n} + {dom_d} : Int) = {s_n + dom_d} := by omega\n"
                    f"  try simp only [heq_{idx_s}] at *{rw_lines}\n"
                    f"  omega"
                )
                prev_seed_names.append(sname)

            h_rec = hyp_names[-1] if hyp_names else "h₁"
            k_needed = (top0 - target_n) // per
            all_seeds_simp = ", ".join(prev_seed_names)
            ind_body = "\n".join(seed_lines) + f"""
have h_mdl_per : ∀ k : Nat, {fn} ({top0} - {per} * (k : Int)) = {v0} ∧ {fn} ({top1} - {per} * (k : Int)) = {v1} := by
  intro k; induction k with
  | zero =>
    have h_b1 := {h_rec} {top1} (by omega)
    have heq_z : ({top1} + {dom_d} : Int) = {top0} := by omega
    simp [heq_z, {all_seeds_simp}] at h_b1 ⊢
    try simp [{all_seeds_simp}] at h_b1 ⊢
    omega
  | succ k ih =>
    rcases ih with ⟨ih0, ih1⟩
    have s0 : {fn} ({top0} - {per} * ((k + 1 : Nat) : Int)) = {v0} := by
      have hr := {h_rec} ({top0} - {per} * ((k + 1 : Nat) : Int)) (by omega)
      have heq : {top0} - {per} * ((k + 1 : Nat) : Int) + {dom_d} = {top1} - {per} * (k : Int) := by omega
      rw [heq, ih1] at hr
      simp only [{all_seeds_simp}] at hr ⊢
      omega
    have s1 : {fn} ({top1} - {per} * ((k + 1 : Nat) : Int)) = {v1} := by
      have hr := {h_rec} ({top1} - {per} * ((k + 1 : Nat) : Int)) (by omega)
      have heq : {top1} - {per} * ((k + 1 : Nat) : Int) + {dom_d} = {top0} - {per} * ((k + 1 : Nat) : Int) := by omega
      rw [heq, s0] at hr
      simp only [{all_seeds_simp}] at hr ⊢
      omega
    exact ⟨s0, s1⟩
have h_fin := (h_mdl_per {k_needed}).1
have heq_fin : ({top0} - {per} * (({k_needed} : Nat) : Int) : Int) = {target_n} := by omega
rw [heq_fin] at h_fin
exact h_fin"""
            cands.append(("two_part_mdl_periodic_induction", ind_body))

    # Pattern B: Linear Step-2 Difference `f(n) - f(n - 2) = a * n + b` along parity of `target_n`!
    same_parity = sorted(n for n in pair_dict if n % 2 == target_n % 2)
    diffs2 = [(n, pair_dict[n] - pair_dict[n - 2]) for n in same_parity if (n - 2) in pair_dict]
    if len(diffs2) >= 6:
        (n0, d0), (n1, d1) = diffs2[0], diffs2[1]
        if n1 != n0 and (d1 - d0) % (n1 - n0) == 0:
            slope = (d1 - d0) // (n1 - n0)
            intercept = d0 - slope * n0
            if all(dv == slope * nk + intercept for nk, dv in diffs2[:8]):
                m_init = re.search(rf"\b{re.escape(fn)}\s+(\d+)\s*=\s*(-?\d+)", sig)
                given_n = int(m_init.group(1)) if m_init else same_parity[0]
                base_n = given_n if given_n % 2 == target_n % 2 else given_n + 1
                if base_n in pair_dict and target_n >= base_n:
                    base_val = pair_dict[base_n]
                    h_rel = hyp_names[0] if hyp_names else "h0"
                    steps_k = (target_n - base_n) // 2
                    lin_const = slope * base_n + 2 * slope + intercept
                    ind_lin = f"""have h_base : {fn} {base_n} = {base_val} := by
  have hb := {h_rel} {base_n}; simp at hb; grind only
have h_step2 : ∀ x : Int, {fn} (x + 2) - {fn} x = {slope} * (x + 2) + ({intercept}) := by
  intro x
  have ha := {h_rel} (x + 2)
  have hb := {h_rel} (x + 1)
  have he1 : x + 2 - 1 = x + 1 := by omega
  have he2 : x + 1 - 1 = x := by omega
  rw [he1] at ha; rw [he2] at hb
  grind only
have h_closed : ∀ k : Nat, {fn} ({base_n} + 2 * (k : Int)) = {base_val} + (k : Int) * ({lin_const}) + {slope} * (k : Int) * ((k : Int) - 1) := by
  intro k; induction k with
  | zero => simp [h_base]
  | succ k ih =>
    have hs := h_step2 ({base_n} + 2 * (k : Int))
    have heq : ({base_n} : Int) + 2 * (((k + 1 : Nat) : Int)) = {base_n} + 2 * (k : Int) + 2 := by omega
    rw [heq]
    grind only
have h_ans := h_closed {steps_k}
have heq_ans : ({base_n} : Int) + 2 * ({steps_k} : Nat) = {target_n} := by omega
rw [heq_ans] at h_ans
omega"""
                    cands.append(("two_part_mdl_quadratic_induction", ind_lin))

    return cands
