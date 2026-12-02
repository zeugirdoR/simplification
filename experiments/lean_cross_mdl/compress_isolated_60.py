#!/usr/bin/env python3
"""
Stage 1: Automated Per-Theorem Isolated `Sim` Compressor with Joint Source + Kernel MDL
across all 60 real published LLM proofs (`corpus_60.json`), verified in Lean 4.36.0 (`0` `sorryAx`).

Joint Source + Kernel MDL Objective:
  E(pi) = LoC(pi) + ALPHA * log2(max(1, KernelTree(pi))) + BETA * KernelDAG(pi)
with ALPHA = 0.5, BETA = 0.005.
"""
import json
import math
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile
import time
from typing import Dict, List, Optional, Tuple

ROOT = pathlib.Path("/home/crod569/antigravity/simplification")
LEAN_BIN = ROOT / ".toolchain" / "lean4" / "bin" / "lean"
WORK_DIR = ROOT / "experiments" / "lean_cross_mdl"
sys.path.insert(0, str(ROOT / "experiments" / "lean_llm"))
from antiunify_mdl import discover_two_part_mdl_antiunification as legacy_antiunify_mdl

ALPHA = 0.5
BETA = 0.005


def joint_mdl_energy(loc: int, tree: int, dag: int) -> float:
    return loc + ALPHA * math.log2(max(1, tree)) + BETA * dag


def count_code_lines(text: str) -> int:
    return len([l for l in text.splitlines() if l.strip() and not l.strip().startswith("--")])


def extract_balanced_binders(sig: str) -> List[Tuple[str, str]]:
    """Extract `(name : type)` top-level binders with balanced parentheses."""
    out = []
    i = 0
    n = len(sig)
    while i < n:
        if sig[i] == "(":
            depth = 1
            j = i + 1
            while j < n and depth > 0:
                if sig[j] == "(":
                    depth += 1
                elif sig[j] == ")":
                    depth -= 1
                j += 1
            if depth == 0:
                inner = sig[i + 1 : j - 1].strip()
                if ":" in inner:
                    lhs, rhs = inner.split(":", 1)
                    out.append((lhs.strip(), rhs.strip()))
                i = j
                continue
        i += 1
    return out


def run_lean_candidates(
    sig: str, candidates: List[Tuple[str, str]], heartbeats: int = 250000, timeout_sec: int = 20
) -> Dict[str, Tuple[int, int]]:
    if not candidates:
        return {}
    lines = [
        "import compat_prelude",
        "set_option linter.unusedVariables false",
        "set_option linter.unusedSimpArgs false",
        f"set_option maxHeartbeats {heartbeats}\n",
    ]
    tags = []
    for idx, (tag, body) in enumerate(candidates):
        safe_tag = f"c_{idx}"
        renamed_sig = re.sub(
            r"^theorem\s+[A-Za-z0-9_']+", f"theorem {safe_tag}", sig.strip(), count=1
        )
        body_lines = [l for l in body.splitlines() if l.strip() and not l.strip().startswith("--")]
        if not body_lines:
            continue
        if len(candidates) == 1:
            indented = "\n".join("  " + l for l in body_lines)
            wrapped = f"{renamed_sig}\n{indented}\n"
        else:
            indented = "\n".join("      " + l for l in body_lines)
            wrapped = f"{renamed_sig}\n  first\n  | (\n{indented}\n  )\n  | sorry\n"
        lines.append(wrapped)
        tags.append((safe_tag, tag))

    inspector = r"""
open Lean Elab Command in
#eval show CommandElabM Unit from do
  IO.println "REACHED_EVAL"
  let env ← getEnv
  let countExpr (e : Expr) : IO (Bool × Nat × Nat) := do
    let mRef ← IO.mkRef (Std.HashMap.emptyWithCapacity 128 : Std.HashMap Expr Nat)
    let sRef ← IO.mkRef (Std.HashMap.emptyWithCapacity 128 : Std.HashMap Expr Nat)
    let sorryRef ← IO.mkRef false
    let rec go (c : Expr) : IO Nat := do
      if let .const nm _ := c then
        if nm == ``sorryAx then sorryRef.set true
      let m ← mRef.get
      if let some prev := m[c]? then
        mRef.set (m.insert c (prev + 1))
        return (← sRef.get).getD c 1
      mRef.set (m.insert c 1)
      let sz ← match c with
        | .app f a => pure (1 + (← go f) + (← go a))
        | .lam _ t b _ => pure (1 + (← go t) + (← go b))
        | .forallE _ t b _ => pure (1 + (← go t) + (← go b))
        | .letE _ t v b _ => pure (1 + (← go t) + (← go v) + (← go b))
        | .mdata _ b => go b
        | .proj _ _ b => pure (1 + (← go b))
        | _ => pure 1
      sRef.modify (·.insert c sz)
      return sz
    let tr ← go e
    let hasSorry ← sorryRef.get
    let dg := (← mRef.get).size
    return (!hasSorry, tr, dg)
"""
    for safe_tag, orig_tag in tags:
        inspector += f"""
  if let some (.thmInfo tv) := env.find? `{safe_tag} then
    let (ok, tr, dg) ← liftIO (countExpr tv.value)
    if ok then
      IO.println s!"LEAN_OK\\t{orig_tag}\\t{{tr}}\\t{{dg}}"
"""
    lines.append(inspector)
    full_src = "\n".join(lines)

    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(full_src)
        tmp_path = tf.name

    try:
        env = os.environ.copy()
        env["PATH"] = f"{LEAN_BIN.parent}:/usr/bin:/bin"
        env["LEAN_PATH"] = str(WORK_DIR)
        proc = subprocess.run(
            [str(LEAN_BIN), tmp_path],
            capture_output=True,
            text=True,
            env=env,
            timeout=timeout_sec,
        )
        reached = "REACHED_EVAL" in proc.stdout
        out_map: Dict[str, Tuple[int, int]] = {}
        for line in proc.stdout.splitlines():
            if line.startswith("LEAN_OK\t"):
                _, tg, tr_s, dg_s = line.split("\t")
                out_map[tg] = (int(tr_s), int(dg_s))
        if not reached and len(candidates) > 1:
            mid = len(candidates) // 2
            out_map.update(run_lean_candidates(sig, candidates[:mid], heartbeats, timeout_sec))
            out_map.update(run_lean_candidates(sig, candidates[mid:], heartbeats, timeout_sec))
        return out_map
    except subprocess.TimeoutExpired:
        if len(candidates) > 1:
            mid = len(candidates) // 2
            out_map = {}
            out_map.update(run_lean_candidates(sig, candidates[:mid], heartbeats, timeout_sec))
            out_map.update(run_lean_candidates(sig, candidates[mid:], heartbeats, timeout_sec))
            return out_map
        return {}
    finally:
        try:
            os.unlink(tmp_path)
        except OSError:
            pass


def propose_gcd_lcm(sig: str) -> List[Tuple[str, str]]:
    cands = []
    m = re.search(r"Nat\.gcd\s+([A-Za-z0-9_']+)\s+([A-Za-z0-9_']+)", sig)
    if m and "Nat.lcm" in sig:
        a, b = m.group(1), m.group(2)
        cands.append(("gcd_mul_lcm_omega", f"have h_gl := Nat.gcd_mul_lcm {a} {b}\nsimp_all\nomega"))
        cands.append(("gcd_mul_lcm_grind", f"have h_gl := Nat.gcd_mul_lcm {a} {b}\ngrind"))
    if "Nat.gcd" in sig and "Nat" in sig:
        m_lin = re.search(
            r"Nat\.gcd\s*\((\d+)\s*\*\s*([A-Za-z0-9_']+)\s*\+\s*(\d+)\)\s*\((\d+)\s*\*\s*\2\s*\+\s*(\d+)\)\s*=\s*1",
            sig,
        )
        if m_lin:
            a1, v, b1, a2, b2 = int(m_lin.group(1)), m_lin.group(2), int(m_lin.group(3)), int(m_lin.group(4)), int(m_lin.group(5))
            steps = []
            x_a, x_b, y_a, y_b = a1, b1, a2, b2
            for idx in range(5):
                if y_a == 0 and y_b == 1:
                    break
                if (x_a, x_b) >= (y_a, y_b) and y_a > 0:
                    q = min(x_a // y_a, x_b // y_b) if y_b > 0 else x_a // y_a
                    if q >= 1:
                        r_a, r_b = x_a - q * y_a, x_b - q * y_b
                        steps.append(
                            f"have hs_{idx} : Nat.gcd ({x_a} * {v} + {x_b}) ({y_a} * {v} + {y_b}) = Nat.gcd ({r_a} * {v} + {r_b}) ({y_a} * {v} + {y_b}) := by\n"
                            f"  rw [Nat.gcd_comm, Nat.gcd_rec]\n"
                            f"  have heq : {x_a} * {v} + {x_b} = ({r_a} * {v} + {r_b}) + ({y_a} * {v} + {y_b}) * {q} := by grind\n"
                            f"  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]"
                        )
                        x_a, x_b = r_a, r_b
                    else:
                        steps.append(f"have hs_{idx} := Nat.gcd_comm ({x_a} * {v} + {x_b}) ({y_a} * {v} + {y_b})")
                        x_a, x_b, y_a, y_b = y_a, y_b, x_a, x_b
                else:
                    steps.append(f"have hs_{idx} := Nat.gcd_comm ({x_a} * {v} + {x_b}) ({y_a} * {v} + {y_b})")
                    x_a, x_b, y_a, y_b = y_a, y_b, x_a, x_b
            if steps:
                cands.append(("euclidean_symbolic_gcd", "\n".join(steps) + "\nsimp_all [Nat.gcd_one_left, Nat.gcd_one_right]"))
    return cands


def propose_bounded_exp_witness(sig: str) -> List[Tuple[str, str]]:
    cands = []
    m = re.search(
        r"\(([A-Za-z0-9_₀₁₂₃₄₅₆₇₈₉']+)\s*:\s*(\d+)\s*\^\s*([A-Za-z0-9_']+)\s*\*\s*(\d+)\s*\^\s*([A-Za-z0-9_']+)\s*=\s*(\d+)\)",
        sig,
    )
    if not m:
        return cands
    h_eq, b1_s, x_v, b2_s, y_v, c_s = m.groups()
    b1, b2, C = int(b1_s), int(b2_s), int(c_s)
    if b1 < 2 or b2 < 2 or C < 1:
        return cands
    B1 = 1
    while b1 ** B1 <= C:
        B1 += 1
    B2 = 1
    while b2 ** B2 <= C:
        B2 += 1
    goal_m = re.search(r"\)\s*:\s*(.+?):=\s*by", sig, flags=re.DOTALL)
    if not goal_m:
        return cands
    goal_str = goal_m.group(1).strip()
    q_expr = re.sub(rf"\b{re.escape(x_v)}\b", "_a.val", goal_str)
    q_expr = re.sub(rf"\b{re.escape(y_v)}\b", "_b.val", q_expr)
    fin_body = f"""have hx : {x_v} < {B1} := Nat.lt_of_not_le fun h =>
  Nat.not_le_of_gt (Nat.le_of_ble_eq_true (rfl : Nat.ble ({C} + 1) ({b1} ^ {B1} * 1) = true)) ({h_eq} ▸ Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.zero_lt_succ _) h) (Nat.one_le_pow {y_v} {b2} (Nat.zero_lt_succ _)))
have hy : {y_v} < {B2} := Nat.lt_of_not_le fun h =>
  Nat.not_le_of_gt (Nat.le_of_ble_eq_true (rfl : Nat.ble ({C} + 1) (1 * {b2} ^ {B2}) = true)) ({h_eq} ▸ Nat.mul_le_mul (Nat.one_le_pow {x_v} {b1} (Nat.zero_lt_succ _)) (Nat.pow_le_pow_right (Nat.zero_lt_succ _) h))
exact (by decide : ∀ _a : Fin {B1}, ∀ _b : Fin {B2}, {b1} ^ _a.val * {b2} ^ _b.val = {C} → ({q_expr})) ⟨{x_v}, hx⟩ ⟨{y_v}, hy⟩ {h_eq}"""
    cands.append(("bounded_monotone_fin_decide", fin_body))
    return cands


def propose_mod_residue_split(sig: str) -> List[Tuple[str, str]]:
    cands = []
    moduli = set()
    for pat in [r"\b(\d+)\s*∣", r"%\s*(\d+)\b", r"\[Z?MOD\s+(\d+)\]"]:
        for m_str in re.findall(pat, sig):
            v = int(m_str)
            if 2 <= v <= 18:
                moduli.add(v)

    m_ex = re.search(r":\s*∃\s+[A-Za-z0-9_']+\s*:\s*Int,\s*(.+?)\s*=\s*(\d+)\s*\*\s*[A-Za-z0-9_']+\s*\+\s*(\d+)", sig)
    if m_ex:
        lhs_e, mod_s, rem_s = m_ex.group(1).strip(), int(m_ex.group(2)), int(m_ex.group(3))
        var_m = re.search(r"\(([A-Za-z0-9_']+)\s*:\s*Int\)", sig)
        if var_m and 2 <= mod_s <= 16:
            vn = var_m.group(1)
            disj = " ∨ ".join(f"{vn} % {mod_s} = {r}" for r in range(mod_s))
            bars = " | ".join(["hm"] * mod_s)
            cands.append((
                f"existential_mod_{mod_s}_split",
                f"refine ⟨({lhs_e} - {rem_s}) / {mod_s}, ?_⟩\n"
                f"have h_res : {lhs_e} % {mod_s} = {rem_s} := by\n"
                f"  have hm : {disj} := by omega\n"
                f"  rcases hm with {bars} <;> simp [Int.mul_emod, Int.add_emod, Int.pow_emod, hm] at * <;> omega\n"
                f"omega",
            ))

    vars_found = re.findall(r"[\(\{]([A-Za-z0-9_']+)\s*:\s*(Nat|Int)[\)\}]", sig)
    forall_vars = re.findall(r"∀\s+([A-Za-z0-9_']+)\s*:\s*(Nat|Int)", sig)
    if not vars_found and forall_vars:
        vn, vty = forall_vars[0]
        arrow_cnt = sig.split(":=", 1)[0].split("∀", 1)[1].count("→")
        h_intros = " ".join(f"_h{i}" for i in range(arrow_cnt))
        intro_line = f"intro {vn} {h_intros}".strip() + "\n"
        target_vars = [(vn, vty, intro_line)]
    elif vars_found:
        target_vars = [(vars_found[0][0], vars_found[0][1], "")]
    else:
        target_vars = []

    for m_val in sorted(moduli, reverse=True):
        for vn, vty, intro_line in target_vars:
            disj = " ∨ ".join(f"{vn} % {m_val} = {r}" for r in range(m_val))
            bars = " | ".join(["hm"] * m_val)
            body = (
                f"{intro_line}"
                f"try simp only [Nat.dvd_iff_mod_eq_zero, Int.dvd_iff_emod_eq_zero, Nat.modEq_iff, Int.modEq_iff, Nat.choose_two_right] at *\n"
                f"have hm : {disj} := by omega\n"
                f"rcases hm with {bars} <;> simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Int.add_emod, Int.mul_emod, Int.sub_emod, Int.pow_emod, hm] at * <;> try omega <;> try decide"
            )
            cands.append((f"mod_{m_val}_residue_split", body))
    return cands


def propose_induction_and_comb(sig: str) -> List[Tuple[str, str]]:
    cands = []
    if "Nat.choose" in sig:
        vars_nat = re.findall(r"\(([A-Za-z0-9_']+(?:\s+[A-Za-z0-9_']+)*)\s*:\s*Nat\)", sig)
        flat_vars = [v for grp in vars_nat for v in grp.split()]
        if len(flat_vars) >= 2:
            v0, v1 = flat_vars[0], flat_vars[1]
            cands.append((
                "choose_cases_omega",
                f"rcases {v0} with _ | {v0} <;> rcases {v1} with _ | {v1} <;> simp_all [Nat.choose_succ_succ] <;> omega",
            ))
    m_nat = re.search(r"\(([A-Za-z0-9_']+)\s*:\s*Nat\)", sig)
    if m_nat:
        vn = m_nat.group(1)
        cands.append((
            "nat_induction_grind",
            f"induction {vn} with\n"
            f"| zero => simp_all <;> try decide <;> try omega\n"
            f"| succ {vn} ih => simp_all [Nat.pow_succ, Nat.mul_add, Nat.add_mul] <;> try omega <;> try grind",
        ))
        m_exp_dvd = re.search(r"(\d+)\s*∣\s*(\d+)\s*\^\s*\(" + re.escape(vn) + r"\s*\+\s*(\d+)\)\s*\+\s*(\d+)", sig)
        if m_exp_dvd:
            mod_m, base_b, sh_c, add_d = map(int, m_exp_dvd.groups())
            rem_r = (base_b ** sh_c) % mod_m
            if (rem_r + add_d) % mod_m == 0 and (rem_r * base_b) % mod_m == rem_r:
                cands.append((
                    "exp_const_mod_induction",
                    f"have hpow : {base_b} ^ ({vn} + {sh_c}) % {mod_m} = {rem_r} := by\n"
                    f"  induction {vn} with\n"
                    f"  | zero => decide\n"
                    f"  | succ k ih => rw [Nat.add_right_comm, Nat.pow_succ, Nat.mul_mod, ih]; decide\n"
                    f"rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hpow]; decide",
                ))
    return cands


def propose_recurrence_isolated(sig: str, body: str) -> List[Tuple[str, str]]:
    cands = []
    # 1. Include proven Two-Part MDL anti-unification over repeated `have` blocks
    for tg, bd in legacy_antiunify_mdl(sig, body):
        cands.append((tg, bd))

    # 2. General Order-<=4 Forward Periodic Sequence Synthesis (balanced-binder parser!)
    binders = extract_balanced_binders(sig)
    seq_binders = [(nm, ty) for nm, ty in binders if re.match(r"^Nat\s*→\s*(Nat|Int)$", ty)]
    if seq_binders:
        fn = seq_binders[0][0]
        cod_ty = "Int" if "Int" in seq_binders[0][1] else "Nat"
        inits: Dict[int, int] = {}
        init_hyps: Dict[int, str] = {}
        rec_hyp: Optional[Tuple[str, str, str]] = None
        for b_nm, b_ty in binders:
            m_init = re.match(rf"^{re.escape(fn)}\s+(\d+)\s*=\s*(-?\d+)$", b_ty)
            if m_init:
                idx_i, val_i = int(m_init.group(1)), int(m_init.group(2))
                inits[idx_i] = val_i
                init_hyps[idx_i] = b_nm
            m_r = re.match(rf"^∀\s+n(?:\s*(?:≥|>)\s*\d+)?,\s*{re.escape(fn)}\s*(\(n\s*\+\s*\d+\)|n)\s*=\s*(.+)$", b_ty)
            if m_r:
                rec_hyp = (b_nm, m_r.group(1).strip(), m_r.group(2).strip())

        if len(inits) >= 2 and rec_hyp is not None:
            min_idx = min(inits)
            h_rec_nm, lhs_arg, rhs_expr = rec_hyp
            goal_s = sig.split(":=", 1)[0].split(") :", 1)[-1]
            mod_m = None
            m_gmod = re.search(r"%\s*(\d+)\s*=", goal_s)
            if m_gmod:
                mod_m = int(m_gmod.group(1))
            elif "Even" in goal_s or "Odd" in goal_s:
                mod_m = 2

            if lhs_arg == "n":
                offs = [int(x) for x in re.findall(rf"{re.escape(fn)}\s*\(n\s*-\s*(\d+)\)", rhs_expr)]
                order = max(offs) if offs else 0
            else:
                m_sh = re.search(r"n\s*\+\s*(\d+)", lhs_arg)
                order = int(m_sh.group(1)) if m_sh else 0

            if 2 <= order <= 4 and all((min_idx + j) in inits for j in range(order)):
                vals = dict(inits)

                def eval_rhs(n_val: int) -> int:
                    ep = rhs_expr
                    ep = re.sub(rf"{re.escape(fn)}\s*\(n\s*-\s*(\d+)\)", lambda m0: f"({vals[n_val - int(m0.group(1))]})", ep)
                    ep = re.sub(rf"{re.escape(fn)}\s*\(n\s*\+\s*(\d+)\)", lambda m0: f"({vals[n_val + int(m0.group(1))]})", ep)
                    ep = re.sub(rf"\b{re.escape(fn)}\s+n\b", lambda _m: f"({vals[n_val]})", ep)
                    return int(eval(ep))

                for step_i in range(min_idx + order, min_idx + 80):
                    vals[step_i] = eval_rhs(step_i) if lhs_arg == "n" else eval_rhs(step_i - order)

                seq = [vals[min_idx + i] % mod_m if mod_m else vals[min_idx + i] for i in range(70)]
                period = None
                for p in range(1, 30):
                    if all(seq[i] == seq[i + p] for i in range(40)):
                        period = p
                        break

                if period is not None:
                    v_init = [seq[j] for j in range(4)]
                    if lhs_arg == "n":
                        lean_step = re.sub(rf"{re.escape(fn)}\s*\(n\s*-\s*(\d+)\)", lambda m0: f"s{4 - int(m0.group(1))}", rhs_expr)
                    else:
                        lean_step = re.sub(rf"{re.escape(fn)}\s*\(n\s*\+\s*(\d+)\)", lambda m0: f"s{4 - order + int(m0.group(1))}", rhs_expr)
                        lean_step = re.sub(rf"\b{re.escape(fn)}\s+n\b", f"s{4 - order}", lean_step)
                    if mod_m:
                        lean_step = f"({lean_step}) % {mod_m}"

                    g_expr = f"(fun k => {fn} (k + {min_idx}) % {mod_m})" if min_idx > 0 and mod_m else (
                        f"(fun k => {fn} k % {mod_m})" if mod_m else (
                            f"(fun k => {fn} (k + {min_idx}))" if min_idx > 0 else fn
                        )
                    )
                    init_list_s = ", ".join(init_hyps.values())
                    hb_pfs = []
                    for j in range(4):
                        idx_j = min_idx + j
                        if idx_j in init_hyps:
                            hb_pfs.append(f"(by try dsimp [gfn]; simp [{init_hyps[idx_j]}])")
                        elif lhs_arg == "n":
                            if j == 2:
                                hb_pfs.append(f"(by try dsimp [gfn]; rw [{h_rec_nm} {idx_j} (by decide)]; simp [{init_list_s}])")
                            else:
                                hb_pfs.append(f"(by try dsimp [gfn]; rw [{h_rec_nm} {idx_j} (by decide)]; try rw [{h_rec_nm} {idx_j-1} (by decide)]; simp [{init_list_s}])")
                        else:
                            if j == 2:
                                hb_pfs.append(f"(by try dsimp [gfn]; rw [{h_rec_nm} {idx_j - order}]; simp [{init_list_s}])")
                            else:
                                hb_pfs.append(f"(by try dsimp [gfn]; rw [{h_rec_nm} {idx_j - order}, {h_rec_nm} {idx_j - order - 1}]; simp [{init_list_s}])")

                    if lhs_arg == "n":
                        hrec_pf = (
                            f"(fun k => by try dsimp [gfn]; rw [{h_rec_nm} (k + {min_idx + 4}) (by omega)]; exact Nat.add_mod _ _ {mod_m})"
                            if mod_m
                            else f"(fun k => by try dsimp [gfn]; exact {h_rec_nm} (k + {min_idx + 4}) (by omega))"
                        )
                    else:
                        hrec_pf = (
                            f"(fun k => by try dsimp [gfn]; rw [{h_rec_nm} (k + {min_idx + 4 - order})]; exact Nat.add_mod _ _ {mod_m})"
                            if mod_m
                            else f"(fun k => by try dsimp [gfn]; exact {h_rec_nm} (k + {min_idx + 4 - order}))"
                        )

                    s_tup_ty = f"{cod_ty} × {cod_ty} × {cod_ty} × {cod_ty}"
                    step_tup = lean_step.replace("s0", "st.1").replace("s1", "st.2.1").replace("s2", "st.2.2.1").replace("s3", "st.2.2.2")
                    init_tup = f"(({', '.join(f'({v})' if v < 0 else str(v) for v in v_init)}) : {s_tup_ty})"
                    iso_rec = f"""let iter : Nat → {s_tup_ty} → {cod_ty} := fun n s => (Nat.rec (motive := fun _ => {s_tup_ty}) s (fun _ st => (st.2.1, st.2.2.1, st.2.2.2, {step_tup})) n).1
let gfn : Nat → {cod_ty} := {g_expr}
have hb0 : gfn 0 = {v_init[0]} := {hb_pfs[0]}
have hb1 : gfn 1 = {v_init[1]} := {hb_pfs[1]}
have hb2 : gfn 2 = {v_init[2]} := {hb_pfs[2]}
have hb3 : gfn 3 = {v_init[3]} := {hb_pfs[3]}
have hrec : ∀ k, gfn (k + 4) = (fun s0 s1 s2 s3 => {lean_step}) (gfn k) (gfn (k + 1)) (gfn (k + 2)) (gfn (k + 3)) := {hrec_pf}
have hsh : ∀ n k, (Nat.rec (motive := fun _ => {s_tup_ty}) (gfn k, gfn (k + 1), gfn (k + 2), gfn (k + 3)) (fun _ st => (st.2.1, st.2.2.1, st.2.2.2, {step_tup})) n) = (gfn (k + n), gfn (k + n + 1), gfn (k + n + 2), gfn (k + n + 3)) := by
  intro n; induction n with
  | zero => intro k; simp only [Nat.add_zero]; rfl
  | succ n ih =>
    intro k; dsimp only; rw [ih k]
    have e1 : k + n + 1 = k + (n + 1) := by omega
    have e2 : k + n + 2 = k + (n + 1) + 1 := by omega
    have e3 : k + n + 3 = k + (n + 1) + 2 := by omega
    have e4 : k + (n + 1) + 3 = (k + n) + 4 := by omega
    rw [e1, e2, e3, e4, hrec (k + n)]
have heq : ∀ m, gfn m = iter m {init_tup} := fun m => by
  have hs := congrArg Prod.fst (hsh m 0); dsimp [iter] at hs ⊢; rw [Nat.zero_add, hb0, hb1, hb2, hb3] at hs; exact hs.symm
have hp0 : iter {period} {init_tup} = {v_init[0]} := rfl
have hp1 : iter ({period} + 1) {init_tup} = {v_init[1]} := rfl
have hp2 : iter ({period} + 2) {init_tup} = {v_init[2]} := rfl
have hp3 : iter ({period} + 3) {init_tup} = {v_init[3]} := rfl
have hper : ∀ k, gfn (k + {period}) = gfn k ∧ gfn (k + 1 + {period}) = gfn (k + 1) ∧ gfn (k + 2 + {period}) = gfn (k + 2) ∧ gfn (k + 3 + {period}) = gfn (k + 3) := by
  intro k; induction k with
  | zero =>
    have e1 : 1 + {period} = {period} + 1 := Nat.add_comm 1 {period}
    have e2 : 2 + {period} = {period} + 2 := Nat.add_comm 2 {period}
    have e3 : 3 + {period} = {period} + 3 := Nat.add_comm 3 {period}
    rw [Nat.zero_add, e1, e2, e3]
    exact ⟨(heq {period}).trans (hp0.trans hb0.symm), (heq ({period} + 1)).trans (hp1.trans hb1.symm), (heq ({period} + 2)).trans (hp2.trans hb2.symm), (heq ({period} + 3)).trans (hp3.trans hb3.symm)⟩
  | succ k ih =>
    rcases ih with ⟨i0, i1, i2, i3⟩
    have s2 : k + 1 + 1 + {period} = k + 2 + {period} := by omega
    have s3 : k + 1 + 2 + {period} = k + 3 + {period} := by omega
    have s4 : k + 1 + 3 + {period} = (k + {period}) + 4 := by omega
    have s5 : k + {period} + 1 = k + 1 + {period} := by omega
    have s6 : k + {period} + 2 = k + 2 + {period} := by omega
    have s7 : k + {period} + 3 = k + 3 + {period} := by omega
    refine ⟨i1, s2 ▸ i2, s3 ▸ i3, ?_⟩
    rw [s4, hrec (k + {period}), s5, s6, s7, i0, i1, i2, i3, ← hrec k]
have hmul : ∀ q r, gfn (r + {period} * q) = gfn r := by
  intro q; induction q with
  | zero => intro r; simp
  | succ q ih => intro r; have he : r + {period} * (q + 1) = (r + {period} * q) + {period} := by grind; rw [he, (hper (r + {period} * q)).1, ih r]
have hmod : ∀ n, gfn n = iter (n % {period}) {init_tup} := fun n => by
  have hd := Nat.mod_add_div n {period}
  conv => lhs; rw [← hd]
  rw [hmul (n / {period}) (n % {period}), heq (n % {period})]"""

                    conc_args = [int(a) for a in re.findall(rf"\b{re.escape(fn)}\s+(\d+)\b", goal_s)]
                    sym_args = re.findall(rf"\b{re.escape(fn)}\s+([a-zA-Z_][a-zA-Z0-9_']*)\b", goal_s)
                    if conc_args:
                        insts = "\n".join(f"have hv_{idx} := hmod {ca - min_idx}" for idx, ca in enumerate(conc_args))
                        hvs = " ".join(f"hv_{idx}" for idx in range(len(conc_args)))
                        close_tail = f"{insts}\ndsimp [gfn, iter] at {hvs}\nsimp only [Nat.even_iff, Nat.odd_iff] at *\nomega"
                    elif sym_args:
                        insts = "\n".join(f"have hv_{idx} := hmod {sa}" for idx, sa in enumerate(sym_args))
                        hvs = " ".join(f"hv_{idx}" for idx in range(len(sym_args)))
                        mod_hyps = [b_nm for b_nm, b_ty in binders if "[MOD" in b_ty]
                        rw_mods = "; ".join(f"try rw [Nat.modEq_iff.mp {mh}] at *" for mh in mod_hyps)
                        close_tail = f"{insts}\n{rw_mods}\ndsimp [gfn, iter] at {hvs}\nomega"
                    else:
                        close_tail = "dsimp [gfn, iter] at *; omega"
                    cands.append(("isolated_periodic_iterator", iso_rec + "\n" + close_tail))

    return cands


def parse_top_level_blocks(body: str) -> List[str]:
    raw_lines = [l for l in body.splitlines() if l.strip() and not l.strip().startswith("--")]
    if not raw_lines:
        return []
    min_indent = min(len(l) - len(l.lstrip()) for l in raw_lines)
    blocks: List[List[str]] = []
    for l in raw_lines:
        ind = len(l) - len(l.lstrip())
        if ind <= min_indent and blocks:
            blocks.append([l])
        elif not blocks:
            blocks.append([l])
        else:
            blocks[-1].append(l)
    return ["\n".join(b) for b in blocks]


def slice_dead_have_blocks(blocks: List[str]) -> List[str]:
    if len(blocks) <= 2:
        return blocks
    decl_names: List[Optional[str]] = []
    for b in blocks[:-1]:
        m = re.match(r"\s*have\s+([A-Za-z0-9_₀₁₂₃₄₅₆₇₈₉']+)\s*(?::|:=)", b)
        decl_names.append(m.group(1) if m else None)
    needed_text = blocks[-1]
    keep = [False] * (len(blocks) - 1)
    for i in range(len(blocks) - 2, -1, -1):
        nm = decl_names[i]
        if nm is None or re.search(rf"\b{re.escape(nm)}\b", needed_text):
            keep[i] = True
            needed_text += "\n" + blocks[i]
    return [blocks[i] for i in range(len(blocks) - 1) if keep[i]] + [blocks[-1]]


def compress_one_isolated(rec: dict) -> dict:
    sig = rec["sig"]
    body = rec["body"]
    orig_code = sig + "\n" + body
    orig_loc = rec["orig_loc"]
    orig_chars = rec["orig_chars"]
    orig_tree = rec["orig_kernel_tree"]
    orig_dag = rec["orig_kernel_dag"]
    orig_energy = joint_mdl_energy(orig_loc, orig_tree, orig_dag)

    tier1 = [
        ("rfl", "rfl"),
        ("decide", "decide"),
        ("omega", "omega"),
        ("grind", "grind"),
        ("intros_rfl", "intros\nrfl"),
        ("intros_decide", "intros\ndecide"),
        ("intros_omega", "intros\nomega"),
        ("intros_grind", "intros\ngrind"),
        ("simp_omega", "simp_all <;> try omega <;> try grind"),
    ]
    struct_cands = []
    struct_cands.extend(propose_gcd_lcm(sig))
    struct_cands.extend(propose_bounded_exp_witness(sig))
    struct_cands.extend(propose_mod_residue_split(sig))
    struct_cands.extend(propose_induction_and_comb(sig))
    rec_cands = propose_recurrence_isolated(sig, body)

    slice_cands = []
    blocks = parse_top_level_blocks(body)
    if 2 <= len(blocks) <= 80:
        sliced = slice_dead_have_blocks(blocks)
        if len(sliced) < len(blocks):
            slice_cands.append(("dead_have_slice", "\n".join(sliced)))
        golfed = []
        for b in sliced[:-1]:
            m = re.match(r"\s*(have\s+[^:=]+:=\s*by)\b", b)
            if m:
                golfed.append(m.group(1).strip() + " first | omega | grind | simp_all")
            else:
                golfed.append(b)
        golfed.append("first | omega | grind | simp_all | (" + sliced[-1].strip() + ")")
        slice_cands.append(("sliced_subproof_golf", "\n".join(golfed)))
        rng = random.Random(42)
        if len(golfed) >= 3:
            mid = golfed[:-1]
            for t_i in range(4):
                p_keep = 0.25 if t_i < 2 else 0.5
                sub_m = [b for b in mid if rng.random() < p_keep]
                slice_cands.append((f"sim_subset_{t_i}", "\n".join(sub_m + ["first | omega | grind | simp_all"])))

    checked: Dict[str, Tuple[int, int]] = {}
    all_cands_map: Dict[str, str] = {}
    for tg, bd in tier1 + struct_cands + rec_cands + slice_cands:
        all_cands_map[tg] = bd

    if rec_cands:
        checked.update(run_lean_candidates(sig, rec_cands, heartbeats=450000, timeout_sec=25))

    safe_t1 = [c for c in tier1 if c[0] in ("rfl", "decide", "omega", "intros_rfl", "intros_decide", "intros_omega")]
    checked.update(run_lean_candidates(sig, safe_t1 + struct_cands, heartbeats=250000, timeout_sec=18))

    if not rec_cands:
        rem = [c for c in tier1 if c[0] not in ("rfl", "decide", "omega", "intros_rfl", "intros_decide", "intros_omega")]
        # Only run slice_cands if no short <=4 line proof was already found!
        has_short = any(count_code_lines(all_cands_map[t]) <= 3 for t in checked)
        if not has_short:
            rem = rem + slice_cands
        checked.update(run_lean_candidates(sig, rem, heartbeats=120000, timeout_sec=15))

    pool_eval = [("orig", body, orig_code, orig_loc, orig_chars, orig_tree, orig_dag, orig_energy)]
    for tg, (tr, dg) in checked.items():
        c_body = all_cands_map[tg]
        full_c = sig.strip() + "\n" + "\n".join("  " + l for l in c_body.splitlines() if l.strip())
        c_loc = count_code_lines(full_c)
        c_chars = len(full_c)
        c_en = joint_mdl_energy(c_loc, tr, dg)
        pool_eval.append((tg, c_body, full_c, c_loc, c_chars, tr, dg, c_en))

    best_joint = min(pool_eval, key=lambda x: (round(x[7], 6), x[3], x[4]))
    best_loc_only = min(pool_eval, key=lambda x: (x[3], x[4]))

    out = dict(rec)
    out.update({
        "orig_energy": round(orig_energy, 3),
        "iso_strategy": best_joint[0],
        "iso_body": best_joint[1],
        "iso_code": best_joint[2],
        "iso_loc": best_joint[3],
        "iso_chars": best_joint[4],
        "iso_kernel_tree": best_joint[5],
        "iso_kernel_dag": best_joint[6],
        "iso_energy": round(best_joint[7], 3),
        "loc_only_strategy": best_loc_only[0],
        "loc_only_loc": best_loc_only[3],
        "loc_only_kernel_tree": best_loc_only[5],
        "loc_only_kernel_dag": best_loc_only[6],
    })
    return out


def main():
    t0 = time.time()
    corpus = json.loads((WORK_DIR / "corpus_60.json").read_text())
    only_names = set(sys.argv[1:]) if len(sys.argv) > 1 else None
    if only_names:
        corpus = [r for r in corpus if r["name"] in only_names]
    print(f"Running Joint Source + Kernel MDL Isolated `Sim` across {len(corpus)} theorems...")

    results = []
    for idx, rec in enumerate(corpus):
        res = compress_one_isolated(rec)
        results.append(res)
        print(
            f"[{idx+1:2d}/{len(corpus)}] {res['name']:36s} | LoC {res['orig_loc']:4d}->{res['iso_loc']:3d} "
            f"| Tree {res['orig_kernel_tree']:13d}->{res['iso_kernel_tree']:6d} "
            f"| DAG {res['orig_kernel_dag']:5d}->{res['iso_kernel_dag']:4d} [{res['iso_strategy']}]",
            flush=True,
        )

    if not only_names:
        out_path = WORK_DIR / "isolated_60_results.json"
        out_path.write_text(json.dumps(results, indent=2))
        tot_orig_loc = sum(r["orig_loc"] for r in results)
        tot_iso_loc = sum(r["iso_loc"] for r in results)
        tot_orig_tree = sum(r["orig_kernel_tree"] for r in results)
        tot_iso_tree = sum(r["iso_kernel_tree"] for r in results)
        tot_loc_only_tree = sum(r["loc_only_kernel_tree"] for r in results)
        tot_orig_dag = sum(r["orig_kernel_dag"] for r in results)
        tot_iso_dag = sum(r["iso_kernel_dag"] for r in results)
        print(f"\n=== STAGE 1 (ISOLATED JOINT MDL SIM) COMPLETE in {time.time()-t0:.1f}s ===")
        print(f"  LoC:         {tot_orig_loc:,} -> {tot_iso_loc:,} ({tot_orig_loc/tot_iso_loc:.2f}x)")
        print(f"  Kernel Tree: {tot_orig_tree:,} -> {tot_iso_tree:,} ({tot_orig_tree/tot_iso_tree:,.1f}x) [LoC-only tree: {tot_loc_only_tree:,}]")
        print(f"  Kernel DAG:  {tot_orig_dag:,} -> {tot_iso_dag:,} ({tot_orig_dag/tot_iso_dag:.2f}x)")


if __name__ == "__main__":
    main()
