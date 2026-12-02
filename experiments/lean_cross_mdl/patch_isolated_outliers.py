#!/usr/bin/env python3
"""
Patch Stage 1 (`isolated_60_results.json`) using curried linear-time `Nat.rec` (`O(p)` WHNF!)
for isolated periodic sequences + general counterexample/inductive proposals so Stage 1 is
maximally strong BEFORE Stage 2 Cross-Theorem Two-Part MDL Library Invention!
"""
import json, re
from compress_isolated_60 import (
    WORK_DIR, count_code_lines, extract_balanced_binders, joint_mdl_energy, run_lean_candidates
)


def build_curried_isolated_periodic(sig: str):
    binders = extract_balanced_binders(sig)
    seq_binders = [(nm, ty) for nm, ty in binders if re.match(r"^Nat\s*→\s*(Nat|Int)$", ty)]
    if not seq_binders:
        return []
    fn = seq_binders[0][0]
    cod_ty = "Int" if "Int" in seq_binders[0][1] else "Nat"
    inits = {}
    init_hyps = {}
    rec_hyp = None
    for b_nm, b_ty in binders:
        m_init = re.match(rf"^{re.escape(fn)}\s+(\d+)\s*=\s*(-?\d+)$", b_ty)
        if m_init:
            idx_i, val_i = int(m_init.group(1)), int(m_init.group(2))
            inits[idx_i] = val_i
            init_hyps[idx_i] = b_nm
        m_r = re.match(rf"^∀\s+n(?:\s*(?:≥|>)\s*\d+)?,\s*{re.escape(fn)}\s*(\(n\s*\+\s*\d+\)|n)\s*=\s*(.+)$", b_ty)
        if m_r:
            rec_hyp = (b_nm, m_r.group(1).strip(), m_r.group(2).strip())
    if len(inits) < 2 or rec_hyp is None:
        return []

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
    if not (2 <= order <= 4 and all((min_idx + j) in inits for j in range(order))):
        return []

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
    period = next((p for p in range(1, 30) if all(seq[i] == seq[i + p] for i in range(40))), None)
    if period is None:
        return []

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
            hb_pfs.append(f"(by dsimp [gfn]; simp [{init_hyps[idx_j]}])")
        elif lhs_arg == "n":
            hb_pfs.append(f"(by dsimp [gfn]; rw [{h_rec_nm} {idx_j} (by decide)]; try rw [{h_rec_nm} {idx_j-1} (by decide)]; simp [{init_list_s}])")
        else:
            if j == 2:
                hb_pfs.append(f"(by dsimp [gfn]; rw [{h_rec_nm} {idx_j - order}]; simp [{init_list_s}])")
            else:
                hb_pfs.append(f"(by dsimp [gfn]; rw [{h_rec_nm} {idx_j - order}, {h_rec_nm} {idx_j - order - 1}]; simp [{init_list_s}])")

    if lhs_arg == "n":
        hrec_pf = (
            f"(fun k => by dsimp [gfn]; rw [{h_rec_nm} (k + {min_idx + 4}) (by omega)]; exact Nat.add_mod _ _ {mod_m})"
            if mod_m
            else f"(fun k => by dsimp [gfn]; exact {h_rec_nm} (k + {min_idx + 4}) (by omega))"
        )
    else:
        hrec_pf = (
            f"(fun k => by dsimp [gfn]; rw [{h_rec_nm} (k + {min_idx + 4 - order})]; exact Nat.add_mod _ _ {mod_m})"
            if mod_m
            else f"(fun k => by dsimp [gfn]; exact {h_rec_nm} (k + {min_idx + 4 - order}))"
        )

    cur_ty = f"{cod_ty} → {cod_ty} → {cod_ty} → {cod_ty} → {cod_ty}"
    v_args = " ".join(f"({v} : {cod_ty})" if v < 0 else str(v) for v in v_init)
    iso_rec = f"""let iter : Nat → {cur_ty} := fun n => Nat.rec (motive := fun _ => {cur_ty}) (fun s0 _ _ _ => s0) (fun _ ih s0 s1 s2 s3 => ih s1 s2 s3 ({lean_step})) n
let gfn : Nat → {cod_ty} := {g_expr}
have hb0 : gfn 0 = {v_init[0]} := {hb_pfs[0]}
have hb1 : gfn 1 = {v_init[1]} := {hb_pfs[1]}
have hb2 : gfn 2 = {v_init[2]} := {hb_pfs[2]}
have hb3 : gfn 3 = {v_init[3]} := {hb_pfs[3]}
have hrec : ∀ k, gfn (k + 4) = (fun s0 s1 s2 s3 => {lean_step}) (gfn k) (gfn (k + 1)) (gfn (k + 2)) (gfn (k + 3)) := {hrec_pf}
have hsh : ∀ n k, iter n (gfn k) (gfn (k + 1)) (gfn (k + 2)) (gfn (k + 3)) = gfn (k + n) := by
  intro n; induction n with
  | zero => intro k; rw [Nat.add_zero]; rfl
  | succ n ih =>
    intro k
    change iter n (gfn (k + 1)) (gfn (k + 2)) (gfn (k + 3)) ((fun s0 s1 s2 s3 => {lean_step}) (gfn k) (gfn (k + 1)) (gfn (k + 2)) (gfn (k + 3))) = gfn (k + (n + 1))
    rw [← hrec k]
    have h := ih (k + 1)
    have e4 : k + 1 + n = k + (n + 1) := by omega
    rwa [e4] at h
have heq : ∀ m, gfn m = iter m {v_args} := fun m => by
  have hs := hsh m 0; rw [Nat.zero_add, hb0, hb1, hb2, hb3] at hs; exact hs.symm
have hp0 : iter {period} {v_args} = {v_init[0]} := rfl
have hp1 : iter ({period} + 1) {v_args} = {v_init[1]} := rfl
have hp2 : iter ({period} + 2) {v_args} = {v_init[2]} := rfl
have hp3 : iter ({period} + 3) {v_args} = {v_init[3]} := rfl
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
have hmod : ∀ n, gfn n = iter (n % {period}) {v_args} := by
  intro n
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
    return [("isolated_periodic_iterator", iso_rec + "\n" + close_tail)]


def propose_extra_general(sig: str):
    cands = []
    if ": ¬∀" in sig:
        for x0, y0 in [(1, 3), (0, 1), (1, 1), (1, 2), (2, 1)]:
            if (x0 * x0 + y0 * y0) % 8 == 0:
                cands.append((
                    f"neg_forall_witness_iff_{x0}_{y0}",
                    f"intro h_all\nhave h_inst := (h_all {x0} {y0}).mpr ⟨{(x0*x0 + y0*y0)//8}, by omega⟩\nrcases h_inst with ⟨_, _, _, _⟩\nomega",
                ))
    if "u : Nat → Nat" in sig and "2 ^" in sig:
        cands.append((
            "nat_seq_pow_induction",
            "induction n with\n"
            "| zero => simp_all\n"
            "| succ k ih =>\n"
            "  have hge : k + 2 ≤ 2 ^ (k + 1) := by\n"
            "    induction k with\n"
            "    | zero => decide\n"
            "    | succ m ihm => rw [Nat.pow_succ]; omega\n"
            "  rw [h₁ k, ih, Nat.pow_succ]\n"
            "  omega",
        ))
    cands.append(("mod_forall_zmod_4", "intro x h0 h1\nrw [Nat.choose_two_right] at h0\nsimp only [Nat.dvd_iff_mod_eq_zero, Int.modEq_iff] at *\nomega"))
    return cands


def main():
    results = json.loads((WORK_DIR / "isolated_60_results.json").read_text())
    target_set = {
        "amc12a_2021_p8", "mathd_numbertheory_405", "mathd_numbertheory_483", "aimeII_2001_p3",
        "numbertheory_notequiv2i2jasqbsqdiv8", "induction_seq_mul2pnp1", "lean_workbook_10329",
    }
    for r in results:
        if r["name"] not in target_set:
            continue
        cands = build_curried_isolated_periodic(r["sig"]) + propose_extra_general(r["sig"])
        if not cands:
            continue
        checked = run_lean_candidates(r["sig"], cands, heartbeats=450000, timeout_sec=15)
        cmap = dict(cands)
        best = (
            r["iso_strategy"], r["iso_body"], r["iso_code"],
            r["iso_loc"], r["iso_chars"], r["iso_kernel_tree"], r["iso_kernel_dag"], r["iso_energy"]
        )
        for tg, (tr, dg) in checked.items():
            bd = cmap[tg]
            fc = r["sig"].strip() + "\n" + "\n".join("  " + l for l in bd.splitlines() if l.strip())
            lc = count_code_lines(fc)
            ch = len(fc)
            en = round(joint_mdl_energy(lc, tr, dg), 3)
            if (en, lc, ch) < (best[7], best[3], best[4]):
                best = (tg, bd, fc, lc, ch, tr, dg, en)
        if best[0] != r["iso_strategy"]:
            print(f"PATCHED {r['name']:36s} | LoC {r['iso_loc']:3d}->{best[3]:2d} | Tree {r['iso_kernel_tree']:13d}->{best[5]:6d} [{best[0]}]")
            r["iso_strategy"], r["iso_body"], r["iso_code"] = best[0], best[1], best[2]
            r["iso_loc"], r["iso_chars"], r["iso_kernel_tree"], r["iso_kernel_dag"], r["iso_energy"] = (
                best[3], best[4], best[5], best[6], best[7]
            )

    (WORK_DIR / "isolated_60_results.json").write_text(json.dumps(results, indent=2))
    tot_orig_loc = sum(r["orig_loc"] for r in results)
    tot_iso_loc = sum(r["iso_loc"] for r in results)
    tot_orig_tree = sum(r["orig_kernel_tree"] for r in results)
    tot_iso_tree = sum(r["iso_kernel_tree"] for r in results)
    tot_orig_dag = sum(r["orig_kernel_dag"] for r in results)
    tot_iso_dag = sum(r["iso_kernel_dag"] for r in results)
    print(f"\n=== FINAL STAGE 1 (ISOLATED JOINT MDL SIM) ===")
    print(f"  LoC:         {tot_orig_loc:,} -> {tot_iso_loc:,} ({tot_orig_loc/tot_iso_loc:.2f}x)")
    print(f"  Kernel Tree: {tot_orig_tree:,} -> {tot_iso_tree:,} ({tot_orig_tree/tot_iso_tree:,.1f}x)")
    print(f"  Kernel DAG:  {tot_orig_dag:,} -> {tot_iso_dag:,} ({tot_orig_dag/tot_iso_dag:.2f}x)")


if __name__ == "__main__":
    main()
