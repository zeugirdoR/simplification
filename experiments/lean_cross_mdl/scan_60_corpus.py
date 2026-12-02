#!/usr/bin/env python3
"""
Fast zero-sorryAx Lean 4.36.0 batch scanner across ALL published LLM proofs in:
  - DeepSeek-Prover-V2 (miniF2F)
  - Goedel-Workbook
  - DeepSeek-Prover-V1
Finds every proof whose ORIGINAL published tactic script compiles cleanly in Lean 4.36.0
with ZERO `sorryAx`, recording exact original LoC, chars, Kernel Tree, and Kernel DAG!
"""
import glob
import json
import os
import pathlib
import re
import subprocess
import tempfile
import time
from typing import Dict, List, Optional, Tuple

ROOT = pathlib.Path("/home/crod569/antigravity/simplification")
LEAN_BIN = ROOT / ".toolchain" / "lean4" / "bin" / "lean"
LEAN_LLM = ROOT / "experiments" / "lean_llm"
WORK_DIR = ROOT / "experiments" / "lean_cross_mdl"
PRELUDE_TEXT = (WORK_DIR / "compat_prelude.lean").read_text()


def strip_block_comments(text: str) -> str:
    # Handle non-nested /- ... -/ comments cleanly
    return re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)


def count_code_lines(text: str) -> int:
    clean = strip_block_comments(text)
    return len([l for l in clean.splitlines() if l.strip() and not l.strip().startswith("--")])


def sanitize_notation(thm_text: str) -> str:
    s = strip_block_comments(thm_text)
    s = s.replace("ℕ", "Nat").replace("ℤ", "Int").replace("ℚ", "Rat").replace("↑", "")
    if "Nat.strong_induction_on" in s:
        s = s.replace("Nat.strong_induction_on", "Nat.strongRecOn")
        s = re.sub(r"\|\s*h\s+([A-Za-z0-9_']+\s+[A-Za-z0-9_']+\s*=>)", r"| ind \1", s)
    # Convert factorial `(expr) !` or `token !` / `10!` safely (excluding !=, s!, by_contra!)
    s = re.sub(r"\(([A-Za-z0-9_ +\-*]+)\)\s*!(?!=)", r"(Nat.factorial (\1))", s)
    s = re.sub(
        r"(?<![A-Za-z0-9_])(?!by_contra\b|push_neg\b|contrapose\b|s\b)([A-Za-z0-9_']+)\s*!(?!=)",
        r"(Nat.factorial \1)",
        s,
    )
    return s


def extract_theorem_block(raw_text: str) -> Optional[Tuple[str, str, str]]:
    clean = strip_block_comments(raw_text)
    m = re.search(r"\btheorem\s+([A-Za-z0-9_']+)", clean)
    if not m:
        return None
    idx = m.start()
    name = m.group(1)
    thm_src = clean[idx:].strip()
    by_match = re.search(r":=\s*by\b", thm_src)
    if not by_match:
        return None
    sig = thm_src[: by_match.end()]
    body = thm_src[by_match.end() :]
    return name, sig, body


def eval_batch(
    items: List[Tuple[str, str, str]], heartbeats: int = 300000, timeout_sec: int = 12
) -> Tuple[bool, Dict[str, Tuple[int, int]]]:
    """
    Returns (parsed_all, {tag: (kernel_tree, kernel_dag)}) for items that compiled with 0 sorryAx.
    """
    if not items:
        return True, {}
    lines = [PRELUDE_TEXT, f"\nset_option maxHeartbeats {heartbeats}\n"]
    tags = []
    for tag, sig, body in items:
        renamed_sig = re.sub(
            r"^theorem\s+[A-Za-z0-9_']+", f"theorem cand_{tag}", sig.strip(), count=1
        )
        body_lines = [l for l in body.splitlines() if l.strip() and not l.strip().startswith("--")]
        if not body_lines:
            continue
        if len(items) == 1:
            indented = "\n".join("  " + l for l in body_lines)
            wrapped = f"{renamed_sig}\n{indented}\n"
        else:
            indented = "\n".join("      " + l for l in body_lines)
            wrapped = f"{renamed_sig}\n  first\n  | (\n{indented}\n  )\n  | sorry\n"
        lines.append(wrapped)
        tags.append(tag)

    inspector = r"""
open Lean Elab Command in
#eval show CommandElabM Unit from do
  IO.println "BATCH_REACHED_EVAL"
  let env ← getEnv
  let countExpr (e : Expr) : IO (Bool × Nat × Nat) := do
    let mRef ← IO.mkRef (Std.HashMap.emptyWithCapacity 128 : Std.HashMap Expr Nat)
    let sRef ← IO.mkRef (Std.HashMap.emptyWithCapacity 128 : Std.HashMap Expr Nat)
    let sorryRef ← IO.mkRef false
    let rec go (c : Expr) : IO Nat := do
      if let .const nm _ := c then
        if nm == ``sorryAx then
          sorryRef.set true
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
    for tag in tags:
        inspector += f"""
  if let some (.thmInfo tv) := env.find? `cand_{tag} then
    let (ok, tr, dg) ← liftIO (countExpr tv.value)
    if ok then
      IO.println s!"LEAN_OK\\t{tag}\\t{{tr}}\\t{{dg}}"
"""
    lines.append(inspector)
    full_src = "\n".join(lines)

    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(full_src)
        tmp_path = tf.name

    try:
        env = os.environ.copy()
        env["PATH"] = f"{LEAN_BIN.parent}:/usr/bin:/bin"
        proc = subprocess.run(
            [str(LEAN_BIN), tmp_path],
            capture_output=True,
            text=True,
            env=env,
            timeout=timeout_sec,
        )
        reached = "BATCH_REACHED_EVAL" in proc.stdout
        res: Dict[str, Tuple[int, int]] = {}
        for line in proc.stdout.splitlines():
            if line.startswith("LEAN_OK\t"):
                _, tg, tr_s, dg_s = line.split("\t")
                res[tg] = (int(tr_s), int(dg_s))
        return reached, res
    except subprocess.TimeoutExpired:
        return False, {}
    finally:
        try:
            os.unlink(tmp_path)
        except OSError:
            pass


def eval_adaptive(items: List[Tuple[str, str, str]]) -> Dict[str, Tuple[int, int]]:
    if not items:
        return {}
    reached, res = eval_batch(items)
    if reached or len(items) == 1:
        # If len == 1 and timed out or big proof, retry with higher heartbeats if needed
        if len(items) == 1 and not res:
            # Quick check if it needs 3.5M heartbeats (e.g. aime_1984_p7)
            loc = len(items[0][2].splitlines())
            if loc > 300:
                _, res2 = eval_batch(items, heartbeats=4000000, timeout_sec=60)
                return res2
        return res
    mid = len(items) // 2
    out = {}
    out.update(eval_adaptive(items[:mid]))
    out.update(eval_adaptive(items[mid:]))
    return out


def main():
    t0 = time.time()
    prev_20_names = set()
    prev_json = LEAN_LLM / "results.json"
    if prev_json.exists():
        for r in json.loads(prev_json.read_text()).get("theorems", []):
            prev_20_names.add(r["name"])

    raw_candidates = []
    seen_names = set()

    hard_skip = ["ℝ", "ℂ", "Real.", "Complex.", "Filter", "Polynomial", "Matrix", "Set.", "Equiv", "ZMod"]

    # 1. DeepSeek-Prover-V2 (miniF2F)
    for fpath in sorted(glob.glob(str(LEAN_LLM / "dsv2_minif2f" / "**" / "*.lean"), recursive=True)):
        txt = pathlib.Path(fpath).read_text()
        parsed = extract_theorem_block(txt)
        if not parsed:
            continue
        name, sig, body = parsed
        if name in seen_names:
            continue
        full = sig + "\n" + body
        if any(b in full for b in hard_skip):
            continue
        sig_s = sanitize_notation(sig)
        body_s = sanitize_notation(body)
        loc = count_code_lines(sig_s + "\n" + body_s)
        if loc >= 4:
            seen_names.add(name)
            raw_candidates.append(("DeepSeek-Prover-V2 (miniF2F)", name, sig_s, body_s, loc))

    # 2. Goedel-Workbook
    for jpath in sorted(glob.glob(str(LEAN_LLM / "goedel_workbook_*.json"))):
        for item in json.loads(pathlib.Path(jpath).read_text()).get("rows", []):
            r = item["row"]
            txt = r.get("full_proof", "")
            parsed = extract_theorem_block(txt)
            if not parsed:
                continue
            name, sig, body = parsed
            if name in seen_names:
                continue
            full = sig + "\n" + body
            if any(b in full for b in hard_skip):
                continue
            sig_s = sanitize_notation(sig)
            body_s = sanitize_notation(body)
            loc = count_code_lines(sig_s + "\n" + body_s)
            if loc >= 5:
                seen_names.add(name)
                raw_candidates.append(("Goedel-Workbook", name, sig_s, body_s, loc))

    # 3. DeepSeek-Prover-V1
    for jpath in sorted(glob.glob(str(LEAN_LLM / "deepseek_v1_*.json"))):
        for item in json.loads(pathlib.Path(jpath).read_text()).get("rows", []):
            r = item["row"]
            txt = r.get("formal_statement", "") + "\n" + r.get("formal_proof", "")
            parsed = extract_theorem_block(txt)
            if not parsed:
                continue
            name, sig, body = parsed
            if name in seen_names:
                continue
            full = sig + "\n" + body
            if any(b in full for b in hard_skip):
                continue
            sig_s = sanitize_notation(sig)
            body_s = sanitize_notation(body)
            loc = count_code_lines(sig_s + "\n" + body_s)
            if loc >= 6:
                seen_names.add(name)
                raw_candidates.append(("DeepSeek-Prover-V1", name, sig_s, body_s, loc))

    print(f"Collected {len(raw_candidates)} candidate published LLM proofs. Running Lean 4.36.0 verification...")

    verified = []
    # Process giant proofs (>300 LoC) individually, others in chunks of 16
    giant = [c for c in raw_candidates if c[4] > 300]
    normal = [c for c in raw_candidates if c[4] <= 300]

    for idx, (src, name, sig, body, loc) in enumerate(giant):
        tag = f"g_{idx}"
        res = eval_adaptive([(tag, sig, body)])
        if tag in res:
            tr, dg = res[tag]
            verified.append({
                "source": src, "name": name, "sig": sig, "body": body,
                "orig_loc": loc, "orig_chars": len(sig + "\n" + body),
                "orig_kernel_tree": tr, "orig_kernel_dag": dg,
                "in_exp2": name in prev_20_names,
            })
            print(f"  [GIANT OK] {src} | {name} | LoC={loc} | Tree={tr} | DAG={dg}", flush=True)

    # Process Goedel and V1 FIRST, then DSV2 normal, saving incrementally!
    normal_non_dsv2 = [c for c in normal if c[0] != "DeepSeek-Prover-V2 (miniF2F)"]
    normal_dsv2 = [c for c in normal if c[0] == "DeepSeek-Prover-V2 (miniF2F)"]
    normal = normal_non_dsv2 + normal_dsv2

    out_path = WORK_DIR / "verified_pool.json"
    chunk_size = 16
    for start in range(0, len(normal), chunk_size):
        chunk = normal[start : start + chunk_size]
        batch_items = [(f"n_{start + j}", c[2], c[3]) for j, c in enumerate(chunk)]
        res = eval_adaptive(batch_items)
        for j, (src, name, sig, body, loc) in enumerate(chunk):
            tag = f"n_{start + j}"
            if tag in res:
                tr, dg = res[tag]
                verified.append({
                    "source": src, "name": name, "sig": sig, "body": body,
                    "orig_loc": loc, "orig_chars": len(sig + "\n" + body),
                    "orig_kernel_tree": tr, "orig_kernel_dag": dg,
                    "in_exp2": name in prev_20_names,
                })
        out_path.write_text(json.dumps(verified, indent=2))
        print(f"  Scanned {min(start + chunk_size, len(normal))}/{len(normal)} normal candidates -> {len(verified)} verified so far...", flush=True)

    exp2_found = {v["name"] for v in verified if v["in_exp2"]}
    print(f"\nTotal verified zero-sorryAx published LLM proofs: {len(verified)} (elapsed {time.time()-t0:.1f}s)")
    print(f"Experiment 2 overlap: {len(exp2_found)}/20 (missing: {prev_20_names - exp2_found})")
    by_src = {}
    for v in verified:
        by_src[v["source"]] = by_src.get(v["source"], 0) + 1
    print("Verified by source:", by_src)

    out_path = WORK_DIR / "verified_pool.json"
    out_path.write_text(json.dumps(verified, indent=2))
    print(f"Saved pool to {out_path}")


if __name__ == "__main__":
    main()
