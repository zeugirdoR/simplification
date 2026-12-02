#!/usr/bin/env python3
"""
Read-Only Rosetta Spectrometer (`spectrometer.py`) for Principia Ex Ignorantia.

STRICT SEPARATION OF CONCERNS:
This script has ZERO feedback edge into the Rust `peano_sandbox` engine. It inspects
the anonymous concepts `c0, c1, ...` and Lean `prelude` proofs AFTER the 36 parallel
universes finish evolving, matching their 4x4x4 evaluation tables against known human
arithmetic landmarks AND flagging genuine `[ALIEN COMBINATOR]` discoveries.
"""

import json
import subprocess
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path("/home/crod569/antigravity/simplification/experiments/peano_sandbox")
LEAN_BIN = Path("/home/crod569/antigravity/simplification/.toolchain/lean4/bin/lean")


def build_rosetta_catalog() -> dict:
    """Read-only reference catalog of textbook functions on `{0, 1, 2, 3}^3`."""
    catalog = {}

    def reg(label: str, arity: int, fn):
        sig = []
        for x0 in range(4):
            for x1 in range(4):
                for x2 in range(4):
                    sig.append(int(fn(x0, x1, x2)))
        key = (arity, tuple(sig))
        if key not in catalog:
            catalog[key] = label

    # Arity 1
    reg("pred(x0) = max(0, x0 - 1)", 1, lambda x0, x1, x2: max(0, x0 - 1))
    reg("double(x0) = 2*x0", 1, lambda x0, x1, x2: 2 * x0)
    reg("[NATIVE] triple(x0) = 3*x0", 1, lambda x0, x1, x2: 3 * x0)
    reg("2*x0 + 1", 1, lambda x0, x1, x2: 2 * x0 + 1)
    reg("[NATIVE] 3*x0 + 2", 1, lambda x0, x1, x2: 3 * x0 + 2)
    reg("square(x0) = x0^2", 1, lambda x0, x1, x2: x0 * x0)
    reg("[NATIVE] oblong(x0) = x0*(x0+1)", 1, lambda x0, x1, x2: x0 * (x0 + 1))
    reg("triangular(x0) = x0*(x0+1)//2", 1, lambda x0, x1, x2: x0 * (x0 + 1) // 2)
    reg("pow2(x0) = 2^x0", 1, lambda x0, x1, x2: 2 ** x0)
    reg("[NATIVE] exp_lin(x0) = x0 * 2^x0", 1, lambda x0, x1, x2: x0 * (2 ** x0))

    # Arity 2
    reg("add(x0, x1) = x0 + x1", 2, lambda x0, x1, x2: x0 + x1)
    reg("succ_add(x0, x1) = x0 + x1 + 1", 2, lambda x0, x1, x2: x0 + x1 + 1)
    reg("mul(x0, x1) = x0 * x1", 2, lambda x0, x1, x2: x0 * x1)
    reg("[NATIVE] mul_succ(x0, x1) = x0*(x1 + 1)", 2, lambda x0, x1, x2: x0 * (x1 + 1))
    reg("[NATIVE] sq_acc(x0, x1) = x0 + x1^2", 2, lambda x0, x1, x2: x0 + x1 * x1)
    reg("[NATIVE] bitshift(x0, x1) = x0 * 2^x1", 2, lambda x0, x1, x2: x0 * (2 ** x1))
    reg("linear_2x_plus_y(x0, x1) = x0 + 2*x1", 2, lambda x0, x1, x2: x0 + 2 * x1)
    reg("linear_2x_plus_y_rev(x0, x1) = 2*x0 + x1", 2, lambda x0, x1, x2: 2 * x0 + x1)
    reg("affine_tri(x0, x1) = x0 + x1*(x1+1)//2", 2, lambda x0, x1, x2: x0 + x1 * (x1 + 1) // 2)
    reg("affine_tri_rev(x0, x1) = x1 + x0*(x0+1)//2", 2, lambda x0, x1, x2: x1 + x0 * (x0 + 1) // 2)
    reg("monus(x0, x1) = max(0, x0 - x1)", 2, lambda x0, x1, x2: max(0, x0 - x1))
    reg("pow(x0, x1) = x0 ^ x1", 2, lambda x0, x1, x2: x0 ** x1)

    # Arity 3
    reg("fma(x0, x1, x2) = x0*x1 + x2", 3, lambda x0, x1, x2: x0 * x1 + x2)
    reg("fma_perm1(x0, x1, x2) = x0*x2 + x1", 3, lambda x0, x1, x2: x0 * x2 + x1)
    reg("fma_perm2(x0, x1, x2) = x1*x2 + x0", 3, lambda x0, x1, x2: x1 * x2 + x0)
    reg("add3(x0, x1, x2) = x0 + x1 + x2", 3, lambda x0, x1, x2: x0 + x1 + x2)

    return catalog


def main() -> None:
    res_path = ROOT / "results.json"
    lean_path = ROOT / "checkpoints" / "multiverse_vacuum.lean"

    data = json.loads(res_path.read_text())
    catalog = build_rosetta_catalog()

    # 1. Verify standalone `prelude` Lean 4.36.0 file in C++ kernel (`0` sorry, `0` axioms!)
    lean_text = lean_path.read_text()
    assert lean_text.startswith("prelude\n"), "Must start with bare `prelude`!"
    for forbidden in ("sorry", "admit", "axiom ", "import "):
        assert forbidden not in lean_text, f"Forbidden token `{forbidden}` found in {lean_path}!"

    t0 = time.perf_counter()
    proc = subprocess.run(
        [str(LEAN_BIN), str(lean_path)],
        capture_output=True,
        text=True,
        timeout=30,
    )
    lean_sec = time.perf_counter() - t0
    if proc.returncode != 0:
        print("LEAN C++ KERNEL ERROR:\n", proc.stdout, proc.stderr, file=sys.stderr)
        sys.exit(1)
    assert "does not depend on any axioms" in proc.stdout, (
        f"Expected zero-axiom confirmation from Lean kernel, got: {proc.stdout!r}"
    )

    print(f"=== [LEAN 4.36.0 PRELUDE C++ KERNEL] VERIFIED {data['total_lean_kernel_declarations']} "
          f"DECLARATIONS IN {lean_sec:.3f}s (0 imports, 0 tactics, 0 axioms!) ===")
    print(f"Kernel stdout: {proc.stdout.strip()}\n")

    # 2. Rosetta Spectrometer decoding of anonymous candidate concepts
    c_labels = {}
    print("=== [ROSETTA SPECTROMETER] Decoding Anonymous Blind Candidate Concepts ===")
    for cc in data["candidate_concepts"]:
        cid = cc["concept_id"]
        arity = cc["arity"]
        sig = tuple(cc["grid_4x4x4"])
        label = catalog.get((arity, sig))
        if label is None:
            # Sample small values to show what this alien combinator computes!
            samples = []
            if arity == 1:
                samples = [f"f({x})={sig[x*16]}" for x in range(4)]
            elif arity == 2:
                samples = [f"f({x},{y})={sig[x*16 + y*4]}" for x, y in [(1,1),(2,3),(3,2)]]
            else:
                samples = [f"f({x},{y},{z})={sig[x*16 + y*4 + z]}" for x, y, z in [(1,2,3),(2,3,1),(3,2,1)]]
            label = f"[ALIEN COMBINATOR] ({', '.join(samples)})"
        c_labels[cid] = label
        print(f"  c{cid:<2} (arity={arity}, dag={cc['dag_nodes']:>2}) -> {label:<46} | {cc['lean_expr']}")

    # 3. Cross-Universe Survival Probabilities P_univ(concept)
    universes = data["universes"]
    n_u = len(universes)
    counts = Counter()
    by_nu = defaultdict(list)
    by_lam = defaultdict(list)
    by_prior = defaultdict(list)

    for u in universes:
        for cid in u["invented_concept_ids"]:
            counts[cid] += 1
        by_nu[u["nu"]].append(u)
        by_lam[u["lambda_data"]].append(u)
        by_prior[u["prior"]].append(u)

    print(f"\n=== [EMPIRICAL PHILOSOPHY OF MATH] Concept Survival Across {n_u} Parallel Universes ===")
    for cid, cnt in counts.most_common():
        print(f"  P_univ = {cnt:>2}/{n_u} ({100.0*cnt/n_u:5.1f}%) : c{cid:<2} -> {c_labels[cid]}")

    print("\n=== [ROBBINS-MONRO (1951) + TOI DROPLET THERMODYNAMICS BY NU] ===")
    for nu_val in sorted(by_nu.keys()):
        us = by_nu[nu_val]
        pre_s = sum(u["pre_robbins_swap_rate"] for u in us) / len(us)
        post_s = sum(u["post_robbins_swap_rate"] for u in us) / len(us)
        drop_f = sum(u["droplet_active_fraction"] for u in us) / len(us)
        mean_e = sum(u["final_energy_bits"] for u in us) / len(us)
        print(f"  nu = {nu_val:4.2f} | Droplet Alive = {100*drop_f:5.1f}% | "
              f"Swap Rate: Pre-Robbins {100*pre_s:5.1f}% -> Post-Robbins {100*post_s:5.1f}% (target 30%) | "
              f"Mean E = {mean_e:7.2f} bits")

    print("\n=== [OCKHAM vs. RISSANEN vs. BOURBAKI BY LAMBDA_DATA] ===")
    for lam_val in sorted(by_lam.keys()):
        us = by_lam[lam_val]
        avg_c = sum(len(u["invented_concept_ids"]) for u in us) / len(us)
        avg_l = sum(len(u["invented_lemmas"]) for u in us) / len(us)
        avg_comp = sum(u["compressed_theorems"] for u in us) / len(us)
        avg_rho = sum(u["marginal_yield_rho"] for u in us) / len(us)
        sigs = Counter(u["stopping_signal"] for u in us)
        print(f"  lambda = {lam_val:4.2f} | Avg Concepts = {avg_c:4.2f} | Avg Lemmas = {avg_l:4.2f} | "
              f"Compressed Thms = {avg_comp:4.1f}/{data['phenomena_count']} | Mean Yield rho = {avg_rho:5.2f} | "
              f"Signals = {dict(sigs)}")

    print("\n=== [FLAT RISSANEN vs. BINARY COGNITIVE BIAS (3-ary FMA Competition!)] ===")
    for pr_name in ["FlatRissanen", "BinaryBias"]:
        us = by_prior[pr_name]
        arity3_hits = sum(
            1 for u in us
            if any(data["candidate_concepts"][cid]["arity"] == 3 for cid in u["invented_concept_ids"])
        )
        c_summary = Counter(c_labels[cid].split(" = ")[0] for u in us for cid in u["invented_concept_ids"])
        print(f"  Prior = {pr_name:<13} | Universes inventing 3-ary operator: {arity3_hits:>2}/{len(us)} "
              f"| Top ideas: {dict(c_summary.most_common(5))}")

    report = {
        "lean_prelude_verified": True,
        "lean_kernel_check_seconds": round(lean_sec, 4),
        "zero_axioms_stdout": proc.stdout.strip(),
        "rosetta_labels": {f"c{k}": v for k, v in c_labels.items()},
        "survival_counts": {f"c{k}": cnt for k, cnt in counts.most_common()},
    }
    (ROOT / "rosetta_report.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
