#!/usr/bin/env python3
"""
Independent Exact-Rational Cross-Verifier (`fractions.Fraction`) for Experiment 4 (`results.json`).

Re-parses every `expr` AND every Two-Part MDL `let_dag` certificate from scratch,
verifies convexity & validity invariants (`0 <= k <= 1/2 <= l <= 1, k + l <= 1`) on every
intermediate node, recomputes exact rational objectives (`theta_exact`), and asserts
zero discrepancy across 100% of reported bounds.
"""

import json
import sys
from fractions import Fraction
from pathlib import Path


def seed_coords(name: str) -> tuple[Fraction, Fraction]:
    if name == "P0":
        return (Fraction(0, 1), Fraction(1, 1))
    if name == "Bourg":
        return (Fraction(13, 84), Fraction(55, 84))
    if name == "Hux":
        return (Fraction(32, 205), Fraction(269, 410))
    if name == "HW":
        return (Fraction(2, 13), Fraction(35, 52))
    if name.startswith("HB_"):
        m = int(name.split("_")[1])
        assert m >= 3, f"Invalid Heath-Brown index m={m}"
        p = Fraction(2, (m - 1) ** 2 * (m + 2))
        q = Fraction(1, 1) - Fraction(3 * m - 2, m * (m - 1) * (m + 2))
        return (p, q)
    raise ValueError(f"Unknown seed identifier: {name!r}")


def check_valid_pair(k: Fraction, l: Fraction, context: str) -> None:
    assert Fraction(0, 1) <= k <= Fraction(1, 2), f"k={k} out of [0, 1/2] in {context}"
    assert Fraction(1, 2) <= l <= Fraction(1, 1), f"l={l} out of [1/2, 1] in {context}"
    assert k + l <= Fraction(1, 1), f"k+l={k+l} > 1 in {context}"


def apply_a(p: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    k, l = p
    den = 2 * k + 2
    res = (k / den, (k + l + 1) / den)
    check_valid_pair(res[0], res[1], "A(...)")
    return res


def apply_b(p: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    k, l = p
    res = (l - Fraction(1, 2), k + Fraction(1, 2))
    check_valid_pair(res[0], res[1], "B(...)")
    return res


def apply_conv(
    t: Fraction, p1: tuple[Fraction, Fraction], p2: tuple[Fraction, Fraction]
) -> tuple[Fraction, Fraction]:
    assert Fraction(0, 1) < t < Fraction(1, 1), f"Conv weight t={t} not in (0, 1)"
    res = ((1 - t) * p1[0] + t * p2[0], (1 - t) * p1[1] + t * p2[1])
    check_valid_pair(res[0], res[1], f"Conv({t}, ...)")
    return res


def split_top_args(s: str) -> list[str]:
    args = []
    depth = 0
    start = 0
    for i, ch in enumerate(s):
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif ch == "," and depth == 0:
            args.append(s[start:i].strip())
            start = i + 1
    args.append(s[start:].strip())
    return args


def eval_expr(expr: str, env: dict[str, tuple[Fraction, Fraction]] | None = None) -> tuple[Fraction, Fraction]:
    expr = expr.strip()
    if env and expr in env:
        return env[expr]
    if expr.startswith("A(") and expr.endswith(")"):
        return apply_a(eval_expr(expr[2:-1], env))
    if expr.startswith("B(") and expr.endswith(")"):
        return apply_b(eval_expr(expr[2:-1], env))
    if expr.startswith("Conv(") and expr.endswith(")"):
        parts = split_top_args(expr[5:-1])
        assert len(parts) == 3, f"Malformed Conv args: {expr}"
        t = Fraction(parts[0])
        p1 = eval_expr(parts[1], env)
        p2 = eval_expr(parts[2], env)
        return apply_conv(t, p1, p2)
    p = seed_coords(expr)
    check_valid_pair(p[0], p[1], expr)
    return p


def eval_let_dag(let_dag: str) -> tuple[Fraction, Fraction]:
    stmts = [st.strip() for st in let_dag.split(";") if st.strip()]
    env: dict[str, tuple[Fraction, Fraction]] = {}
    for st in stmts[:-1]:
        assert st.startswith("let "), f"Expected 'let ' binding, got {st!r}"
        lhs, rhs = st[4:].split("=", 1)
        env[lhs.strip()] = eval_expr(rhs.strip(), env)
    return eval_expr(stmts[-1], env)


def theta_div(k: Fraction, l: Fraction) -> Fraction:
    return (k + l) / (2 * k + 2)


def theta_zeta(k: Fraction, l: Fraction, sigma: Fraction) -> Fraction:
    if l - k >= sigma:
        return (k + l - sigma) / 2
    return k * (1 - sigma) / (1 - l + k)


def frac_str(f: Fraction) -> str:
    return f"{f.numerator}" if f.denominator == 1 else f"{f.numerator}/{f.denominator}"


def verify_cert(cert: dict, obj_fn, label: str) -> None:
    k1, l1 = eval_expr(cert["expr"])
    k2, l2 = eval_let_dag(cert["let_dag"])
    assert (k1, l1) == (k2, l2), f"[{label}] expr vs let_dag mismatch: {(k1,l1)} != {(k2,l2)}"
    assert frac_str(k1) == cert["k_exact"], f"[{label}] k mismatch: {frac_str(k1)} != {cert['k_exact']}"
    assert frac_str(l1) == cert["l_exact"], f"[{label}] l mismatch: {frac_str(l1)} != {cert['l_exact']}"
    th = obj_fn(k1, l1)
    assert frac_str(th) == cert["theta_exact"], (
        f"[{label}] theta mismatch: {frac_str(th)} != {cert['theta_exact']}"
    )
    assert abs(float(th) - cert["theta_f64"]) < 1e-10, (
        f"[{label}] float mismatch: {float(th)} vs {cert['theta_f64']}"
    )


def main() -> None:
    res_path = Path("/home/crod569/antigravity/simplification/experiments/ant_dag/results.json")
    data = json.loads(res_path.read_text())

    verified_count = 0

    # 1. Verify all seed pairs
    for s in data["verified_seeds"]:
        k, l = seed_coords(s["name"])
        check_valid_pair(k, l, s["name"])
        assert frac_str(k) == s["k_exact"]
        assert frac_str(l) == s["l_exact"]
        assert frac_str(k + l) == s["k_plus_l_exact"]
        assert frac_str(theta_div(k, l)) == s["theta_div_exact"]
        assert frac_str(theta_zeta(k, l, Fraction(1, 2))) == s["theta_zeta_half_exact"]
        verified_count += 1

    # 2. Verify Classical Divisor Experiment
    cdiv = data["classical_divisor_experiment"]
    for key in ["greedy_1step_strict", "greedy_1step_plateau", "greedy_2step_lookahead", "depth18_hull_reference"]:
        verify_cert(cdiv[key], theta_div, f"classical_div.{key}")
        verified_count += 1
    for item in cdiv["sim_mdl_pareto_frontier"]:
        verify_cert(item["certificate"], theta_div, f"classical_div.sim[{item['lambda_mdl']}]")
        verified_count += 1

    # 3. Verify Classical Zeta(1/2) Experiment
    cz12 = data["classical_zeta_half_experiment"]
    z12_fn = lambda k, l: theta_zeta(k, l, Fraction(1, 2))
    for key in ["greedy_1step_strict", "greedy_1step_plateau", "greedy_2step_lookahead", "depth18_hull_reference"]:
        verify_cert(cz12[key], z12_fn, f"classical_z12.{key}")
        verified_count += 1
    for item in cz12["sim_mdl_pareto_frontier"]:
        verify_cert(item["certificate"], z12_fn, f"classical_z12.sim[{item['lambda_mdl']}]")
        verified_count += 1

    # 4. Verify Modern Divisor Experiment
    mdiv = data["modern_divisor_experiment"]
    for key in [
        "greedy_from_p0",
        "greedy_from_bourg",
        "sim_heath_brown_only",
        "sim_p0_plus_bourgain",
        "sim_full_modern",
        "modern_hull_reference",
    ]:
        verify_cert(mdiv[key], theta_div, f"modern_div.{key}")
        verified_count += 1

    # 5. Verify Critical-Strip Sweep
    exact_gap_max = Fraction(0, 1)
    shared_dag_certs = 0
    conv_dag_certs = 0
    for row in data["critical_strip_zeta_sweep"]:
        sig = Fraction(row["sigma_exact"])
        z_fn = lambda k, l, s=sig: theta_zeta(k, l, s)
        for key in [
            "classical_greedy",
            "classical_sim_pt",
            "classical_hull_reference",
            "bourgain_sim_compact_mdl",
            "bourgain_sim_exact_mdl",
            "bourgain_hull_reference",
            "modern_pure_ab_no_conv",
            "modern_sim_compact_mdl",
            "modern_sim_exact_mdl",
            "modern_hull_reference",
        ]:
            cert = row[key]
            verify_cert(cert, z_fn, f"strip[{sig}].{key}")
            verified_count += 1
            if cert["shared_subexprs"] > 0:
                shared_dag_certs += 1
            if cert["uses_convex_hull"]:
                conv_dag_certs += 1

        sim_th = Fraction(row["modern_sim_exact_mdl"]["theta_exact"])
        ref_th = Fraction(row["modern_hull_reference"]["theta_exact"])
        gap = abs(sim_th - ref_th)
        if gap > exact_gap_max:
            exact_gap_max = gap

    print(f"ALL {verified_count} CERTIFICATES & SEEDS PASSED EXACT PYTHON FRACTION VERIFICATION!")
    print(f"  - Convex-Hull (`Conv`) certificates verified: {conv_dag_certs}")
    print(f"  - Shared-subexpression (`let v_i = ...`) reconvergent DAGs verified: {shared_dag_certs}")
    print(f"  - Max gap between Sim PT (exact MDL) and Exact Modern Hull across strip: {exact_gap_max} ({float(exact_gap_max):.3e})")


if __name__ == "__main__":
    main()
