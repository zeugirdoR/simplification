#!/usr/bin/env python3
r"""
Out-of-Sample Pure Native Rust Benchmark & 3-Way Ablation in Information Geometry
=================================================================================

Computes Fisher-Rao / Amari-Chentsov differential-geometric curvature invariants
from raw first principles with ZERO intermediate SymPy simplification:
  - Explicit 2x2, 3x3, and 4x4 Cramer-adjugate matrix inverses `g^{ij}`
  - Unsimplified partial derivatives `\partial_k g_{ij}`
  - First-kind and second-kind Christoffel symbols `\Gamma^{(\alpha)l}_{ij}`
  - Raw Riemann curvature tensor `R^{(\alpha)l}_{ijk}`, Ricci tensor, Scalar curvature `R`,
    Ricci quadratic form `Q_Ric`, and Amari-Chentsov skewness norm `||T||^2`.

Evaluates both overall performance and the explicit **3-Way Algorithmic Ablation**:
  - Baseline A: `sympy.simplify()` (20s timeout)
  - Baseline B: Pre-upgrade `Old Pure Sim` (without `poly.rs`)
  - Ablation (1): `SymPy cancel() + factor()` (20s timeout, applied componentwise on `pair`)
  - Ablation (2): **Deterministic `poly.rs` GCD/Sqf Only (`steps=0`, `two_part_mdl=False`)** —
                  zero MCMC proposals, isolating pure rational GCD + Yun square-free factoring
  - Ablation (3): **Full Native Rust `Sim 2.0` (`steps=10000`, `two_part_mdl=True`)** —
                  `poly.rs` + Metropolis-accepted Coupled Parallel Tempering (`_psf`, Horner,
                  Laurent split, radical merge) + Two-Part MDL coordinate invention (ZERO SymPy calls!)

Verifies 100% of outputs across all methods at 8 random parameter points in 50-digit
`mpmath` arbitrary-precision arithmetic (`max_rel_err < 1e-40`).
"""

from __future__ import annotations

import json
import random
import signal
import sys
import time
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Callable, Dict, List, Optional, Sequence, Tuple

import mpmath as mp
import sympy as sp

REPO_ROOT = Path("/home/crod569/antigravity/simplification")
sys.path.insert(0, str(REPO_ROOT / "python"))
from sim_rs import Sim, SimOutput, SimSession  # noqa: E402

OUT_DIR = REPO_ROOT / "experiments" / "infogeo_native"
MP_DPS = 50
mp.mp.dps = MP_DPS

OLD_PURE_SIM_BASELINE: Dict[str, Dict[str, object]] = {
    "A1_gaussian_std_R": {"total_plain_len": 2, "runtime_s": 0.006, "sim_mdl_energy": 2.0},
    "A2_gaussian_natural_R": {"total_plain_len": 2, "runtime_s": 0.010, "sim_mdl_energy": 2.0},
    "A3_gaussian_natural_R_alpha": {"total_plain_len": 12, "runtime_s": 0.014, "sim_mdl_energy": 6.0},
    "A4_inv_gaussian_natural_R": {"total_plain_len": 2, "runtime_s": 0.075, "sim_mdl_energy": 2.0},
    "A5_inv_gaussian_natural_R_alpha": {"total_plain_len": 12, "runtime_s": 0.099, "sim_mdl_energy": 6.0},
    "A6_inv_gaussian_skewness_T2": {"total_plain_len": 22, "runtime_s": 0.025, "sim_mdl_energy": 10.0},
    "B1_bivar_normal_3d_R": {"total_plain_len": 2964, "runtime_s": 0.921, "sim_mdl_energy": 1641.0},
    "B2_bivar_normal_3d_Ricci_form": {"total_plain_len": 9481, "runtime_s": 1.898, "sim_mdl_energy": 5033.0},
    "C1_beta_R": {"total_plain_len": 2550, "runtime_s": 0.266, "sim_mdl_energy": 926.0},
    "C2_beta_skewness_T2": {"total_plain_len": 292, "runtime_s": 0.043, "sim_mdl_energy": 131.5},
    "C3_beta_pair_R_T2": {"total_plain_len": 3079, "runtime_s": 0.240, "sim_mdl_energy": 1133.0},
    "D1_gamma_R": {"total_plain_len": 42, "runtime_s": 0.016, "sim_mdl_energy": 17.0},
    "D2_gamma_skewness_T2": {"total_plain_len": 86, "runtime_s": 0.021, "sim_mdl_energy": 38.0},
    "D3_weibull_R": {"total_plain_len": 11, "runtime_s": 0.012, "sim_mdl_energy": 7.0},
    "D4_dirichlet3_R": {"total_plain_len": 52459, "runtime_s": 3.409, "sim_mdl_energy": 17387.0},
}


# ---------------------------------------------------------------------------
# 1. Raw Brute-Force Symbolic Differential & Information Geometry (2D, 3D, 4D)
# ---------------------------------------------------------------------------

def _raw_det_2x2(m: List[List[sp.Expr]]) -> sp.Expr:
    return m[0][0] * m[1][1] - m[0][1] * m[1][0]


def _raw_det_3x3(m: List[List[sp.Expr]]) -> sp.Expr:
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def raw_matrix_inverse(g: List[List[sp.Expr]]) -> Tuple[sp.Expr, List[List[sp.Expr]]]:
    """Explicit 2x2, 3x3, or 4x4 Cramer-adjugate inverse without intermediate simplification."""
    n = len(g)
    if n == 2:
        det = _raw_det_2x2(g)
        ginv = [
            [g[1][1] / det, -g[0][1] / det],
            [-g[1][0] / det, g[0][0] / det],
        ]
        return det, ginv
    if n == 3:
        det = _raw_det_3x3(g)
        ginv = [[sp.Integer(0)] * 3 for _ in range(3)]
        for r_i in range(3):
            for c_j in range(3):
                rows = [r for r in range(3) if r != c_j]
                cols = [c for c in range(3) if c != r_i]
                minor = (
                    g[rows[0]][cols[0]] * g[rows[1]][cols[1]]
                    - g[rows[0]][cols[1]] * g[rows[1]][cols[0]]
                )
                cof = ((-1) ** (r_i + c_j)) * minor
                ginv[r_i][c_j] = cof / det
        return det, ginv
    if n == 4:
        det_terms = []
        for c_ in range(4):
            sub3 = [[g[r_][k_] for k_ in range(4) if k_ != c_] for r_ in range(1, 4)]
            det_terms.append(((-1) ** c_) * g[0][c_] * _raw_det_3x3(sub3))
        det = det_terms[0] + det_terms[1] + det_terms[2] + det_terms[3]
        ginv = [[sp.Integer(0)] * 4 for _ in range(4)]
        for r_i in range(4):
            for c_j in range(4):
                rows = [r for r in range(4) if r != c_j]
                cols = [c for c in range(4) if c != r_i]
                sub3 = [[g[rr][cc] for cc in cols] for rr in rows]
                cof = ((-1) ** (r_i + c_j)) * _raw_det_3x3(sub3)
                ginv[r_i][c_j] = cof / det
        return det, ginv
    raise ValueError(f"Unsupported manifold dimension n={n}")


def compute_raw_infogeo_tensors(
    g: List[List[sp.Expr]],
    n: int,
    diff_fn: Callable[[sp.Expr, int], sp.Expr],
    T: Optional[List[List[List[sp.Expr]]]] = None,
    alpha_sym: Optional[sp.Expr] = None,
) -> Dict[str, object]:
    """Compute raw unsimplified Christoffel, Riemann, Ricci, Scalar R, and ||T||^2."""
    det_g, ginv = raw_matrix_inverse(g)

    dg = [
        [[diff_fn(g[i_][j_], k_) for k_ in range(n)] for j_ in range(n)]
        for i_ in range(n)
    ]

    half = sp.Rational(1, 2)
    gamma_low = [[[sp.Integer(0)] * n for _ in range(n)] for _ in range(n)]
    for i_ in range(n):
        for j_ in range(n):
            for k_ in range(n):
                base = half * (dg[j_][k_][i_] + dg[i_][k_][j_] - dg[i_][j_][k_])
                if T is not None and alpha_sym is not None:
                    base = base - half * alpha_sym * T[i_][j_][k_]
                gamma_low[i_][j_][k_] = base

    gamma_up = [
        [
            [sum(ginv[l_][k_] * gamma_low[i_][j_][k_] for k_ in range(n)) for j_ in range(n)]
            for i_ in range(n)
        ]
        for l_ in range(n)
    ]

    riemann_up = [[[[sp.Integer(0)] * n for _ in range(n)] for _ in range(n)] for _ in range(n)]
    for l_ in range(n):
        for i_ in range(n):
            for j_ in range(n):
                for k_ in range(n):
                    riemann_up[l_][i_][j_][k_] = (
                        diff_fn(gamma_up[l_][i_][k_], j_)
                        - diff_fn(gamma_up[l_][i_][j_], k_)
                        + sum(
                            gamma_up[m_][i_][k_] * gamma_up[l_][m_][j_]
                            - gamma_up[m_][i_][j_] * gamma_up[l_][m_][k_]
                            for m_ in range(n)
                        )
                    )

    ricci = [
        [sum(riemann_up[j_][i_][j_][k_] for j_ in range(n)) for k_ in range(n)]
        for i_ in range(n)
    ]

    scalar_R = sum(
        ginv[i_][k_] * riemann_up[j_][i_][j_][k_]
        for i_ in range(n)
        for j_ in range(n)
        for k_ in range(n)
    )

    skew_norm2 = None
    if T is not None:
        skew_norm2 = sum(
            ginv[i_][a_] * ginv[j_][b_] * ginv[k_][c_] * T[i_][j_][k_] * T[a_][b_][c_]
            for i_ in range(n)
            for j_ in range(n)
            for k_ in range(n)
            for a_ in range(n)
            for b_ in range(n)
            for c_ in range(n)
        )

    return {
        "det_g": det_g,
        "ginv": ginv,
        "gamma_up": gamma_up,
        "riemann_up": riemann_up,
        "ricci": ricci,
        "scalar_R": scalar_R,
        "skew_norm2": skew_norm2,
    }


# ---------------------------------------------------------------------------
# 2. Timeout Wrapper, MDL Measurement, and 50-Digit Numerical Verification
# ---------------------------------------------------------------------------

def run_with_timeout(fn: Callable[[], sp.Expr], timeout_s: int = 20) -> Tuple[Optional[sp.Expr], float, bool]:
    def _handler(_signum, _frame):
        raise TimeoutError()

    old_handler = signal.signal(signal.SIGALRM, _handler)
    signal.alarm(timeout_s)
    t0 = time.perf_counter()
    try:
        out = fn()
        return out, time.perf_counter() - t0, False
    except TimeoutError:
        return None, time.perf_counter() - t0, True
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, old_handler)


def sympy_cancel_and_factor_baseline(expr: sp.Expr) -> sp.Expr:
    """Competitor baseline (1): SymPy `factor(cancel(expr))` (applied componentwise on `pair`)."""
    if isinstance(expr, sp.Function) and type(expr).__name__ == "pair":
        return expr.func(*[sympy_cancel_and_factor_baseline(a) for a in expr.args])
    return sp.factor(sp.cancel(expr))


def measure_sim_mdl_energy(expr_str: str, positive: Sequence[str]) -> float:
    sess = SimSession(include_ant=True)
    for p in positive:
        sess.assume(p, positive=True)
    out = sess.simplify(expr_str, steps=0, replicas=1, two_part_mdl=False, seed=1)
    return out.initial_energy


def total_plain_with_dict(out: SimOutput) -> Tuple[int, int, str]:
    body_len = len(out.plain)
    if not out.dictionary:
        return body_len, body_len, out.plain
    defs = "; ".join(f"{k}:={v}" for k, v in out.dictionary.items())
    full = f"{out.plain} [where {defs}]"
    total_len = body_len + sum(len(k) + 2 + len(v) for k, v in out.dictionary.items())
    return body_len, total_len, full


def total_latex_with_dict(out: SimOutput) -> Tuple[int, int]:
    sess = SimSession(include_ant=False)
    body_len = len(out.latex)
    if not out.dictionary:
        return body_len, body_len
    dict_tex_len = 0
    for k, v in out.dictionary.items():
        v_out = sess.simplify(v, steps=1, replicas=1, two_part_mdl=False, seed=1)
        dict_tex_len += len(k) + 1 + len(v_out.latex)
    return body_len, body_len + dict_tex_len


def parse_sim_expr(expr_str: str, sym_map: Dict[str, sp.Expr]) -> sp.Expr:
    local_env = dict(sym_map)
    local_env["sqrt"] = sp.sqrt
    local_env["log"] = sp.log
    local_env["exp"] = sp.exp
    local_env["sin"] = sp.sin
    local_env["cos"] = sp.cos
    local_env["pair"] = sp.Function("pair")
    return sp.sympify(expr_str.replace("^", "**"), locals=local_env)


def eval_expr_mp(expr: sp.Expr, point: Dict[sp.Expr, sp.Float]) -> List[mp.mpf]:
    sub = expr.xreplace(point)
    if isinstance(sub, sp.Function) and type(sub).__name__ == "pair":
        return [mp.mpf(str(a.evalf(MP_DPS))) for a in sub.args]
    return [mp.mpf(str(sub.evalf(MP_DPS)))]


def eval_sim_output_mp(
    out: SimOutput,
    sym_map: Dict[str, sp.Expr],
    point: Dict[sp.Expr, sp.Float],
) -> List[mp.mpf]:
    local_map = dict(sym_map)
    cur_point = dict(point)
    for k, v_str in out.dictionary.items():
        ak = sp.Symbol(k, real=True)
        v_expr = parse_sim_expr(v_str, local_map)
        v_val = v_expr.xreplace(cur_point).evalf(MP_DPS)
        local_map[k] = ak
        cur_point[ak] = v_val
    body_expr = parse_sim_expr(out.plain, local_map)
    return eval_expr_mp(body_expr, cur_point)


def verify_against_raw_mp(
    raw_vals: List[List[mp.mpf]],
    points: List[Dict[sp.Expr, sp.Float]],
    eval_fn: Callable[[Dict[sp.Expr, sp.Float]], List[mp.mpf]],
    tol: float = 1e-40,
) -> Tuple[float, bool]:
    max_err = 0.0
    for r_vec, pt in zip(raw_vals, points):
        c_vec = eval_fn(pt)
        if len(r_vec) != len(c_vec):
            return float("inf"), False
        for r_val, c_val in zip(r_vec, c_vec):
            denom = max(mp.mpf("1.0"), abs(r_val))
            rel_err = float(abs(c_val - r_val) / denom)
            if rel_err > max_err:
                max_err = rel_err
    return max_err, (max_err < tol)


# ---------------------------------------------------------------------------
# 3. Statistical Manifold Definitions (A1-A6, B1-B2, C1-C3, D1-D4, E1-E2)
# ---------------------------------------------------------------------------

@dataclass
class ManifoldTask:
    task_id: str
    manifold_group: str
    regime: str  # "syzygy_collapse" or "irreducible_invariant"
    title: str
    raw_expr: sp.Expr
    sym_map: Dict[str, sp.Expr]
    positive_syms: List[str]
    sample_points_fn: Callable[[random.Random, int], List[Dict[sp.Expr, sp.Float]]]
    expected_note: str


def build_tasks() -> List[ManifoldTask]:
    tasks: List[ManifoldTask] = []

    # =========================================================================
    # MANIFOLD A: 2D Univariate Gaussian & Inverse-Gaussian
    # =========================================================================
    mu, sigma = sp.symbols("mu sigma", positive=True)
    g_gauss_std = [[1 / sigma**2, sp.Integer(0)], [sp.Integer(0), 2 / sigma**2]]
    geom_a1 = compute_raw_infogeo_tensors(
        g_gauss_std, 2, lambda ex, idx: sp.diff(ex, [mu, sigma][idx])
    )
    tasks.append(
        ManifoldTask(
            task_id="A1_gaussian_std_R",
            manifold_group="A",
            regime="syzygy_collapse",
            title="2D Gaussian (mu, sigma) standard coords — Scalar Curvature R",
            raw_expr=geom_a1["scalar_R"],
            sym_map={"mu": mu, "sigma": sigma},
            positive_syms=["sigma"],
            sample_points_fn=lambda rng, k: [
                {
                    mu: sp.Float(str(rng.uniform(-3.0, 3.0)), MP_DPS),
                    sigma: sp.Float(str(rng.uniform(0.4, 3.5)), MP_DPS),
                }
                for _ in range(k)
            ],
            expected_note="Constant hyperbolic curvature R = -1 (K = -1/2).",
        )
    )

    t1 = sp.Symbol("t1", real=True)
    t2 = sp.Symbol("t2", positive=True)
    alpha_c = sp.Symbol("alpha", real=True)
    psi_gn = t1**2 / (4 * t2) - sp.Rational(1, 2) * sp.log(t2)
    g_gn = [[sp.diff(psi_gn, c1, c2) for c2 in (t1, t2)] for c1 in (t1, t2)]
    T_gn = [
        [[sp.diff(psi_gn, c1, c2, c3) for c3 in (t1, t2)] for c2 in (t1, t2)]
        for c1 in (t1, t2)
    ]
    geom_a2 = compute_raw_infogeo_tensors(
        g_gn, 2, lambda ex, idx: sp.diff(ex, [t1, t2][idx])
    )
    geom_a3 = compute_raw_infogeo_tensors(
        g_gn, 2, lambda ex, idx: sp.diff(ex, [t1, t2][idx]), T=T_gn, alpha_sym=alpha_c
    )
    tasks.append(
        ManifoldTask(
            task_id="A2_gaussian_natural_R",
            manifold_group="A",
            regime="syzygy_collapse",
            title="2D Gaussian natural coords (t1, t2) — Scalar Curvature R",
            raw_expr=geom_a2["scalar_R"],
            sym_map={"t1": t1, "t2": t2},
            positive_syms=["t2"],
            sample_points_fn=lambda rng, k: [
                {
                    t1: sp.Float(str(rng.uniform(-2.5, 2.5)), MP_DPS),
                    t2: sp.Float(str(rng.uniform(0.3, 3.0)), MP_DPS),
                }
                for _ in range(k)
            ],
            expected_note="Non-diagonal natural-coord Hessian collapses from 2,633 chars to R = -1 via deterministic poly.rs GCD.",
        )
    )
    tasks.append(
        ManifoldTask(
            task_id="A3_gaussian_natural_R_alpha",
            manifold_group="A",
            regime="syzygy_collapse",
            title="2D Gaussian natural coords (t1, t2) — Amari-Chentsov alpha-Curvature R^(alpha)",
            raw_expr=geom_a3["scalar_R"],
            sym_map={"t1": t1, "t2": t2, "alpha": alpha_c},
            positive_syms=["t2"],
            sample_points_fn=lambda rng, k: [
                {
                    t1: sp.Float(str(rng.uniform(-2.5, 2.5)), MP_DPS),
                    t2: sp.Float(str(rng.uniform(0.3, 3.0)), MP_DPS),
                    alpha_c: sp.Float(str(rng.uniform(-2.0, 2.0)), MP_DPS),
                }
                for _ in range(k)
            ],
            expected_note="Collapses from 6,019 chars to -1 + alpha^2 at Step 0 via poly.rs GCD (note SymPy factor() expands to (alpha-1)*(alpha+1)).",
        )
    )

    u1, u2 = sp.symbols("u1 u2", positive=True)
    psi_ig = -2 * sp.sqrt(u1 * u2) - sp.Rational(1, 2) * sp.log(u2)
    g_ig = [[sp.diff(psi_ig, c1, c2) for c2 in (u1, u2)] for c1 in (u1, u2)]
    T_ig = [
        [[sp.diff(psi_ig, c1, c2, c3) for c3 in (u1, u2)] for c2 in (u1, u2)]
        for c1 in (u1, u2)
    ]
    geom_a4 = compute_raw_infogeo_tensors(
        g_ig, 2, lambda ex, idx: sp.diff(ex, [u1, u2][idx])
    )
    geom_a5 = compute_raw_infogeo_tensors(
        g_ig, 2, lambda ex, idx: sp.diff(ex, [u1, u2][idx]), T=T_ig, alpha_sym=alpha_c
    )
    tasks.append(
        ManifoldTask(
            task_id="A4_inv_gaussian_natural_R",
            manifold_group="A",
            regime="syzygy_collapse",
            title="2D Inverse-Gaussian natural coords (u1, u2) — Scalar Curvature R",
            raw_expr=geom_a4["scalar_R"],
            sym_map={"u1": u1, "u2": u2},
            positive_syms=["u1", "u2"],
            sample_points_fn=lambda rng, k: [
                {
                    u1: sp.Float(str(rng.uniform(0.3, 3.5)), MP_DPS),
                    u2: sp.Float(str(rng.uniform(0.3, 3.5)), MP_DPS),
                }
                for _ in range(k)
            ],
            expected_note="7,995-char radical Hessian collapses to R = -1 in 1ms via poly.rs half-integer radical lifting.",
        )
    )
    tasks.append(
        ManifoldTask(
            task_id="A5_inv_gaussian_natural_R_alpha",
            manifold_group="A",
            regime="syzygy_collapse",
            title="2D Inverse-Gaussian natural coords (u1, u2) — alpha-Curvature R^(alpha)",
            raw_expr=geom_a5["scalar_R"],
            sym_map={"u1": u1, "u2": u2, "alpha": alpha_c},
            positive_syms=["u1", "u2"],
            sample_points_fn=lambda rng, k: [
                {
                    u1: sp.Float(str(rng.uniform(0.3, 3.5)), MP_DPS),
                    u2: sp.Float(str(rng.uniform(0.3, 3.5)), MP_DPS),
                    alpha_c: sp.Float(str(rng.uniform(-2.0, 2.0)), MP_DPS),
                }
                for _ in range(k)
            ],
            expected_note="13,943-char radical expression collapses to -1 + alpha^2 via poly.rs radical-polynomial GCD.",
        )
    )
    tasks.append(
        ManifoldTask(
            task_id="A6_inv_gaussian_skewness_T2",
            manifold_group="A",
            regime="irreducible_invariant",
            title="2D Inverse-Gaussian natural coords (u1, u2) — Skewness Norm ||T||^2",
            raw_expr=geom_a5["skew_norm2"],
            sym_map={"u1": u1, "u2": u2},
            positive_syms=["u1", "u2"],
            sample_points_fn=lambda rng, k: [
                {
                    u1: sp.Float(str(rng.uniform(0.3, 3.5)), MP_DPS),
                    u2: sp.Float(str(rng.uniform(0.3, 3.5)), MP_DPS),
                }
                for _ in range(k)
            ],
            expected_note="poly.rs reduces fraction to MDL 17.0; Parallel Tempering Laurent split + radical merge reaches MDL 10.0.",
        )
    )

    # =========================================================================
    # MANIFOLD B: 3D Zero-Mean Correlated Bivariate Normal (s1, s2, rho)
    # =========================================================================
    s1, s2, ds1, ds2, drho = sp.symbols("s1 s2 ds1 ds2 drho", positive=True)
    rho = sp.Symbol("rho", real=True)
    coords_b = [s1, s2, rho]
    g_bvn: List[List[sp.Expr]] = [
        [
            (rho**2 - 2) / (rho**2 * s1**2 - s1**2),
            rho**2 / (rho**2 * s1 * s2 - s1 * s2),
            rho / (rho**2 * s1 - s1),
        ],
        [
            rho**2 / (rho**2 * s1 * s2 - s1 * s2),
            (rho**2 - 2) / (rho**2 * s2**2 - s2**2),
            rho / (rho**2 * s2 - s2),
        ],
        [
            rho / (rho**2 * s1 - s1),
            rho / (rho**2 * s2 - s2),
            (rho**2 + 1) / (rho**4 - 2 * rho**2 + 1),
        ],
    ]
    geom_b = compute_raw_infogeo_tensors(
        g_bvn, 3, lambda ex, idx: sp.diff(ex, coords_b[idx])
    )
    ricci_b = geom_b["ricci"]
    dcoords_b = [ds1, ds2, drho]
    qric_b_raw = sum(
        dcoords_b[a_] * dcoords_b[b_] * ricci_b[a_][b_]
        for a_ in range(3)
        for b_ in range(3)
    )

    tasks.append(
        ManifoldTask(
            task_id="B1_bivar_normal_3d_R",
            manifold_group="B",
            regime="syzygy_collapse",
            title="3D Correlated Bivariate Normal (s1, s2, rho) — Scalar Curvature R",
            raw_expr=geom_b["scalar_R"],
            sym_map={"s1": s1, "s2": s2, "rho": rho},
            positive_syms=["s1", "s2"],
            sample_points_fn=lambda rng, k: [
                {
                    s1: sp.Float(str(rng.uniform(0.5, 3.5)), MP_DPS),
                    s2: sp.Float(str(rng.uniform(0.5, 3.5)), MP_DPS),
                    rho: sp.Float(str(rng.uniform(-0.85, 0.85)), MP_DPS),
                }
                for _ in range(k)
            ],
            expected_note="491,227-char 3D Riemann contraction collapses at Step 0 in poly.rs to R = -2.",
        )
    )
    tasks.append(
        ManifoldTask(
            task_id="B2_bivar_normal_3d_Ricci_form",
            manifold_group="B",
            regime="irreducible_invariant",
            title="3D Correlated Bivariate Normal (s1, s2, rho) — Ricci Quadratic Form Q_Ric",
            raw_expr=qric_b_raw,
            sym_map={"s1": s1, "s2": s2, "rho": rho, "ds1": ds1, "ds2": ds2, "drho": drho},
            positive_syms=["s1", "s2", "ds1", "ds2", "drho"],
            sample_points_fn=lambda rng, k: [
                {
                    s1: sp.Float(str(rng.uniform(0.5, 3.5)), MP_DPS),
                    s2: sp.Float(str(rng.uniform(0.5, 3.5)), MP_DPS),
                    rho: sp.Float(str(rng.uniform(-0.85, 0.85)), MP_DPS),
                    ds1: sp.Float(str(rng.uniform(0.2, 2.0)), MP_DPS),
                    ds2: sp.Float(str(rng.uniform(0.2, 2.0)), MP_DPS),
                    drho: sp.Float(str(rng.uniform(0.1, 0.9)), MP_DPS),
                }
                for _ in range(k)
            ],
            expected_note="poly.rs alone stops at single-fraction MDL 79.0; Full Sim 2.0 Laurent-splits & invents a1 := -1 + rho^2 to reach MDL 34.5.",
        )
    )

    # =========================================================================
    # MANIFOLD C: 2D Beta (alpha, beta) in 9 Algebraic Polygamma Symbols
    # =========================================================================
    p1a, p1b, p1ab, p2a, p2b, p2ab, p3a, p3b, p3ab = sp.symbols(
        "p1a p1b p1ab p2a p2b p2ab p3a p3b p3ab", real=True
    )
    beta_sym_map = {
        "p1a": p1a, "p1b": p1b, "p1ab": p1ab,
        "p2a": p2a, "p2b": p2b, "p2ab": p2ab,
        "p3a": p3a, "p3b": p3b, "p3ab": p3ab,
    }
    a_chain = [(p1a, p2a), (p1ab, p2ab), (p2a, p3a), (p2ab, p3ab)]
    b_chain = [(p1b, p2b), (p1ab, p2ab), (p2b, p3b), (p2ab, p3ab)]

    def beta_diff(ex: sp.Expr, idx: int) -> sp.Expr:
        chain = a_chain if idx == 0 else b_chain
        return sum(sp.diff(ex, s) * ds for s, ds in chain)

    g_beta = [[p1a - p1ab, -p1ab], [-p1ab, p1b - p1ab]]
    T_beta = [
        [[p2a - p2ab, -p2ab], [-p2ab, -p2ab]],
        [[-p2ab, -p2ab], [-p2ab, p2b - p2ab]],
    ]
    geom_c = compute_raw_infogeo_tensors(g_beta, 2, beta_diff, T=T_beta)

    def sample_beta_polygamma_points(rng: random.Random, k: int) -> List[Dict[sp.Expr, sp.Float]]:
        pts = []
        for _ in range(k):
            av = mp.mpf(str(rng.uniform(0.4, 5.5)))
            bv = mp.mpf(str(rng.uniform(0.4, 5.5)))
            abv = av + bv
            pts.append({
                p1a: sp.Float(str(mp.psi(1, av)), MP_DPS),
                p1b: sp.Float(str(mp.psi(1, bv)), MP_DPS),
                p1ab: sp.Float(str(mp.psi(1, abv)), MP_DPS),
                p2a: sp.Float(str(mp.psi(2, av)), MP_DPS),
                p2b: sp.Float(str(mp.psi(2, bv)), MP_DPS),
                p2ab: sp.Float(str(mp.psi(2, abv)), MP_DPS),
                p3a: sp.Float(str(mp.psi(3, av)), MP_DPS),
                p3b: sp.Float(str(mp.psi(3, bv)), MP_DPS),
                p3ab: sp.Float(str(mp.psi(3, abv)), MP_DPS),
            })
        return pts

    pair_op = sp.Function("pair")
    tasks.append(
        ManifoldTask(
            task_id="C1_beta_R",
            manifold_group="C",
            regime="irreducible_invariant",
            title="2D Beta(alpha, beta) in 9 polygamma symbols — Scalar Curvature R",
            raw_expr=geom_c["scalar_R"],
            sym_map=beta_sym_map,
            positive_syms=["p1a", "p1b", "p1ab"],
            sample_points_fn=sample_beta_polygamma_points,
            expected_note="Pentagammas cancel and sqf factors det(g)^(-2) to MDL 29.0; PT compresses further under Universal bit-MDL.",
        )
    )
    tasks.append(
        ManifoldTask(
            task_id="C2_beta_skewness_T2",
            manifold_group="C",
            regime="irreducible_invariant",
            title="2D Beta(alpha, beta) in 9 polygamma symbols — Amari-Chentsov Skewness Norm ||T||^2",
            raw_expr=geom_c["skew_norm2"],
            sym_map=beta_sym_map,
            positive_syms=["p1a", "p1b", "p1ab"],
            sample_points_fn=sample_beta_polygamma_points,
            expected_note="SymPy cancel+factor & poly.rs stop at 16-term irreducible numerator (MDL 150.0); PT + Two-Part MDL reaches MDL 89.0.",
        )
    )
    tasks.append(
        ManifoldTask(
            task_id="C3_beta_pair_R_T2",
            manifold_group="C",
            regime="irreducible_invariant",
            title="2D Beta(alpha, beta) — Joint Curvature-Skewness Pair pair(R, ||T||^2)",
            raw_expr=pair_op(geom_c["scalar_R"], geom_c["skew_norm2"]),
            sym_map=beta_sym_map,
            positive_syms=["p1a", "p1b", "p1ab"],
            sample_points_fn=sample_beta_polygamma_points,
            expected_note="SymPy cancel+factor & poly.rs stop at MDL 182.0; PT + Two-Part MDL invents a1 := -det(g) & a2 := p1a+p1b to reach MDL 114.0.",
        )
    )

    # =========================================================================
    # MANIFOLD D: Gamma(alpha, beta), Weibull(k, lam), & 3D Dirichlet-3
    # =========================================================================
    al_g, be_g = sp.symbols("alpha beta", positive=True)
    p1_g, p2_g, p3_g = sp.symbols("p1 p2 p3", real=True)
    g_gamma = [[p1_g, -1 / be_g], [-1 / be_g, al_g / be_g**2]]
    T_gamma = [
        [[p2_g, sp.Integer(0)], [sp.Integer(0), 1 / be_g**2]],
        [[sp.Integer(0), 1 / be_g**2], [1 / be_g**2, -2 * al_g / be_g**3]],
    ]

    def gamma_diff(ex: sp.Expr, idx: int) -> sp.Expr:
        if idx == 0:
            return sp.diff(ex, al_g) + sp.diff(ex, p1_g) * p2_g + sp.diff(ex, p2_g) * p3_g
        return sp.diff(ex, be_g)

    geom_d1 = compute_raw_infogeo_tensors(g_gamma, 2, gamma_diff, T=T_gamma)

    def sample_gamma_points(rng: random.Random, k: int) -> List[Dict[sp.Expr, sp.Float]]:
        pts = []
        for _ in range(k):
            av = mp.mpf(str(rng.uniform(0.4, 6.0)))
            bv = mp.mpf(str(rng.uniform(0.4, 5.0)))
            pts.append({
                al_g: sp.Float(str(av), MP_DPS),
                be_g: sp.Float(str(bv), MP_DPS),
                p1_g: sp.Float(str(mp.psi(1, av)), MP_DPS),
                p2_g: sp.Float(str(mp.psi(2, av)), MP_DPS),
                p3_g: sp.Float(str(mp.psi(3, av)), MP_DPS),
            })
        return pts

    gamma_sym_map = {"alpha": al_g, "beta": be_g, "p1": p1_g, "p2": p2_g, "p3": p3_g}
    tasks.append(
        ManifoldTask(
            task_id="D1_gamma_R",
            manifold_group="D",
            regime="syzygy_collapse",
            title="2D Gamma(alpha, beta) — Scalar Curvature R",
            raw_expr=geom_d1["scalar_R"],
            sym_map=gamma_sym_map,
            positive_syms=["alpha", "beta", "p1"],
            sample_points_fn=sample_gamma_points,
            expected_note="Rate beta and pentagamma p3 cancel; sqf factors (-1 + alpha*p1)^(-2) to MDL 17.0.",
        )
    )
    tasks.append(
        ManifoldTask(
            task_id="D2_gamma_skewness_T2",
            manifold_group="D",
            regime="irreducible_invariant",
            title="2D Gamma(alpha, beta) — Amari-Chentsov Skewness Norm ||T||^2",
            raw_expr=geom_d1["skew_norm2"],
            sym_map=gamma_sym_map,
            positive_syms=["alpha", "beta", "p1"],
            sample_points_fn=sample_gamma_points,
            expected_note="poly.rs & SymPy cancel+factor stop at MDL 40.0; PT Horner/partial-sum factoring reaches MDL 38.0.",
        )
    )

    k_w, lam_w, ge_w, pi_w = sp.symbols("k lam gamma_euler pi", positive=True)
    g_weibull = [
        [((1 - ge_w) ** 2 + pi_w**2 / 6) / k_w**2, -(1 - ge_w) / lam_w],
        [-(1 - ge_w) / lam_w, k_w**2 / lam_w**2],
    ]
    geom_d3 = compute_raw_infogeo_tensors(
        g_weibull, 2, lambda ex, idx: sp.diff(ex, [k_w, lam_w][idx])
    )
    tasks.append(
        ManifoldTask(
            task_id="D3_weibull_R",
            manifold_group="D",
            regime="syzygy_collapse",
            title="2D Weibull(k, lam) with Euler-Mascheroni gamma_euler — Scalar Curvature R",
            raw_expr=geom_d3["scalar_R"],
            sym_map={"k": k_w, "lam": lam_w, "gamma_euler": ge_w, "pi": pi_w},
            positive_syms=["k", "lam", "gamma_euler", "pi"],
            sample_points_fn=lambda rng, k: [
                {
                    k_w: sp.Float(str(rng.uniform(0.5, 4.5)), MP_DPS),
                    lam_w: sp.Float(str(rng.uniform(0.5, 4.5)), MP_DPS),
                    ge_w: sp.Float(str(mp.euler), MP_DPS),
                    pi_w: sp.Float(str(mp.pi), MP_DPS),
                }
                for _ in range(k)
            ],
            expected_note="All gamma_euler, k, and lam cancel at Step 0 via poly.rs GCD to exact constant -12*pi^(-2).",
        )
    )

    p1_1, p1_2, p1_3, p1_s = sp.symbols("p1_1 p1_2 p1_3 p1_s", real=True)
    p2_1, p2_2, p2_3, p2_s = sp.symbols("p2_1 p2_2 p2_3 p2_s", real=True)
    p3_1, p3_2, p3_3, p3_s = sp.symbols("p3_1 p3_2 p3_3 p3_s", real=True)
    dir3_sym_map = {
        "p1_1": p1_1, "p1_2": p1_2, "p1_3": p1_3, "p1_s": p1_s,
        "p2_1": p2_1, "p2_2": p2_2, "p2_3": p2_3, "p2_s": p2_s,
        "p3_1": p3_1, "p3_2": p3_2, "p3_3": p3_3, "p3_s": p3_s,
    }
    dir3_chains = [
        [(p1_1, p2_1), (p1_s, p2_s), (p2_1, p3_1), (p2_s, p3_s)],
        [(p1_2, p2_2), (p1_s, p2_s), (p2_2, p3_2), (p2_s, p3_s)],
        [(p1_3, p2_3), (p1_s, p2_s), (p2_3, p3_3), (p2_s, p3_s)],
    ]

    def dir3_diff(ex: sp.Expr, idx: int) -> sp.Expr:
        return sum(sp.diff(ex, s) * ds for s, ds in dir3_chains[idx])

    g_dir3 = [
        [p1_1 - p1_s, -p1_s, -p1_s],
        [-p1_s, p1_2 - p1_s, -p1_s],
        [-p1_s, -p1_s, p1_3 - p1_s],
    ]
    geom_d4 = compute_raw_infogeo_tensors(g_dir3, 3, dir3_diff)

    def sample_dir3_points(rng: random.Random, k: int) -> List[Dict[sp.Expr, sp.Float]]:
        pts = []
        for _ in range(k):
            a1v = mp.mpf(str(rng.uniform(0.5, 4.5)))
            a2v = mp.mpf(str(rng.uniform(0.5, 4.5)))
            a3v = mp.mpf(str(rng.uniform(0.5, 4.5)))
            sv = a1v + a2v + a3v
            pts.append({
                p1_1: sp.Float(str(mp.psi(1, a1v)), MP_DPS),
                p1_2: sp.Float(str(mp.psi(1, a2v)), MP_DPS),
                p1_3: sp.Float(str(mp.psi(1, a3v)), MP_DPS),
                p1_s: sp.Float(str(mp.psi(1, sv)), MP_DPS),
                p2_1: sp.Float(str(mp.psi(2, a1v)), MP_DPS),
                p2_2: sp.Float(str(mp.psi(2, a2v)), MP_DPS),
                p2_3: sp.Float(str(mp.psi(2, a3v)), MP_DPS),
                p2_s: sp.Float(str(mp.psi(2, sv)), MP_DPS),
                p3_1: sp.Float(str(mp.psi(3, a1v)), MP_DPS),
                p3_2: sp.Float(str(mp.psi(3, a2v)), MP_DPS),
                p3_3: sp.Float(str(mp.psi(3, a3v)), MP_DPS),
                p3_s: sp.Float(str(mp.psi(3, sv)), MP_DPS),
            })
        return pts

    tasks.append(
        ManifoldTask(
            task_id="D4_dirichlet3_R",
            manifold_group="D",
            regime="irreducible_invariant",
            title="3D Dirichlet-3(alpha1, alpha2, alpha3) in 12 polygamma symbols — Scalar Curvature R",
            raw_expr=geom_d4["scalar_R"],
            sym_map=dir3_sym_map,
            positive_syms=["p1_1", "p1_2", "p1_3", "p1_s"],
            sample_points_fn=sample_dir3_points,
            expected_note="SymPy cancel+factor & poly.rs stop at 24-term irreducible numerator (MDL 150.0); PT Horner/_psf reaches MDL 86.0.",
        )
    )

    # =========================================================================
    # MANIFOLD E (NEW 4D OUT-OF-SAMPLE):
    #   E1: 4D Correlated Bivariate Normal (mu1, mu2, s, rho) — 4x4 Fisher Metric
    #   E2: 4D Dirichlet-4 (alpha1, alpha2, alpha3, alpha4) in 15 Polygamma Symbols
    # =========================================================================
    mu1_e = sp.Symbol("mu1", real=True)
    mu2_e = sp.Symbol("mu2", real=True)
    s_e = sp.Symbol("s", positive=True)
    rho_e = sp.Symbol("rho", real=True)
    coords_e1 = [mu1_e, mu2_e, s_e, rho_e]
    g_bvn4: List[List[sp.Expr]] = [
        [1 / (s_e**2 * (1 - rho_e**2)), -rho_e / (s_e**2 * (1 - rho_e**2)), sp.Integer(0), sp.Integer(0)],
        [-rho_e / (s_e**2 * (1 - rho_e**2)), 1 / (s_e**2 * (1 - rho_e**2)), sp.Integer(0), sp.Integer(0)],
        [sp.Integer(0), sp.Integer(0), 4 / s_e**2, -2 * rho_e / (s_e * (1 - rho_e**2))],
        [sp.Integer(0), sp.Integer(0), -2 * rho_e / (s_e * (1 - rho_e**2)), (1 + rho_e**2) / (1 - rho_e**2) ** 2],
    ]
    geom_e1 = compute_raw_infogeo_tensors(
        g_bvn4, 4, lambda ex, idx: sp.diff(ex, coords_e1[idx])
    )
    tasks.append(
        ManifoldTask(
            task_id="E1_bivar_normal_4d_R",
            manifold_group="E",
            regime="syzygy_collapse",
            title="4D Correlated Bivariate Normal (mu1, mu2, s, rho) — Scalar Curvature R",
            raw_expr=geom_e1["scalar_R"],
            sym_map={"mu1": mu1_e, "mu2": mu2_e, "s": s_e, "rho": rho_e},
            positive_syms=["s"],
            sample_points_fn=lambda rng, k: [
                {
                    mu1_e: sp.Float(str(rng.uniform(-3.0, 3.0)), MP_DPS),
                    mu2_e: sp.Float(str(rng.uniform(-3.0, 3.0)), MP_DPS),
                    s_e: sp.Float(str(rng.uniform(0.5, 3.5)), MP_DPS),
                    rho_e: sp.Float(str(rng.uniform(-0.8, 0.8)), MP_DPS),
                }
                for _ in range(k)
            ],
            expected_note="4D 256-component Riemann contraction collapses at Step 0 in poly.rs (4ms) to exact constant R = -2.",
        )
    )

    q1_1, q1_2, q1_3, q1_4, q1_s = sp.symbols("p1_1 p1_2 p1_3 p1_4 p1_s", real=True)
    q2_1, q2_2, q2_3, q2_4, q2_s = sp.symbols("p2_1 p2_2 p2_3 p2_4 p2_s", real=True)
    q3_1, q3_2, q3_3, q3_4, q3_s = sp.symbols("p3_1 p3_2 p3_3 p3_4 p3_s", real=True)
    dir4_sym_map = {
        "p1_1": q1_1, "p1_2": q1_2, "p1_3": q1_3, "p1_4": q1_4, "p1_s": q1_s,
        "p2_1": q2_1, "p2_2": q2_2, "p2_3": q2_3, "p2_4": q2_4, "p2_s": q2_s,
        "p3_1": q3_1, "p3_2": q3_2, "p3_3": q3_3, "p3_4": q3_4, "p3_s": q3_s,
    }
    dir4_chains = [
        [(q1_1, q2_1), (q1_s, q2_s), (q2_1, q3_1), (q2_s, q3_s)],
        [(q1_2, q2_2), (q1_s, q2_s), (q2_2, q3_2), (q2_s, q3_s)],
        [(q1_3, q2_3), (q1_s, q2_s), (q2_3, q3_3), (q2_s, q3_s)],
        [(q1_4, q2_4), (q1_s, q2_s), (q2_4, q3_4), (q2_s, q3_s)],
    ]

    def dir4_diff(ex: sp.Expr, idx: int) -> sp.Expr:
        return sum(sp.diff(ex, s) * ds for s, ds in dir4_chains[idx])

    g_dir4 = [
        [q1_1 - q1_s, -q1_s, -q1_s, -q1_s],
        [-q1_s, q1_2 - q1_s, -q1_s, -q1_s],
        [-q1_s, -q1_s, q1_3 - q1_s, -q1_s],
        [-q1_s, -q1_s, -q1_s, q1_4 - q1_s],
    ]
    geom_e2 = compute_raw_infogeo_tensors(g_dir4, 4, dir4_diff)

    def sample_dir4_points(rng: random.Random, k: int) -> List[Dict[sp.Expr, sp.Float]]:
        pts = []
        for _ in range(k):
            a1v = mp.mpf(str(rng.uniform(0.5, 4.5)))
            a2v = mp.mpf(str(rng.uniform(0.5, 4.5)))
            a3v = mp.mpf(str(rng.uniform(0.5, 4.5)))
            a4v = mp.mpf(str(rng.uniform(0.5, 4.5)))
            sv = a1v + a2v + a3v + a4v
            pts.append({
                q1_1: sp.Float(str(mp.psi(1, a1v)), MP_DPS),
                q1_2: sp.Float(str(mp.psi(1, a2v)), MP_DPS),
                q1_3: sp.Float(str(mp.psi(1, a3v)), MP_DPS),
                q1_4: sp.Float(str(mp.psi(1, a4v)), MP_DPS),
                q1_s: sp.Float(str(mp.psi(1, sv)), MP_DPS),
                q2_1: sp.Float(str(mp.psi(2, a1v)), MP_DPS),
                q2_2: sp.Float(str(mp.psi(2, a2v)), MP_DPS),
                q2_3: sp.Float(str(mp.psi(2, a3v)), MP_DPS),
                q2_4: sp.Float(str(mp.psi(2, a4v)), MP_DPS),
                q2_s: sp.Float(str(mp.psi(2, sv)), MP_DPS),
                q3_1: sp.Float(str(mp.psi(3, a1v)), MP_DPS),
                q3_2: sp.Float(str(mp.psi(3, a2v)), MP_DPS),
                q3_3: sp.Float(str(mp.psi(3, a3v)), MP_DPS),
                q3_4: sp.Float(str(mp.psi(3, a4v)), MP_DPS),
                q3_s: sp.Float(str(mp.psi(3, sv)), MP_DPS),
            })
        return pts

    tasks.append(
        ManifoldTask(
            task_id="E2_dirichlet4_R",
            manifold_group="E",
            regime="irreducible_invariant",
            title="4D Dirichlet-4(alpha1..alpha4) in 15 polygamma symbols — Scalar Curvature R",
            raw_expr=geom_e2["scalar_R"],
            sym_map=dir4_sym_map,
            positive_syms=["p1_1", "p1_2", "p1_3", "p1_4", "p1_s"],
            sample_points_fn=sample_dir4_points,
            expected_note="1.90M-char 4D curvature: poly.rs (steps=0) cancels 5 pentagammas to 80-term numerator (MDL 586.0); PT + Two-Part MDL compresses ~3x to MDL 197.5.",
        )
    )

    return tasks


# ---------------------------------------------------------------------------
# 4. Benchmark Execution, 3-Way Ablation, & Report Generation
# ---------------------------------------------------------------------------

@dataclass
class MethodMetrics:
    status: str
    runtime_s: float
    body_plain_len: Optional[int]
    total_plain_len: Optional[int]
    body_latex_len: Optional[int]
    total_latex_len: Optional[int]
    sim_mdl_energy: Optional[float]
    plain: Optional[str]
    latex: Optional[str]
    dictionary: Dict[str, str] = field(default_factory=dict)
    max_rel_error: Optional[float] = None
    verified_exact: bool = False


def _eval_sympy_baseline(
    fn: Callable[[], sp.Expr],
    raw_vals: List[List[mp.mpf]],
    points: List[Dict[sp.Expr, sp.Float]],
    positive_syms: List[str],
    timeout_s: int,
    label: str,
) -> MethodMetrics:
    sp_expr, sp_dt, sp_to = run_with_timeout(fn, timeout_s=timeout_s)
    if sp_to or sp_expr is None:
        return MethodMetrics(
            status=f"TIMEOUT (>{timeout_s}s)",
            runtime_s=round(sp_dt, 4),
            body_plain_len=None,
            total_plain_len=None,
            body_latex_len=None,
            total_latex_len=None,
            sim_mdl_energy=None,
            plain=None,
            latex=None,
            verified_exact=False,
        )
    sp_plain = str(sp_expr)
    sp_tex = sp.latex(sp_expr)
    sp_mdl = measure_sim_mdl_energy(sp_plain, positive_syms)
    sp_err, sp_ok = verify_against_raw_mp(
        raw_vals,
        points,
        lambda pt: eval_expr_mp(sp_expr, pt),
    )
    assert sp_ok, f"{label} numerical mismatch: {sp_err}"
    return MethodMetrics(
        status="OK",
        runtime_s=round(sp_dt, 4),
        body_plain_len=len(sp_plain),
        total_plain_len=len(sp_plain),
        body_latex_len=len(sp_tex),
        total_latex_len=len(sp_tex),
        sim_mdl_energy=round(sp_mdl, 4),
        plain=sp_plain,
        latex=sp_tex,
        max_rel_error=sp_err,
        verified_exact=sp_ok,
    )


def evaluate_task(task: ManifoldTask, sympy_timeout_s: int = 20, num_points: int = 8) -> Dict[str, object]:
    rng = random.Random(20261202)
    points = task.sample_points_fn(rng, num_points)

    raw_str = str(task.raw_expr)
    raw_mdl = measure_sim_mdl_energy(raw_str, task.positive_syms)

    # 50-digit arbitrary-precision ground truth at 8 random points
    raw_vals = [eval_expr_mp(task.raw_expr, pt) for pt in points]

    # Baseline A: `sympy.simplify()` (20s timeout)
    sympy_simplify_metrics = _eval_sympy_baseline(
        lambda: sp.simplify(task.raw_expr),
        raw_vals,
        points,
        task.positive_syms,
        sympy_timeout_s,
        f"sympy.simplify({task.task_id})",
    )

    # Ablation (1): `SymPy cancel() + factor()` (20s timeout)
    sympy_cf_metrics = _eval_sympy_baseline(
        lambda: sympy_cancel_and_factor_baseline(task.raw_expr),
        raw_vals,
        points,
        task.positive_syms,
        sympy_timeout_s,
        f"sympy.cancel+factor({task.task_id})",
    )

    # Ablation (2): Deterministic `poly.rs` GCD/Sqf Only (`steps=0`, `two_part_mdl=False`)
    t0 = time.perf_counter()
    poly0_out = Sim(
        raw_str,
        steps=0,
        replicas=1,
        positive=task.positive_syms,
        two_part_mdl=False,
        universal_mdl=False,
        seed=42,
    )
    poly0_dt = time.perf_counter() - t0
    p0_body_len, p0_tot_len, _ = total_plain_with_dict(poly0_out)
    p0_btex_len, p0_ttex_len = total_latex_with_dict(poly0_out)
    p0_err, p0_ok = verify_against_raw_mp(
        raw_vals,
        points,
        lambda pt: eval_sim_output_mp(poly0_out, task.sym_map, pt),
    )
    assert p0_ok, f"poly.rs (steps=0) numerical mismatch on {task.task_id}: {p0_err}"
    poly_only_metrics = MethodMetrics(
        status="OK",
        runtime_s=round(poly0_dt, 4),
        body_plain_len=p0_body_len,
        total_plain_len=p0_tot_len,
        body_latex_len=p0_btex_len,
        total_latex_len=p0_ttex_len,
        sim_mdl_energy=round(poly0_out.final_energy, 4),
        plain=poly0_out.plain,
        latex=poly0_out.latex,
        dictionary=poly0_out.dictionary,
        max_rel_error=p0_err,
        verified_exact=p0_ok,
    )

    # Ablation (3): Full Native Rust `Sim 2.0` (`poly.rs` + Parallel Tempering + Two-Part MDL)
    t0 = time.perf_counter()
    native_out = Sim(
        raw_str,
        steps=10000,
        positive=task.positive_syms,
        two_part_mdl=True,
        universal_mdl=False,
        seed=42,
    )
    native_dt = time.perf_counter() - t0

    n_body_len, n_tot_len, _ = total_plain_with_dict(native_out)
    n_btex_len, n_ttex_len = total_latex_with_dict(native_out)
    n_err, n_ok = verify_against_raw_mp(
        raw_vals,
        points,
        lambda pt: eval_sim_output_mp(native_out, task.sym_map, pt),
    )
    assert n_ok, f"Full Native Rust Sim 2.0 numerical mismatch on {task.task_id}: {n_err}"

    native_metrics = MethodMetrics(
        status="OK",
        runtime_s=round(native_dt, 4),
        body_plain_len=n_body_len,
        total_plain_len=n_tot_len,
        body_latex_len=n_btex_len,
        total_latex_len=n_ttex_len,
        sim_mdl_energy=round(native_out.final_energy, 4),
        plain=native_out.plain,
        latex=native_out.latex,
        dictionary=native_out.dictionary,
        max_rel_error=n_err,
        verified_exact=n_ok,
    )

    # Also test `RissanenUniversalLoss` (`universal_mdl=True`) natively on Polygamma Manifolds C & E
    univ_record = None
    if task.manifold_group in ("C", "E"):
        t0 = time.perf_counter()
        u_out = Sim(
            raw_str,
            steps=10000,
            positive=task.positive_syms,
            two_part_mdl=True,
            universal_mdl=True,
            seed=42,
        )
        u_dt = time.perf_counter() - t0
        u_err, u_ok = verify_against_raw_mp(
            raw_vals,
            points,
            lambda pt: eval_sim_output_mp(u_out, task.sym_map, pt),
        )
        assert u_ok, f"Native Universal MDL Sim numerical mismatch on {task.task_id}: {u_err}"
        u_body_len, u_tot_len, _ = total_plain_with_dict(u_out)
        univ_record = {
            "runtime_s": round(u_dt, 4),
            "body_plain_len": u_body_len,
            "total_plain_len": u_tot_len,
            "universal_mdl_bits": round(u_out.final_energy, 4),
            "plain": u_out.plain,
            "latex": u_out.latex,
            "dictionary": u_out.dictionary,
            "max_rel_error": u_err,
            "verified_exact": u_ok,
        }

    return {
        "task_id": task.task_id,
        "manifold_group": task.manifold_group,
        "regime": task.regime,
        "title": task.title,
        "expected_note": task.expected_note,
        "raw": {
            "plain_len": len(raw_str),
            "sim_mdl_energy": round(raw_mdl, 4),
        },
        "old_pure_sim_baseline": OLD_PURE_SIM_BASELINE.get(task.task_id),
        "sympy_simplify": asdict(sympy_simplify_metrics),
        "ablation_1_sympy_cancel_factor": asdict(sympy_cf_metrics),
        "ablation_2_poly_rs_only_steps0": asdict(poly_only_metrics),
        "ablation_3_full_native_sim2": asdict(native_metrics),
        "native_rust_sim": asdict(native_metrics),
        "native_universal_mdl": univ_record,
    }


def _fmt_cell(m: Dict[str, object], bold: bool = False) -> str:
    if m["status"] != "OK":
        return f"**{m['status']}** ({m['runtime_s']:.2f}s)"
    if m.get("dictionary"):
        len_part = f"{m['body_plain_len']} ({m['total_plain_len']} tot)"
    else:
        len_part = f"{m['total_plain_len']:,}"
    if bold:
        return f"**{len_part}** / {m['runtime_s']:.3f}s (**{m['sim_mdl_energy']:.1f}**)"
    return f"{len_part} / {m['runtime_s']:.3f}s ({m['sim_mdl_energy']:.1f})"


def write_markdown_report(records: List[Dict[str, object]], md_path: Path) -> None:
    lines: List[str] = []
    lines.append("# Out-of-Sample Benchmark & 3-Way Ablation: Native Rust `Sim 2.0` in Information Geometry\n")
    lines.append(
        "All 17 Fisher-Rao / Amari-Chentsov curvature invariants (2D, 3D, and 4D statistical manifolds) "
        "are constructed from raw unsimplified partial derivatives and explicit $2\\times 2$, $3\\times 3$, "
        "and $4\\times 4$ Cramer-adjugate matrix inverses `g^{ij}` with **ZERO** SymPy `simplify` / `cancel` "
        "/ `sqf` / `factor` calls anywhere inside `sim_rs.Sim`. Every output across every baseline and "
        "ablation stage is verified at 8 random parameter points in 50-digit `mpmath` arbitrary precision "
        "(`max_rel_err < 1e-40`).\n"
    )

    lines.append("## 1. Three-Way Algorithmic Ablation (`SymPy cancel()+factor()` vs `poly.rs (steps=0)` vs `Full Sim 2.0`)\n")
    lines.append(
        "To separate exact algebraic GCD/square-free normalization from stochastic search and Two-Part MDL "
        "coordinate invention, we evaluate:\n"
        "- **(1) `SymPy cancel() + factor()`** (`sp.factor(sp.cancel(expr))`, 20s timeout, componentwise on `pair`),\n"
        "- **(2) Deterministic `poly.rs` GCD/Sqf Only (`steps=0`)** (`Sim(..., steps=0, two_part_mdl=False)`, zero MCMC proposals),\n"
        "- **(3) Full Native Rust `Sim 2.0` (`steps=10000`, `two_part_mdl=True`)** (`poly.rs` + Metropolis-accepted Coupled Parallel Tempering (`_psf`, Horner, Laurent split, radical merge) + Two-Part MDL).\n"
    )
    lines.append(
        "| Benchmark | Regime | Raw Chars (MDL) | (1) `SymPy cancel()+factor()` Chars / Time (MDL) | (2) `poly.rs` GCD/Sqf Only (`steps=0`) Chars / Time (MDL) | (3) **Full `Sim 2.0` (`poly.rs` + PT + MDL)** Chars / Time (MDL) | PT+MDL Gain over `poly.rs` |"
    )
    lines.append("|---|---|---:|---:|---:|---:|---:|")
    for r in records:
        raw = r["raw"]
        ab1 = r["ablation_1_sympy_cancel_factor"]
        ab2 = r["ablation_2_poly_rs_only_steps0"]
        ab3 = r["ablation_3_full_native_sim2"]
        raw_col = f"{raw['plain_len']:,} ({raw['sim_mdl_energy']:.1f})"
        e2 = ab2["sim_mdl_energy"]
        e3 = ab3["sim_mdl_energy"]
        if abs(e2 - e3) < 1e-6:
            gain_col = "0.0 (Solved at Step 0)"
        else:
            ratio = e2 / e3 if e3 > 0 else 1.0
            gain_col = f"**-{e2 - e3:.1f} MDL ({ratio:.2f}x)**"
        lines.append(
            f"| `{r['task_id']}` | `{r['regime']}` | {raw_col} | {_fmt_cell(ab1)} | {_fmt_cell(ab2)} | {_fmt_cell(ab3, bold=True)} | {gain_col} |"
        )

    lines.append("\n## 2. Full Comparison vs `sympy.simplify()` and Pre-Upgrade `Old Pure Sim`\n")
    lines.append(
        "| Benchmark | Raw Chars (MDL) | `sympy.simplify` Chars / Time (MDL) | Old Pure `Sim` Chars / Time (MDL) | **Full Native Rust `Sim 2.0`** Chars / Time (MDL) | Max Rel Err |"
    )
    lines.append("|---|---:|---:|---:|---:|---:|")
    for r in records:
        raw = r["raw"]
        sp_m = r["sympy_simplify"]
        old_m = r["old_pure_sim_baseline"]
        nat_m = r["ablation_3_full_native_sim2"]
        raw_col = f"{raw['plain_len']:,} ({raw['sim_mdl_energy']:.1f})"
        old_col = (
            "N/A (New 4D)"
            if old_m is None
            else f"{old_m['total_plain_len']:,} / {old_m['runtime_s']:.3f}s ({old_m['sim_mdl_energy']:.1f})"
        )
        err_col = f"{nat_m['max_rel_error']:.2e}"
        lines.append(
            f"| `{r['task_id']}` | {raw_col} | {_fmt_cell(sp_m)} | {old_col} | {_fmt_cell(nat_m, bold=True)} | {err_col} |"
        )

    lines.append("\n## 3. Discovered Formulas & Invented Auxiliary Coordinates\n")
    for r in records:
        ab1 = r["ablation_1_sympy_cancel_factor"]
        ab2 = r["ablation_2_poly_rs_only_steps0"]
        ab3 = r["ablation_3_full_native_sim2"]
        sp_m = r["sympy_simplify"]
        lines.append(f"### `{r['task_id']}` — {r['title']}")
        lines.append(f"- **Note**: {r['expected_note']}")
        if sp_m["status"] == "OK":
            sp_disp = sp_m["plain"] if len(sp_m["plain"]) <= 220 else sp_m["plain"][:217] + "..."
            lines.append(f"- **`sympy.simplify()`** (`{sp_m['runtime_s']:.3f}s`, len `{sp_m['total_plain_len']}`, MDL `{sp_m['sim_mdl_energy']}`): `{sp_disp}`")
        else:
            lines.append(f"- **`sympy.simplify()`**: `{sp_m['status']}`")
        if ab1["status"] == "OK":
            cf_disp = ab1["plain"] if len(ab1["plain"]) <= 220 else ab1["plain"][:217] + "..."
            lines.append(f"- **(1) `SymPy cancel()+factor()`** (`{ab1['runtime_s']:.3f}s`, len `{ab1['total_plain_len']}`, MDL `{ab1['sim_mdl_energy']}`): `{cf_disp}`")
        else:
            lines.append(f"- **(1) `SymPy cancel()+factor()`**: `{ab1['status']}`")
        p0_disp = ab2["plain"] if len(ab2["plain"]) <= 220 else ab2["plain"][:217] + "..."
        lines.append(
            f"- **(2) `poly.rs` GCD/Sqf Only (`steps=0`)** (`{ab2['runtime_s']:.3f}s`, len `{ab2['total_plain_len']}`, MDL `{ab2['sim_mdl_energy']}`): `{p0_disp}`"
        )
        lines.append(
            f"- **(3) Full Native Rust `Sim 2.0`** (`{ab3['runtime_s']:.3f}s`, body len `{ab3['body_plain_len']}`, total len `{ab3['total_plain_len']}`, MDL `{ab3['sim_mdl_energy']}`): "
            f"`{ab3['plain']}`" + (f" where `{ab3['dictionary']}`" if ab3["dictionary"] else "")
        )
        if r.get("native_universal_mdl"):
            u = r["native_universal_mdl"]
            lines.append(
                f"- **Full Native Rust `Sim 2.0` (`RissanenUniversalLoss`)** (`{u['runtime_s']:.3f}s`, `{u['universal_mdl_bits']}` bits): "
                f"`{u['plain']}`" + (f" where `{u['dictionary']}`" if u["dictionary"] else "")
            )
        lines.append("")

    md_path.write_text("\n".join(lines), encoding="utf-8")


def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    t_start = time.perf_counter()
    print("Building raw brute-force 2D/3D/4D Information Geometry tasks (ZERO intermediate simplify)...")
    tasks = build_tasks()
    print(f"Built {len(tasks)} tasks in {time.perf_counter() - t_start:.2f}s.\n")

    records: List[Dict[str, object]] = []
    for idx, task in enumerate(tasks, 1):
        print(f"[{idx:02d}/{len(tasks):02d}] Running {task.task_id} ({task.regime}) ...", flush=True)
        rec = evaluate_task(task, sympy_timeout_s=20, num_points=8)
        records.append(rec)
        raw = rec["raw"]
        ab1 = rec["ablation_1_sympy_cancel_factor"]
        ab2 = rec["ablation_2_poly_rs_only_steps0"]
        ab3 = rec["ablation_3_full_native_sim2"]
        cf_sum = (
            f"TIMEOUT ({ab1['runtime_s']:.1f}s)"
            if ab1["status"] != "OK"
            else f"E={ab1['sim_mdl_energy']} ({ab1['runtime_s']:.3f}s)"
        )
        print(
            f"       Raw E={raw['sim_mdl_energy']} | "
            f"(1) SymPy cancel+factor: {cf_sum} | "
            f"(2) poly.rs(steps=0): E={ab2['sim_mdl_energy']} ({ab2['runtime_s']:.3f}s) | "
            f"(3) Full Sim 2.0: E={ab3['sim_mdl_energy']} ({ab3['runtime_s']:.3f}s) | "
            f"err={ab3['max_rel_error']:.2e}",
            flush=True,
        )
        if ab3["dictionary"]:
            print(f"       Invented MDL dictionary: {ab3['dictionary']}", flush=True)

    total_wall = time.perf_counter() - t_start
    max_overall_err = max(
        max(
            r["ablation_2_poly_rs_only_steps0"]["max_rel_error"],
            r["ablation_3_full_native_sim2"]["max_rel_error"],
        )
        for r in records
    )
    assert max_overall_err < 1e-40, f"Expected max_rel_err < 1e-40, got {max_overall_err}"

    payload = {
        "experiment": "Out-of-Sample Pure Native Rust Sim 2.0 & 3-Way Ablation in Information Geometry",
        "total_benchmarks": len(records),
        "zero_sympy_simplification_in_sim": True,
        "all_numerically_verified_below_1e_40": all(
            r["ablation_2_poly_rs_only_steps0"]["verified_exact"]
            and r["ablation_3_full_native_sim2"]["verified_exact"]
            for r in records
        ),
        "max_rel_err_across_all_benchmarks": max_overall_err,
        "precision_digits": MP_DPS,
        "random_points_per_benchmark": 8,
        "sympy_timeout_seconds": 20,
        "total_wall_seconds": round(total_wall, 3),
        "benchmarks": records,
    }

    json_path = OUT_DIR / "results.json"
    md_path = OUT_DIR / "RESULTS.md"
    json_path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    write_markdown_report(records, md_path)
    print(f"\nSaved JSON results to {json_path}")
    print(f"Saved Markdown report to {md_path}")
    print(
        f"All {len(records)} benchmarks & ablations passed 50-digit verification "
        f"(max_rel_err = {max_overall_err:.2e} < 1e-40, total wall = {total_wall:.2f}s)."
    )


if __name__ == "__main__":
    main()
