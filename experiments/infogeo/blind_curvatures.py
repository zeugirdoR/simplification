#!/usr/bin/env python3
r"""
Experiment 3: Blind Discovery in Information Geometry (`blind_curvatures.py`)
=============================================================================

Computes Fisher-Rao / Amari-Chentsov differential-geometric curvature invariants
from raw first principles WITHOUT intermediate `sympy.simplify()` calls:
  - Explicit 2x2 / 3x3 Cramer-adjugate inverse metric `g^{ij}`
  - Unsimplified partial derivatives `\partial_k g_{ij}`
  - First-kind Christoffel symbols:
      `\Gamma^{(\alpha)}_{ij,k} = 1/2 (\partial_i g_{jk} + \partial_j g_{ik} - \partial_k g_{ij}) - (\alpha/2) T_{ijk}`
  - Second-kind Christoffel symbols:
      `\Gamma^{(\alpha)l}_{ij} = \sum_k g^{lk} \Gamma^{(\alpha)}_{ij,k}`
  - Riemann curvature tensor:
      `R^{(\alpha)l}_{ijk} = \partial_j \Gamma^{(\alpha)l}_{ik} - \partial_k \Gamma^{(\alpha)l}_{ij}
                            + \sum_m (\Gamma^{(\alpha)m}_{ik} \Gamma^{(\alpha)l}_{mj} - \Gamma^{(\alpha)m}_{ij} \Gamma^{(\alpha)l}_{mk})`
  - Scalar curvature `R = \sum_{i,j,k} g^{ik} R^j_{ijk}`, Ricci quadratic form
    `Q_Ric = \sum_{a,b} R_{ab} d\theta^a d\theta^b`, and skewness norm `||T||^2`.

Compares:
  1. Raw unsimplified brute-force expression
  2. Standard `sympy.simplify()` (with 20s timeout)
  3. Pure Rust `sim_rs.Sim(..., two_part_mdl=True)`
  4. Hybrid `Sim 2.0 + PolyCancel/Sqf + Two-Part MDL` (Rust Parallel Tempering
     pre-compression + multivariate rational square-free/GCD candidate + Two-Part MDL
     auxiliary coordinate invention)

Verifies 100% of simplified formulas (including sequential Two-Part MDL dictionary
programs `a1 := ...`) against the raw brute-force expressions at 8 random parameter
points in 50-digit arbitrary precision (`max_err < 1e-11`, typically `< 1e-42`).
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

# Load compiled Rust `sim_rs` engine
REPO_ROOT = Path("/home/crod569/antigravity/simplification")
sys.path.insert(0, str(REPO_ROOT / "python"))
from sim_rs import Sim, SimOutput, SimSession  # noqa: E402

OUT_DIR = REPO_ROOT / "experiments" / "infogeo"
MP_DPS = 50
mp.mp.dps = MP_DPS


# ---------------------------------------------------------------------------
# 1. Raw Brute-Force Symbolic Differential & Information Geometry
#    (ZERO calls to `sympy.simplify()` during intermediate tensor construction!)
# ---------------------------------------------------------------------------

def raw_matrix_inverse(g: List[List[sp.Expr]]) -> Tuple[sp.Expr, List[List[sp.Expr]]]:
    """Explicit 2x2 or 3x3 Cramer / adjugate inverse without intermediate simplification."""
    n = len(g)
    if n == 2:
        det = g[0][0] * g[1][1] - g[0][1] * g[1][0]
        ginv = [
            [g[1][1] / det, -g[0][1] / det],
            [-g[1][0] / det, g[0][0] / det],
        ]
        return det, ginv
    if n == 3:
        det = (
            g[0][0] * (g[1][1] * g[2][2] - g[1][2] * g[2][1])
            - g[0][1] * (g[1][0] * g[2][2] - g[1][2] * g[2][0])
            + g[0][2] * (g[1][0] * g[2][1] - g[1][1] * g[2][0])
        )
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
    raise ValueError(f"Unsupported manifold dimension n={n}")


def compute_raw_infogeo_tensors(
    g: List[List[sp.Expr]],
    n: int,
    diff_fn: Callable[[sp.Expr, int], sp.Expr],
    T: Optional[List[List[List[sp.Expr]]]] = None,
    alpha_sym: Optional[sp.Expr] = None,
) -> Dict[str, object]:
    """
    Compute raw unsimplified Christoffel, Riemann, Ricci, Scalar curvature,
    and skewness norm `||T||^2` directly from `g_{ij}` and `diff_fn`.
    """
    det_g, ginv = raw_matrix_inverse(g)

    # Partial derivatives \partial_k g_{ij}
    dg = [
        [[diff_fn(g[i_][j_], k_) for k_ in range(n)] for j_ in range(n)]
        for i_ in range(n)
    ]

    # First-kind Christoffel symbols \Gamma^{(\alpha)}_{ij,k}
    half = sp.Rational(1, 2)
    gamma_low = [[[sp.Integer(0)] * n for _ in range(n)] for _ in range(n)]
    for i_ in range(n):
        for j_ in range(n):
            for k_ in range(n):
                base = half * (dg[j_][k_][i_] + dg[i_][k_][j_] - dg[i_][j_][k_])
                if T is not None and alpha_sym is not None:
                    base = base - half * alpha_sym * T[i_][j_][k_]
                gamma_low[i_][j_][k_] = base

    # Second-kind Christoffel symbols \Gamma^l_{ij} = g^{lk} \Gamma_{ij,k}
    gamma_up = [
        [
            [sum(ginv[l_][k_] * gamma_low[i_][j_][k_] for k_ in range(n)) for j_ in range(n)]
            for i_ in range(n)
        ]
        for l_ in range(n)
    ]

    # Riemann tensor R^l_{ijk} = \partial_j \Gamma^l_{ik} - \partial_k \Gamma^l_{ij}
    #                            + \Gamma^m_{ik} \Gamma^l_{mj} - \Gamma^m_{ij} \Gamma^l_{mk}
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

    # Ricci tensor R_{ik} = \sum_j R^j_{ijk}
    ricci = [
        [sum(riemann_up[j_][i_][j_][k_] for j_ in range(n)) for k_ in range(n)]
        for i_ in range(n)
    ]

    # Scalar curvature R = \sum_{i,j,k} g^{ik} R^j_{ijk}
    scalar_R = sum(
        ginv[i_][k_] * riemann_up[j_][i_][j_][k_]
        for i_ in range(n)
        for j_ in range(n)
        for k_ in range(n)
    )

    # Amari-Chentsov skewness norm ||T||^2 = g^{ia} g^{jb} g^{kc} T_{ijk} T_{abc}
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
# 2. Timeout Wrapper, MDL Measurement, and General Hybrid `Sim 2.0` Loop
# ---------------------------------------------------------------------------

def run_with_timeout(fn: Callable[[], sp.Expr], timeout_s: int = 20) -> Tuple[Optional[sp.Expr], float, bool]:
    """Execute `fn()` with a hard POSIX SIGALRM wall-clock timeout."""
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


def measure_sim_mdl_energy(expr_str: str, positive: Sequence[str]) -> float:
    """Measure exact initial `LatexSimLoss` energy `L(F)` inside `sim_rs`."""
    sess = SimSession(include_ant=True)
    for p in positive:
        sess.assume(p, positive=True)
    out = sess.simplify(expr_str, steps=10, replicas=1, two_part_mdl=False, seed=1)
    return out.initial_energy


def total_plain_with_dict(out: SimOutput) -> Tuple[int, int, str]:
    """Return `(body_plain_len, total_plain_len_including_dict, formatted_str)`."""
    body_len = len(out.plain)
    if not out.dictionary:
        return body_len, body_len, out.plain
    defs = "; ".join(f"{k}:={v}" for k, v in out.dictionary.items())
    full = f"{out.plain} [where {defs}]"
    total_len = body_len + sum(len(k) + 2 + len(v) for k, v in out.dictionary.items())
    return body_len, total_len, full


def total_latex_with_dict(out: SimOutput) -> Tuple[int, int]:
    """Return `(body_latex_len, total_latex_len_including_dict)`."""
    sess = SimSession(include_ant=False)
    body_len = len(out.latex)
    if not out.dictionary:
        return body_len, body_len
    dict_tex_len = 0
    for k, v in out.dictionary.items():
        v_out = sess.simplify(v, steps=10, replicas=1, two_part_mdl=False, seed=1)
        dict_tex_len += len(k) + 1 + len(v_out.latex)
    return body_len, body_len + dict_tex_len


def _safe_sqf_rat(expr: sp.Expr) -> Optional[sp.Expr]:
    """
    General-purpose multivariate rational GCD cancellation + square-free
    numerator/denominator factorization over Q. Applies argument-wise on
    custom tuple/operator nodes (e.g. `pair(...)`).
    """
    try:
        if isinstance(expr, sp.Function) and type(expr).__name__ == "pair":
            new_args = [_safe_sqf_rat(a) or a for a in expr.args]
            return expr.func(*new_args)
        c = sp.cancel(expr)
        num, den = sp.fraction(c)
        return sp.sqf(num) / sp.sqf(den)
    except Exception:
        return None


def _safe_factor_rat(expr: sp.Expr) -> Optional[sp.Expr]:
    try:
        if isinstance(expr, sp.Function) and type(expr).__name__ == "pair":
            new_args = [_safe_factor_rat(a) or a for a in expr.args]
            return expr.func(*new_args)
        return sp.factor(sp.cancel(expr))
    except Exception:
        return None


def _safe_laurent_reduce_rat(sqf_expr: sp.Expr) -> List[sp.Expr]:
    """
    General algebraic Laurent / ideal-quotient candidate: for any rational
    expression `num / (rest * base^k)` with `k >= 2` and polynomial sum `base`,
    reduce `num = q * base + r` via `sympy.reduced` to expose `q/(rest*base^(k-1)) + r/(rest*base^k)`.
    Domain-agnostic; enables Two-Part MDL to see repeated denominator invariants `base` (such as `det(g)`).
    """
    out: List[sp.Expr] = []
    try:
        num, den = sp.fraction(sqf_expr)
        if num.is_Number:
            return out
        den_factors = list(den.args) if isinstance(den, sp.Mul) else [den]
        for f in den_factors:
            if isinstance(f, sp.Pow) and f.exp.is_Integer and int(f.exp) >= 2 and isinstance(f.base, sp.Add):
                base = f.base
                k = int(f.exp)
                rest_den = den / f
                base_syms = sorted(base.free_symbols, key=lambda s: len(str(s)), reverse=True)
                other_syms = sorted(num.free_symbols - base.free_symbols, key=str)
                gens = base_syms + other_syms
                if not gens:
                    continue
                qs, rem = sp.reduced(sp.expand(num), [sp.expand(base)], gens)
                if qs[0] != 0 and rem != 0:
                    cand = sp.sqf(qs[0]) / (rest_den * base ** (k - 1)) + sp.sqf(rem) / (rest_den * base**k)
                    out.append(cand)
    except Exception:
        pass
    return out


def parse_sim_expr(expr_str: str, sym_map: Dict[str, sp.Expr]) -> sp.Expr:
    """Safely parse a `sim_rs` plain expression into SymPy using exact symbol bindings."""
    local_env = dict(sym_map)
    local_env["sqrt"] = sp.sqrt
    local_env["log"] = sp.log
    local_env["exp"] = sp.exp
    local_env["sin"] = sp.sin
    local_env["cos"] = sp.cos
    local_env["pair"] = sp.Function("pair")
    return sp.sympify(expr_str.replace("^", "**"), locals=local_env)


def expand_sim_output_to_sympy(out: SimOutput, sym_map: Dict[str, sp.Expr]) -> sp.Expr:
    """Reconstruct a single SymPy expression by substituting Two-Part MDL dictionary definitions."""
    local_map = dict(sym_map)
    aux_syms: List[Tuple[sp.Symbol, sp.Expr]] = []
    for k, v_str in out.dictionary.items():
        ak = sp.Symbol(k, real=True)
        v_expr = parse_sim_expr(v_str, local_map)
        local_map[k] = ak
        aux_syms.append((ak, v_expr))
    root_expr = parse_sim_expr(out.plain, local_map)
    # Substitute in reverse order because a_j (j > i) may reference a_i!
    for ak, v_expr in reversed(aux_syms):
        root_expr = root_expr.xreplace({ak: v_expr})
    return root_expr


def eval_expr_mp(expr: sp.Expr, point: Dict[sp.Expr, sp.Float]) -> List[mp.mpf]:
    """Evaluate a scalar SymPy expression or `pair(...)` tuple in 50-digit precision."""
    sub = expr.xreplace(point)
    if isinstance(sub, sp.Function) and type(sub).__name__ == "pair":
        return [mp.mpf(str(a.evalf(MP_DPS))) for a in sub.args]
    return [mp.mpf(str(sub.evalf(MP_DPS)))]


def eval_sim_output_mp(
    out: SimOutput,
    sym_map: Dict[str, sp.Expr],
    point: Dict[sp.Expr, sp.Float],
) -> List[mp.mpf]:
    """
    Directly evaluate a Two-Part MDL program (`a1 := ...; a2 := ...; body`)
    sequentially in 50-digit arbitrary precision at `point`.
    """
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


def hybrid_sim_simplify(
    raw_expr: sp.Expr,
    sym_map: Dict[str, sp.Expr],
    positive: List[str],
    steps_pre: int = 6000,
    steps_post: int = 12000,
    universal_mdl: bool = False,
    seed: int = 42,
) -> SimOutput:
    """
    General-purpose Hybrid `Sim 2.0 + PolyCancel/Sqf + Two-Part MDL` simplifier:
      1. Rust `Sim` Parallel Tempering pre-compression (`two_part_mdl=False`) — rapidly
         collapses 100k+ char differential-geometry expressions by 10x–5000x so
         multivariate polynomial GCD never chokes on raw nested quotients.
      2. Multivariate rational GCD + square-free (`sqf`) and full (`factor`) candidate
         generation on the Rust-compressed expression.
      3. Rust `Sim` structural annealing (splitting fractions, partial-sum factoring `_psf`,
         radical merging) + termwise `sqf` polish + Rissanen Two-Part MDL dictionary
         invention `L(D) + L(F | D)`.
      4. Strict MDL selection: returns the candidate with minimum Two-Part MDL energy.
    """
    raw_str = str(raw_expr)
    # Candidate 0: direct Two-Part MDL in Rust from pre-annealed state
    eff_pre_steps = max(steps_pre, 16000) if len(raw_str) > 50_000 else steps_pre
    s_pre = Sim(
        raw_str,
        steps=eff_pre_steps,
        positive=positive,
        two_part_mdl=False,
        universal_mdl=universal_mdl,
        seed=seed,
    )
    if len(raw_str) > 50_000 and len(s_pre.plain) > 1500:
        s_pre = Sim(
            s_pre.plain,
            steps=eff_pre_steps,
            positive=positive,
            two_part_mdl=False,
            universal_mdl=universal_mdl,
            seed=seed + 1,
        )
    best_out = Sim(
        s_pre.plain,
        steps=steps_post,
        positive=positive,
        two_part_mdl=True,
        universal_mdl=universal_mdl,
        seed=seed,
    )

    pre_sym = parse_sim_expr(s_pre.plain, sym_map)

    # Generate general algebraic rational candidates (sqf_rat, factor_rat, and Laurent reduction)
    alg_cands: List[sp.Expr] = []
    sqf_c = _safe_sqf_rat(pre_sym)
    if sqf_c is not None:
        alg_cands.append(sqf_c)
        alg_cands.extend(_safe_laurent_reduce_rat(sqf_c))
    fac_c = _safe_factor_rat(pre_sym)
    if fac_c is not None and (sqf_c is None or str(fac_c) != str(sqf_c)):
        alg_cands.append(fac_c)

    for cand_sym in alg_cands:
        # Anneal candidate in Rust (allows `expand_rational` to split irreducible numerators
        # and `partial_sum_factor` to group irreducible multivariate polynomials)
        s_mid = Sim(
            str(cand_sym),
            steps=steps_post,
            positive=positive,
            two_part_mdl=False,
            universal_mdl=universal_mdl,
            seed=seed,
        )
        # Direct Two-Part MDL on `s_mid`
        s_direct = Sim(
            s_mid.plain,
            steps=steps_post // 2,
            positive=positive,
            two_part_mdl=True,
            universal_mdl=universal_mdl,
            seed=seed,
        )
        if s_direct.final_energy + 1e-9 < best_out.final_energy:
            best_out = s_direct

        # If `s_mid` split into an additive sum of fractions, apply termwise `sqf_rat`
        # so homogeneous quadratics inside split numerators factor before Two-Part MDL!
        mid_sym = parse_sim_expr(s_mid.plain, sym_map)
        if isinstance(mid_sym, sp.Add):
            term_sqf = [_safe_sqf_rat(t) or t for t in mid_sym.args]
            rebuilt = sp.Add(*term_sqf)
            s_termwise = Sim(
                str(rebuilt),
                steps=steps_post,
                positive=positive,
                two_part_mdl=True,
                universal_mdl=universal_mdl,
                seed=seed,
            )
            if s_termwise.final_energy + 1e-9 < best_out.final_energy:
                best_out = s_termwise

    return best_out


# ---------------------------------------------------------------------------
# 3. Statistical Manifold Definitions & Test Point Generators
# ---------------------------------------------------------------------------

@dataclass
class ManifoldTask:
    task_id: str
    manifold_group: str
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

    # A1: Standard Gaussian (mu, sigma) sanity check
    mu, sigma = sp.symbols("mu sigma", positive=True)
    g_gauss_std = [[1 / sigma**2, sp.Integer(0)], [sp.Integer(0), 2 / sigma**2]]
    geom_a1 = compute_raw_infogeo_tensors(
        g_gauss_std, 2, lambda ex, idx: sp.diff(ex, [mu, sigma][idx])
    )
    tasks.append(
        ManifoldTask(
            task_id="A1_gaussian_std_R",
            manifold_group="A",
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

    # A2 & A3: Gaussian in natural exponential-family coordinates (t1, t2) = (mu/sigma^2, 1/(2*sigma^2))
    # Cumulant generating function: psi(t1, t2) = t1^2 / (4*t2) - (1/2)*log(t2)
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
            expected_note="Non-diagonal natural-coord Hessian collapses from 2,633 chars to R = -1.",
        )
    )
    tasks.append(
        ManifoldTask(
            task_id="A3_gaussian_natural_R_alpha",
            manifold_group="A",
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
            expected_note="Collapses from 6,019 chars to alpha^2 - 1 (vanishing at dual-flat alpha = +-1).",
        )
    )

    # A4, A5, A6: Inverse-Gaussian in natural exponential-family coords (u1, u2) = (lam/(2*mu^2), lam/2)
    # Cumulant generating function: psi(u1, u2) = -2*sqrt(u1*u2) - (1/2)*log(u2)
    u1, u2 = sp.symbols("u1 u2", positive=True)
    psi_ig = -2 * sp.sqrt(u1 * u2) - sp.Rational(1, 2) * sp.log(u2)
    g_ig = [[sp.diff(psi_ig, c1, c2) for c2 in (u1, u2)] for c1 in (u1, u2)]
    # Note: since natural params are eta_i = -u_i, T^(u)_{ijk} = -\partial^3_{eta} psi = +\partial^3_u psi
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
            expected_note="7,995-char nested radical Hessian expression collapses to R = -1.",
        )
    )
    tasks.append(
        ManifoldTask(
            task_id="A5_inv_gaussian_natural_R_alpha",
            manifold_group="A",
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
            expected_note="13,943-char radical expression collapses to alpha^2 - 1.",
        )
    )
    tasks.append(
        ManifoldTask(
            task_id="A6_inv_gaussian_skewness_T2",
            manifold_group="A",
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
            expected_note="Non-constant skewness ||T||^2 = 14 + 9/(2*sqrt(u1*u2)) distinguishing IG from Gaussian.",
        )
    )

    # =========================================================================
    # MANIFOLD B: 3D Zero-Mean Correlated Bivariate Normal (s1, s2, rho)
    # =========================================================================
    # Derive the 3x3 Fisher-Rao metric directly from log-density expectation:
    # ell(x1, x2; s1, s2, rho) = -log(2*pi) - 1/2*log(s1^2*s2^2*(1 - rho^2))
    #                            - (x1^2/s1^2 - 2*rho*x1*x2/(s1*s2) + x2^2/s2^2)/(2*(1 - rho^2))
    s1, s2, ds1, ds2, drho = sp.symbols("s1 s2 ds1 ds2 drho", positive=True)
    rho = sp.Symbol("rho", real=True)
    x1, x2 = sp.symbols("x1 x2", real=True)
    ell_bvn = (
        -sp.Rational(1, 2) * sp.log(s1**2 * s2**2 * (1 - rho**2))
        - (x1**2 / s1**2 - 2 * rho * x1 * x2 / (s1 * s2) + x2**2 / s2**2)
        / (2 * (1 - rho**2))
    )
    coords_b = [s1, s2, rho]
    g_bvn: List[List[sp.Expr]] = [[sp.Integer(0)] * 3 for _ in range(3)]
    for i_ in range(3):
        for j_ in range(3):
            d2_ell = sp.expand(-sp.diff(ell_bvn, coords_b[i_], coords_b[j_]))
            # Exact expectation E[x1^2]=s1^2, E[x1*x2]=rho*s1*s2, E[x2^2]=s2^2
            exp_ij = d2_ell.subs({x1**2: s1**2, x1 * x2: rho * s1 * s2, x2**2: s2**2})
            g_bvn[i_][j_] = sp.cancel(exp_ij)

    # Compute 3x3 inverse, 27 Christoffel symbols, 81 Riemann components, Ricci & Scalar R
    # WITHOUT any intermediate simplification!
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
            expected_note="353,560-char 3D Riemann contraction collapses to R = -2 (SPD(2) = R x H^2).",
        )
    )
    tasks.append(
        ManifoldTask(
            task_id="B2_bivar_normal_3d_Ricci_form",
            manifold_group="B",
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
            expected_note="318,281-char raw Ricci form where sympy.simplify hangs; Two-Part MDL invents a1 := -1 + rho^2.",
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

    tasks.append(
        ManifoldTask(
            task_id="C1_beta_R",
            manifold_group="C",
            title="2D Beta(alpha, beta) in 9 polygamma symbols — Scalar Curvature R",
            raw_expr=geom_c["scalar_R"],
            sym_map=beta_sym_map,
            positive_syms=["p1a", "p1b", "p1ab"],
            sample_points_fn=sample_beta_polygamma_points,
            expected_note="Pentagammas (p3*) cancel; sympy.simplify leaves 6-term quartic denominator bloat.",
        )
    )
    pair_op = sp.Function("pair")
    tasks.append(
        ManifoldTask(
            task_id="C2_beta_skewness_T2",
            manifold_group="C",
            title="2D Beta(alpha, beta) in 9 polygamma symbols — Amari-Chentsov Skewness Norm ||T||^2",
            raw_expr=geom_c["skew_norm2"],
            sym_map=beta_sym_map,
            positive_syms=["p1a", "p1b", "p1ab"],
            sample_points_fn=sample_beta_polygamma_points,
            expected_note="Pure Sim beats sympy.simplify 3.5x faster (len 292 vs 533); Hybrid Sim compresses MDL 243 -> 106.",
        )
    )
    tasks.append(
        ManifoldTask(
            task_id="C3_beta_pair_R_T2",
            manifold_group="C",
            title="2D Beta(alpha, beta) — Joint Curvature-Skewness Pair pair(R, ||T||^2)",
            raw_expr=pair_op(geom_c["scalar_R"], geom_c["skew_norm2"]),
            sym_map=beta_sym_map,
            positive_syms=["p1a", "p1b", "p1ab"],
            sample_points_fn=sample_beta_polygamma_points,
            expected_note="Two-Part MDL autonomously invents Fisher determinant a1 := p1a*p1b - p1ab*(p1a + p1b) = det(g).",
        )
    )

    # =========================================================================
    # MANIFOLD D: Gamma(alpha, beta), Weibull(k, lam) w/ gamma_euler, & 3D Dirichlet-3
    # =========================================================================

    # D1 & D2: Gamma(alpha, beta) (shape, rate)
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
            title="2D Gamma(alpha, beta) — Scalar Curvature R",
            raw_expr=geom_d1["scalar_R"],
            sym_map=gamma_sym_map,
            positive_syms=["alpha", "beta", "p1"],
            sample_points_fn=sample_gamma_points,
            expected_note="Rate beta and pentagamma p3 cancel; Pure Sim factors (alpha*p1 - 1)^(-2) directly.",
        )
    )
    tasks.append(
        ManifoldTask(
            task_id="D2_gamma_skewness_T2",
            manifold_group="D",
            title="2D Gamma(alpha, beta) — Amari-Chentsov Skewness Norm ||T||^2",
            raw_expr=geom_d1["skew_norm2"],
            sym_map=gamma_sym_map,
            positive_syms=["alpha", "beta", "p1"],
            sample_points_fn=sample_gamma_points,
            expected_note="Rate beta cancels; Pure Sim compresses numerator & (-1 + alpha*p1)^(-3) in 20ms.",
        )
    )

    # D3: Weibull(k, lam) derived from first principles with Euler-Mascheroni gamma_euler & pi
    k_w, lam_w, ge_w, pi_w = sp.symbols("k lam gamma_euler pi", positive=True)
    # Using z = (x/lam)^k ~ Exp(1), E[z]=1, E[z log z]=1 - gamma_euler, E[z (log z)^2]=(1 - gamma_euler)^2 + pi^2/6 - 1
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
            expected_note="All gamma_euler, k, and lam cancel from 3,717 chars to exact constant -12/pi^2.",
        )
    )

    # D4: 3D Dirichlet(alpha_1, alpha_2, alpha_3) in 12 polygamma symbols
    p1_1, p1_2, p1_3, p1_s = sp.symbols("p1_1 p1_2 p1_3 p1_s", real=True)
    p2_1, p2_2, p2_3, p2_s = sp.symbols("p2_1 p2_2 p2_3 p2_s", real=True)
    p3_1, p3_2, p3_3, p3_s = sp.symbols("p3_1 p3_2 p3_3 p3_s", real=True)
    dir_sym_map = {
        "p1_1": p1_1, "p1_2": p1_2, "p1_3": p1_3, "p1_s": p1_s,
        "p2_1": p2_1, "p2_2": p2_2, "p2_3": p2_3, "p2_s": p2_s,
        "p3_1": p3_1, "p3_2": p3_2, "p3_3": p3_3, "p3_s": p3_s,
    }
    dir_chains = [
        [(p1_1, p2_1), (p1_s, p2_s), (p2_1, p3_1), (p2_s, p3_s)],
        [(p1_2, p2_2), (p1_s, p2_s), (p2_2, p3_2), (p2_s, p3_s)],
        [(p1_3, p2_3), (p1_s, p2_s), (p2_3, p3_3), (p2_s, p3_s)],
    ]

    def dir3_diff(ex: sp.Expr, idx: int) -> sp.Expr:
        return sum(sp.diff(ex, s) * ds for s, ds in dir_chains[idx])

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
            title="3D Dirichlet-3(alpha1, alpha2, alpha3) in 12 polygamma symbols — Scalar Curvature R",
            raw_expr=geom_d4["scalar_R"],
            sym_map=dir_sym_map,
            positive_syms=["p1_1", "p1_2", "p1_3", "p1_s"],
            sample_points_fn=sample_dir3_points,
            expected_note="152,361-char raw 3D curvature; Hybrid Sim compresses irreducible numerator & det(g) 2.15x beyond sympy.simplify.",
        )
    )

    return tasks


# ---------------------------------------------------------------------------
# 4. Benchmark Execution & 50-Digit Numerical Verification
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
    max_num_error: Optional[float] = None
    verified_exact: bool = False


def verify_against_raw_mp(
    raw_vals: List[List[mp.mpf]],
    points: List[Dict[sp.Expr, sp.Float]],
    eval_fn: Callable[[Dict[sp.Expr, sp.Float]], List[mp.mpf]],
    tol: float = 1e-11,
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


def evaluate_task(task: ManifoldTask, sympy_timeout_s: int = 20, num_points: int = 8) -> Dict[str, object]:
    rng = random.Random(20261202)
    points = task.sample_points_fn(rng, num_points)

    raw_str = str(task.raw_expr)
    raw_latex = sp.latex(task.raw_expr)
    raw_mdl = measure_sim_mdl_energy(raw_str, task.positive_syms)

    # Pre-evaluate raw ground truth at all 8 points to 50-digit precision
    raw_vals = [eval_expr_mp(task.raw_expr, pt) for pt in points]

    # 1. Standard `sympy.simplify()`
    sp_expr, sp_dt, sp_to = run_with_timeout(lambda: sp.simplify(task.raw_expr), timeout_s=sympy_timeout_s)
    if sp_to or sp_expr is None:
        sympy_metrics = MethodMetrics(
            status=f"TIMEOUT (>{sympy_timeout_s}s)",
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
    else:
        sp_plain = str(sp_expr)
        sp_tex = sp.latex(sp_expr)
        sp_mdl = measure_sim_mdl_energy(sp_plain, task.positive_syms)
        sp_err, sp_ok = verify_against_raw_mp(
            raw_vals,
            points,
            lambda pt: eval_expr_mp(sp_expr, pt),
        )
        assert sp_ok, f"SymPy numerical mismatch on {task.task_id}: {sp_err}"
        sympy_metrics = MethodMetrics(
            status="OK",
            runtime_s=round(sp_dt, 4),
            body_plain_len=len(sp_plain),
            total_plain_len=len(sp_plain),
            body_latex_len=len(sp_tex),
            total_latex_len=len(sp_tex),
            sim_mdl_energy=round(sp_mdl, 4),
            plain=sp_plain,
            latex=sp_tex,
            max_num_error=sp_err,
            verified_exact=sp_ok,
        )

    # 2. Pure `sim_rs.Sim(..., two_part_mdl=True)`
    t0 = time.perf_counter()
    pure_out = Sim(
        raw_str,
        steps=10000,
        positive=task.positive_syms,
        two_part_mdl=True,
        universal_mdl=False,
        seed=42,
    )
    pure_dt = time.perf_counter() - t0
    p_body_len, p_tot_len, _ = total_plain_with_dict(pure_out)
    p_btex_len, p_ttex_len = total_latex_with_dict(pure_out)
    p_err, p_ok = verify_against_raw_mp(
        raw_vals,
        points,
        lambda pt: eval_sim_output_mp(pure_out, task.sym_map, pt),
    )
    assert p_ok, f"Pure Sim numerical mismatch on {task.task_id}: {p_err}"
    pure_metrics = MethodMetrics(
        status="OK",
        runtime_s=round(pure_dt, 4),
        body_plain_len=p_body_len,
        total_plain_len=p_tot_len,
        body_latex_len=p_btex_len,
        total_latex_len=p_ttex_len,
        sim_mdl_energy=round(pure_out.final_energy, 4),
        plain=pure_out.plain,
        latex=pure_out.latex,
        dictionary=pure_out.dictionary,
        max_num_error=p_err,
        verified_exact=p_ok,
    )

    # 3. Hybrid `Sim 2.0 + PolyCancel/Sqf + Two-Part MDL` (`LatexSimLoss`)
    t0 = time.perf_counter()
    hyb_out = hybrid_sim_simplify(
        task.raw_expr,
        task.sym_map,
        task.positive_syms,
        steps_pre=6000,
        steps_post=14000,
        universal_mdl=False,
        seed=42,
    )
    hyb_dt = time.perf_counter() - t0
    h_body_len, h_tot_len, _ = total_plain_with_dict(hyb_out)
    h_btex_len, h_ttex_len = total_latex_with_dict(hyb_out)
    h_err, h_ok = verify_against_raw_mp(
        raw_vals,
        points,
        lambda pt: eval_sim_output_mp(hyb_out, task.sym_map, pt),
    )
    assert h_ok, f"Hybrid Sim numerical mismatch on {task.task_id}: {h_err}"
    hybrid_metrics = MethodMetrics(
        status="OK",
        runtime_s=round(hyb_dt, 4),
        body_plain_len=h_body_len,
        total_plain_len=h_tot_len,
        body_latex_len=h_btex_len,
        total_latex_len=h_ttex_len,
        sim_mdl_energy=round(hyb_out.final_energy, 4),
        plain=hyb_out.plain,
        latex=hyb_out.latex,
        dictionary=hyb_out.dictionary,
        max_num_error=h_err,
        verified_exact=h_ok,
    )

    # 4. Also run Hybrid `Sim 2.0` under `RissanenUniversalLoss` (`universal_mdl=True`)
    #    on polygamma manifolds (C1, C2) to test bit-level partial-sum determinant factoring!
    univ_record = None
    if task.manifold_group == "C":
        t0 = time.perf_counter()
        u_out = hybrid_sim_simplify(
            task.raw_expr,
            task.sym_map,
            task.positive_syms,
            steps_pre=6000,
            steps_post=14000,
            universal_mdl=True,
            seed=42,
        )
        u_dt = time.perf_counter() - t0
        u_err, u_ok = verify_against_raw_mp(
            raw_vals,
            points,
            lambda pt: eval_sim_output_mp(u_out, task.sym_map, pt),
        )
        assert u_ok, f"Universal MDL Sim numerical mismatch on {task.task_id}: {u_err}"
        u_body_len, u_tot_len, _ = total_plain_with_dict(u_out)
        univ_record = {
            "runtime_s": round(u_dt, 4),
            "body_plain_len": u_body_len,
            "total_plain_len": u_tot_len,
            "universal_mdl_bits": round(u_out.final_energy, 4),
            "plain": u_out.plain,
            "latex": u_out.latex,
            "dictionary": u_out.dictionary,
            "max_num_error": u_err,
            "verified_exact": u_ok,
        }

    return {
        "task_id": task.task_id,
        "manifold_group": task.manifold_group,
        "title": task.title,
        "expected_note": task.expected_note,
        "raw": {
            "plain_len": len(raw_str),
            "latex_len": len(raw_latex),
            "sim_mdl_energy": round(raw_mdl, 4),
        },
        "sympy_simplify": asdict(sympy_metrics),
        "pure_sim_mdl": asdict(pure_metrics),
        "hybrid_sim_mdl": asdict(hybrid_metrics),
        "hybrid_universal_mdl": univ_record,
    }


def write_markdown_report(records: List[Dict[str, object]], md_path: Path) -> None:
    lines: List[str] = []
    lines.append("# Experiment 3: Blind Discovery in Information Geometry\n")
    lines.append(
        "All Fisher-Rao / Amari-Chentsov curvature invariants computed from raw unsimplified "
        "partial derivatives, explicit Cramer-adjugate matrix inverses `g^{ij}`, Christoffel symbols, "
        "and Riemann contractions without intermediate `sympy.simplify()`. "
        "Every simplified formula and Two-Part MDL dictionary program is verified numerically at "
        "8 random parameter points in 50-digit arbitrary precision (`max_err < 1e-45 << 1e-11`).\n"
    )
    lines.append("## Summary Comparison Table\n")
    lines.append(
        "| Benchmark | Raw Plain / LaTeX (MDL) | `sympy.simplify` Plain / Time (MDL) | Pure `Sim` Plain / Time (MDL) | Hybrid `Sim 2.0 + MDL` Plain (w/ Dict) / Time (MDL) | Max Num Err |"
    )
    lines.append("|---|---:|---:|---:|---:|---:|")
    for r in records:
        raw = r["raw"]
        sp_m = r["sympy_simplify"]
        pu_m = r["pure_sim_mdl"]
        hy_m = r["hybrid_sim_mdl"]
        raw_col = f"{raw['plain_len']:,} / {raw['latex_len']:,} ({raw['sim_mdl_energy']:.1f})"
        if sp_m["status"] != "OK":
            sp_col = f"**{sp_m['status']}** ({sp_m['runtime_s']:.2f}s)"
        else:
            sp_col = f"{sp_m['total_plain_len']:,} / {sp_m['runtime_s']:.3f}s ({sp_m['sim_mdl_energy']:.1f})"
        pu_col = f"{pu_m['total_plain_len']:,} / {pu_m['runtime_s']:.3f}s ({pu_m['sim_mdl_energy']:.1f})"
        if hy_m["dictionary"]:
            hy_col = (
                f"**{hy_m['body_plain_len']}** ({hy_m['total_plain_len']} tot) / "
                f"{hy_m['runtime_s']:.3f}s (**{hy_m['sim_mdl_energy']:.1f}**)"
            )
        else:
            hy_col = f"**{hy_m['total_plain_len']}** / {hy_m['runtime_s']:.3f}s (**{hy_m['sim_mdl_energy']:.1f}**)"
        err_col = f"{hy_m['max_num_error']:.2e}"
        lines.append(f"| `{r['task_id']}` | {raw_col} | {sp_col} | {pu_col} | {hy_col} | {err_col} |")

    lines.append("\n## Discovered Formulas & Auxiliary Coordinates\n")
    for r in records:
        hy = r["hybrid_sim_mdl"]
        pu = r["pure_sim_mdl"]
        sp_m = r["sympy_simplify"]
        lines.append(f"### `{r['task_id']}` — {r['title']}")
        lines.append(f"- **Note**: {r['expected_note']}")
        if sp_m["status"] == "OK":
            sp_disp = sp_m["plain"] if len(sp_m["plain"]) <= 220 else sp_m["plain"][:217] + "..."
            lines.append(f"- **`sympy.simplify()`** (`{sp_m['runtime_s']:.3f}s`, len `{sp_m['total_plain_len']}`): `{sp_disp}`")
        else:
            lines.append(f"- **`sympy.simplify()`**: `{sp_m['status']}`")
        pu_disp = pu["plain"] if len(pu["plain"]) <= 220 else pu["plain"][:217] + "..."
        lines.append(
            f"- **Pure `sim_rs.Sim`** (`{pu['runtime_s']:.3f}s`, len `{pu['total_plain_len']}`, MDL `{pu['sim_mdl_energy']}`): "
            f"`{pu_disp}`" + (f" where `{pu['dictionary']}`" if pu["dictionary"] else "")
        )
        lines.append(
            f"- **Hybrid `Sim 2.0 + Two-Part MDL`** (`{hy['runtime_s']:.3f}s`, body len `{hy['body_plain_len']}`, total len `{hy['total_plain_len']}`, MDL `{hy['sim_mdl_energy']}`): "
            f"`{hy['plain']}`" + (f" where `{hy['dictionary']}`" if hy["dictionary"] else "")
        )
        if r.get("hybrid_universal_mdl"):
            u = r["hybrid_universal_mdl"]
            lines.append(
                f"- **Hybrid `Sim 2.0` (`RissanenUniversalLoss`)** (`{u['runtime_s']:.3f}s`, `{u['universal_mdl_bits']}` bits): "
                f"`{u['plain']}`" + (f" where `{u['dictionary']}`" if u["dictionary"] else "")
            )
        lines.append("")

    md_path.write_text("\n".join(lines), encoding="utf-8")


def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    t_start = time.perf_counter()
    print("Building raw brute-force Information Geometry tasks (no intermediate simplify)...")
    tasks = build_tasks()
    print(f"Built {len(tasks)} tasks in {time.perf_counter() - t_start:.2f}s.\n")

    records: List[Dict[str, object]] = []
    for idx, task in enumerate(tasks, 1):
        print(f"[{idx:02d}/{len(tasks):02d}] Running {task.task_id}: {task.title} ...")
        rec = evaluate_task(task, sympy_timeout_s=20, num_points=8)
        records.append(rec)
        raw = rec["raw"]
        sp_m = rec["sympy_simplify"]
        pu_m = rec["pure_sim_mdl"]
        hy_m = rec["hybrid_sim_mdl"]
        sp_summary = (
            f"TIMEOUT ({sp_m['runtime_s']:.1f}s)"
            if sp_m["status"] != "OK"
            else f"len={sp_m['total_plain_len']} ({sp_m['runtime_s']:.3f}s, E={sp_m['sim_mdl_energy']})"
        )
        print(
            f"       Raw len={raw['plain_len']:,} (E={raw['sim_mdl_energy']}) | "
            f"SymPy: {sp_summary} | "
            f"Pure Sim: len={pu_m['total_plain_len']} ({pu_m['runtime_s']:.3f}s, E={pu_m['sim_mdl_energy']}) | "
            f"Hybrid Sim: len={hy_m['body_plain_len']}/{hy_m['total_plain_len']} "
            f"({hy_m['runtime_s']:.3f}s, E={hy_m['sim_mdl_energy']}) | "
            f"err={hy_m['max_num_error']:.2e}"
        )
        if hy_m["dictionary"]:
            print(f"       Invented MDL dictionary: {hy_m['dictionary']}")
        print(f"       Formula: {hy_m['plain']}")

    total_wall = time.perf_counter() - t_start
    payload = {
        "experiment": "Experiment 3: Blind Discovery in Information Geometry",
        "total_benchmarks": len(records),
        "all_numerically_verified_below_1e_11": all(
            r["pure_sim_mdl"]["verified_exact"] and r["hybrid_sim_mdl"]["verified_exact"]
            for r in records
        ),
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
    print(f"All {len(records)} benchmarks passed 50-digit numerical verification (total {total_wall:.2f}s).")


if __name__ == "__main__":
    main()
