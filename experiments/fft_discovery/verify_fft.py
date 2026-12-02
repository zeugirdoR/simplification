#!/usr/bin/env python3
"""
Independent 50-digit `mpmath` + `numpy.fft.fft` + exact `sympy` Z[w_N] verifier
for all straight-line DAG programs emitted in `results.json`.
"""

import json
import os
import random
import sys
import mpmath as mp
import numpy as np
import sympy as sp

mp.mp.dps = 60  # 60 decimal digits -> errors well below 1e-55 (< 1e-45 threshold)


def execute_dag_mpmath(dag: dict, x_vec: list) -> list:
    n_in = dag["num_inputs"]
    cyc_n = dag["cyc_n"]
    assert len(x_vec) == n_in

    # Primitive root w_N = exp(-2 * pi * j / N) matching numpy.fft.fft convention
    theta = -2 * mp.pi / mp.mpf(cyc_n)
    w_n = mp.mpc(mp.cos(theta), mp.sin(theta))
    neg_i = mp.mpc(0, -1)

    wires = {j: x_vec[j] for j in range(n_in)}

    for step_idx, op in enumerate(dag["ops"]):
        kind = op["op"]
        out = op["out"]
        assert out not in wires, f"duplicate wire definition w{out} at step {step_idx}"
        if kind == "add":
            lhs, rhs = op["lhs"], op["rhs"]
            assert lhs < out and rhs < out
            wires[out] = wires[lhs] + wires[rhs]
        elif kind == "sub":
            lhs, rhs = op["lhs"], op["rhs"]
            assert lhs < out and rhs < out
            wires[out] = wires[lhs] - wires[rhs]
        elif kind == "neg":
            src = op["src"]
            assert src < out
            wires[out] = -wires[src]
        elif kind == "mul_neg_i":
            src = op["src"]
            assert src < out
            assert cyc_n % 4 == 0, f"mul_neg_i invalid for cyc_n={cyc_n}"
            # Pure real/imag swap+negate: (a + b*i)*(-i) = b - a*i
            val = wires[src]
            wires[out] = mp.mpc(val.imag, -val.real)
            assert abs(wires[out] - neg_i * val) < mp.mpf("1e-55")
        elif kind == "mul_twiddle":
            src, exp = op["src"], op["exp"]
            assert src < out
            # Ensure trivial +-1 and +-i are NOT disguised as mul_twiddle
            assert exp != 0
            if cyc_n % 2 == 0:
                assert exp != cyc_n // 2
            if cyc_n % 4 == 0:
                assert exp not in (cyc_n // 4, 3 * cyc_n // 4)
            wires[out] = (w_n ** exp) * wires[src]
        elif kind == "mul_cyclotomic":
            src, coeffs = op["src"], op["coeffs"]
            assert src < out
            assert any(c != 0 for c in coeffs[1:]), f"pure integer {coeffs} forbidden as mul_cyclotomic"
            scalar = mp.mpc(0, 0)
            for d, c in enumerate(coeffs):
                if c != 0:
                    scalar += mp.mpf(c) * (w_n ** d)
            wires[out] = scalar * wires[src]
        else:
            raise ValueError(f"Unknown op kind: {kind}")

    return [wires[w] for w in dag["outputs"]]


def execute_dag_numpy(dag: dict, x_np: np.ndarray) -> np.ndarray:
    n_in = dag["num_inputs"]
    cyc_n = dag["cyc_n"]
    w_n = np.exp(-2j * np.pi / cyc_n)
    wires = {j: complex(x_np[j]) for j in range(n_in)}

    for op in dag["ops"]:
        kind = op["op"]
        out = op["out"]
        if kind == "add":
            wires[out] = wires[op["lhs"]] + wires[op["rhs"]]
        elif kind == "sub":
            wires[out] = wires[op["lhs"]] - wires[op["rhs"]]
        elif kind == "neg":
            wires[out] = -wires[op["src"]]
        elif kind == "mul_neg_i":
            v = wires[op["src"]]
            wires[out] = complex(v.imag, -v.real)
        elif kind == "mul_twiddle":
            wires[out] = (w_n ** op["exp"]) * wires[op["src"]]
        elif kind == "mul_cyclotomic":
            scalar = sum(c * (w_n ** d) for d, c in enumerate(op["coeffs"]) if c != 0)
            wires[out] = scalar * wires[op["src"]]
        else:
            raise ValueError(f"Unknown op kind: {kind}")

    return np.array([wires[w] for w in dag["outputs"]], dtype=np.complex128)


def verify_exact_cyclotomic_sympy(dag: dict, transform_kind: str, dim: int, phi_coeffs: list) -> int:
    """Verify exact symbolic identity in Z[w_N]^dim modulo Phi_N(w_N) = 0; returns discrepancy count."""
    cyc_n = dag["cyc_n"]
    w = sp.Symbol("w")
    phi_poly = sum(int(c) * (w ** d) for d, c in enumerate(phi_coeffs))
    deg = len(phi_coeffs) - 1

    def poly_mul(a: list, b: list) -> list:
        prod = [0] * (2 * deg)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    prod[i + j] += ai * bj
        for k in range(2 * deg - 2, deg - 1, -1):
            lead = prod[k]
            if lead:
                for j in range(deg):
                    prod[k - deg + j] -= lead * int(phi_coeffs[j])
                prod[k] = 0
        return prod[:deg]

    def pow_w(exp: int) -> list:
        e = exp % cyc_n
        res = [0] * deg
        res[0] = 1
        w1 = [0] * deg
        if deg > 1:
            w1[1] = 1
        else:
            w1[0] = -int(phi_coeffs[0])
        for _ in range(e):
            res = poly_mul(res, w1)
        return res

    # Represent each wire as `dim` cyclotomic elements `[ [c_0..c_{deg-1}] for j in 0..dim ]`
    wires = {}
    for j in range(dim):
        vec = [[0] * deg for _ in range(dim)]
        vec[j][0] = 1
        wires[j] = vec

    for op in dag["ops"]:
        kind = op["op"]
        out = op["out"]
        if kind == "add":
            a, b = wires[op["lhs"]], wires[op["rhs"]]
            wires[out] = [[a[j][d] + b[j][d] for d in range(deg)] for j in range(dim)]
        elif kind == "sub":
            a, b = wires[op["lhs"]], wires[op["rhs"]]
            wires[out] = [[a[j][d] - b[j][d] for d in range(deg)] for j in range(dim)]
        elif kind == "neg":
            a = wires[op["src"]]
            wires[out] = [[-a[j][d] for d in range(deg)] for j in range(dim)]
        elif kind == "mul_neg_i":
            ni = pow_w(cyc_n // 4)
            a = wires[op["src"]]
            wires[out] = [poly_mul(a[j], ni) for j in range(dim)]
        elif kind == "mul_twiddle":
            tw = pow_w(op["exp"])
            a = wires[op["src"]]
            wires[out] = [poly_mul(a[j], tw) for j in range(dim)]
        elif kind == "mul_cyclotomic":
            sc = [int(op["coeffs"][d]) if d < len(op["coeffs"]) else 0 for d in range(deg)]
            a = wires[op["src"]]
            wires[out] = [poly_mul(a[j], sc) for j in range(dim)]

    discrepancies = 0
    for k, out_w in enumerate(dag["outputs"]):
        got_row = wires[out_w]
        for j in range(dim):
            if transform_kind == "dft":
                expected = pow_w((j * k) % dim)
            elif transform_kind == "wht":
                sgn = 1 if bin(j & k).count("1") % 2 == 0 else -1
                expected = [sgn] + [0] * (deg - 1)
            else:
                raise ValueError(transform_kind)
            if got_row[j] != expected:
                discrepancies += 1
    assert sp.Poly(phi_poly, w).degree() == deg
    return discrepancies


def audit_gate_counts(dag: dict) -> None:
    ops = dag["ops"]
    adds = sum(1 for o in ops if o["op"] in ("add", "sub"))
    flips = sum(1 for o in ops if o["op"] == "mul_neg_i")
    twids = sum(1 for o in ops if o["op"] == "mul_twiddle")
    cycs = sum(1 for o in ops if o["op"] == "mul_cyclotomic")
    nontrivial = twids + cycs
    mdl = 5.0 * nontrivial + 1.0 * adds + 0.2 * flips

    assert adds == dag["complex_adds"], f"adds mismatch: {adds} != {dag['complex_adds']}"
    assert flips == dag["neg_i_flips"], f"flips mismatch: {flips} != {dag['neg_i_flips']}"
    assert twids == dag["unit_twiddle_muls"]
    assert cycs == dag["cyclotomic_scalar_muls"]
    assert nontrivial == dag["nontrivial_muls"]
    assert abs(mdl - dag["mdl_cost"]) < 1e-5, f"MDL mismatch: {mdl} != {dag['mdl_cost']}"


def ref_transform_mpmath(transform_kind: str, dim: int, x_vec: list) -> list:
    if transform_kind == "dft":
        theta = -2 * mp.pi / mp.mpf(dim)
        w_n = mp.mpc(mp.cos(theta), mp.sin(theta))
        out = []
        for k in range(dim):
            s = mp.mpc(0, 0)
            for j in range(dim):
                s += (w_n ** ((j * k) % dim)) * x_vec[j]
            out.append(s)
        return out
    elif transform_kind == "wht":
        out = []
        for k in range(dim):
            s = mp.mpc(0, 0)
            for j in range(dim):
                if bin(j & k).count("1") % 2 == 0:
                    s += x_vec[j]
                else:
                    s -= x_vec[j]
            out.append(s)
        return out
    else:
        raise ValueError(transform_kind)


def main() -> None:
    here = os.path.dirname(os.path.abspath(__file__))
    res_path = os.path.join(here, "results.json")
    with open(res_path, "r", encoding="utf-8") as f:
        data = json.load(f)

    rng = random.Random(20261202)
    compilers = ["naive", "greedy_syntactic_cse", "sign_canonical_paar_cse", "sim_pt_mdl"]

    print("=" * 98)
    print("  Independent 60-Digit mpmath + numpy.fft.fft + Exact Z[w_N] Verification")
    print("=" * 98)
    print(
        f"{'Benchmark':<10} | {'Compiler':<24} | {'Adds':>4} | {'Muls':>4} | {'(-i)':>4} | {'MDL':>7} | {'Z[w_N] Err':>10} | {'Max mpmath Err':>14} | {'Max numpy Err':>13}"
    )
    print("-" * 98)

    total_programs = 0
    total_vec_checks = 0

    for bench in data["benchmarks"]:
        bname = bench["name"]
        tkind = bench["transform_kind"]
        dim = bench["dim"]
        phi_coeffs = bench["cyclotomic_poly_coeffs"]

        # Generate 20 random complex input vectors in 60-digit mpmath
        test_vecs_mp = []
        test_vecs_np = []
        for _ in range(20):
            v_mp = []
            v_np = []
            for _ in range(dim):
                re_str = f"{rng.uniform(-10.0, 10.0):.15f}"
                im_str = f"{rng.uniform(-10.0, 10.0):.15f}"
                v_mp.append(mp.mpc(mp.mpf(re_str), mp.mpf(im_str)))
                v_np.append(complex(float(re_str), float(im_str)))
            test_vecs_mp.append(v_mp)
            test_vecs_np.append(np.array(v_np, dtype=np.complex128))

        ref_mp_list = [ref_transform_mpmath(tkind, dim, v) for v in test_vecs_mp]
        if tkind == "dft":
            ref_np_list = [np.fft.fft(v) for v in test_vecs_np]
        else:
            h_mat = np.array(
                [[1.0 if bin(j & k).count("1") % 2 == 0 else -1.0 for j in range(dim)] for k in range(dim)],
                dtype=np.complex128,
            )
            ref_np_list = [h_mat @ v for v in test_vecs_np]

        for comp in compilers:
            dag = bench[comp]
            audit_gate_counts(dag)
            alg_err = verify_exact_cyclotomic_sympy(dag, tkind, dim, phi_coeffs)
            assert alg_err == 0, f"{bname}/{comp}: algebraic Z[w_N] discrepancies = {alg_err}"

            max_mp_err = mp.mpf(0)
            max_np_err = 0.0
            for idx in range(20):
                got_mp = execute_dag_mpmath(dag, test_vecs_mp[idx])
                ref_mp = ref_mp_list[idx]
                for a, b in zip(got_mp, ref_mp):
                    err = abs(a - b)
                    if err > max_mp_err:
                        max_mp_err = err

                got_np = execute_dag_numpy(dag, test_vecs_np[idx])
                np_err = float(np.max(np.abs(got_np - ref_np_list[idx])))
                if np_err > max_np_err:
                    max_np_err = np_err
                total_vec_checks += 1

            assert max_mp_err < mp.mpf("1e-45"), (
                f"{bname}/{comp}: max_mp_err {mp.nstr(max_mp_err, 6)} >= 1e-45"
            )
            assert max_np_err < 1e-12, f"{bname}/{comp}: max_np_err {max_np_err:.3e} >= 1e-12"

            print(
                f"{bname:<10} | {comp:<24} | {dag['complex_adds']:>4} | {dag['nontrivial_muls']:>4} | "
                f"{dag['neg_i_flips']:>4} | {dag['mdl_cost']:>7.2f} | {alg_err:>10d} | "
                f"{mp.nstr(max_mp_err, 4):>14} | {max_np_err:>13.3e}"
            )
            total_programs += 1

    print("-" * 98)
    print(
        f"PASS: Verified {total_programs} straight-line DAG programs ({total_vec_checks} random C^N vector executions): "
        f"ALL max_err < 1e-45 and 0 algebraic discrepancies in Z[w_N]!"
    )


if __name__ == "__main__":
    main()
