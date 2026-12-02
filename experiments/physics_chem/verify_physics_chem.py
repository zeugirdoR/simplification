#!/usr/bin/env python3
"""
Independent Mathematical & Numerical Verifier for `experiments/physics_chem/results.json`:
1A. General Relativity 4D Tensor Contractions (`numpy.einsum` on random 4D Riemann tensors)
1B. 4D Schwarzschild & Rotating Kerr Curvature Invariants (`mpmath` 50-digit check vs Petrov-D Psi_2)
2.  Spinor-Helicity 4/5/6-Gluon MHV Amplitudes (`mpmath` 50-digit random complex 2-spinors + `sympy.simplify` baseline)
3A. QM Non-Commutative Weyl Algebra & Bogoliubov Modes (`mpmath` 50-digit Fock-space matrix equality, N_Fock=24)
3B. QM Fault-Tolerant CNOT + T Circuits (exact 2^n x 2^n unitary matrix equality up to global phase)
4.  Quantum Chemistry CCSD T2 Intermediate Discovery (`numpy.einsum` at (O=5,V=11) raw & (O=10,V=50) full)
"""

import json
import math
import os
import sys
import time
import numpy as np
import mpmath as mp
import sympy as sp

mp.mp.dps = 50


def random_4d_riemann(rng: np.random.Generator) -> np.ndarray:
    """Exact 4D algebraic Riemann tensor obeying D_4 slot symmetries + First Bianchi Identity."""
    R = np.zeros((4, 4, 4, 4), dtype=np.float64)
    for _ in range(10):
        S = rng.normal(size=(4, 4))
        S = 0.5 * (S + S.T)
        T = rng.normal(size=(4, 4))
        T = 0.5 * (T + T.T)
        R += (
            np.einsum("ac,bd->abcd", S, T)
            - np.einsum("ad,bc->abcd", S, T)
            - np.einsum("bc,ad->abcd", S, T)
            + np.einsum("bd,ac->abcd", S, T)
        )
    return R


def eval_riemann_poly(R: np.ndarray, terms: list) -> tuple[float, float]:
    if not terms:
        return 0.0, 0.0
    total = 0.0
    max_term = 0.0
    for t in terms:
        coeff = float(t["num"]) / float(t["den"])
        subs = t["einsum"]
        n_ops = subs.count(",") + 1
        val = coeff * float(np.einsum(f"{subs}->", *([R] * n_ops), optimize=True))
        total += val
        max_term = max(max_term, abs(val))
    return total, max_term


def verify_gr_tensors(data: dict) -> dict:
    rng = np.random.default_rng(202604)
    riemann_samples = [random_4d_riemann(rng) for _ in range(5)]
    out = {}
    for bench in data["gr_tensors"]:
        max_err = 0.0
        for R in riemann_samples:
            v_raw, mt_raw = eval_riemann_poly(R, bench["raw_einsum_terms"])
            v_sim, mt_sim = eval_riemann_poly(R, bench["sim_einsum_terms"])
            scale = max(1.0, abs(v_raw), abs(v_sim), mt_raw, mt_sim)
            max_err = max(max_err, abs(v_raw - v_sim) / scale)
        assert max_err < 1e-13, f"GR tensor mismatch on {bench['name']}: {max_err}"
        out[bench["name"]] = {"max_rel_err": max_err, "verified": True}
    return out


def mp_eval_expr(expr_str: str, env: dict):
    py_expr = expr_str.replace("^", "**")
    local_env = {
        "sin": mp.sin,
        "cos": mp.cos,
        "sqrt": mp.sqrt,
        **env,
    }
    return eval(py_expr, {"__builtins__": {}}, local_env)


def verify_gr_kerr(data: dict) -> dict:
    gk = data["gr_kerr"]
    rng = np.random.default_rng(1963)  # Roy Kerr 1963!

    # 1. Verify Schwarzschild Kretschmann K == 48 M^2 / r^6 to 50 digits
    max_schw_err = mp.mpf(0)
    for _ in range(8):
        M_v = mp.mpf(str(rng.uniform(0.5, 3.0)))
        r_v = mp.mpf(str(rng.uniform(6.5, 20.0)))
        th_v = mp.mpf(str(rng.uniform(0.2, 2.9)))
        v_sim = mp_eval_expr(gk["schwarzschild_sim_plain"], {"M": M_v, "r": r_v, "theta": th_v})
        v_ref = mp.mpf(48) * (M_v ** 2) / (r_v ** 6)
        err = abs(v_sim - v_ref) / abs(v_ref)
        if err > max_schw_err:
            max_schw_err = err
    assert max_schw_err < mp.mpf("1e-45"), f"Schwarzschild error: {max_schw_err}"

    # 2. Verify Kerr Kretschmann K and Chern-Pontryagin *RR (with Sim's invented dictionary!)
    # Exact self-dual Petrov Type D curvature invariant:
    # 48 M^2 / (r - i a cos(theta))^6 == K - i * P  (up to global dual orientation sign +-1)
    max_k_err = mp.mpf(0)
    max_p_err = mp.mpf(0)
    detected_p_sign = None

    for _ in range(10):
        M_v = mp.mpf(str(rng.uniform(0.8, 2.5)))
        a_v = mp.mpf(str(rng.uniform(0.1, 0.75)))
        r_v = mp.mpf(str(rng.uniform(5.5, 15.0)))
        th_v = mp.mpf(str(rng.uniform(0.25, 1.35)))

        env = {"M": M_v, "a": a_v, "r": r_v, "theta": th_v}
        for d_item in gk["invented_dictionary"]:
            env[d_item["var"]] = mp_eval_expr(d_item["def"], env)

        k_sim = mp_eval_expr(gk["kerr_k_plain"], env)
        p_sim = mp_eval_expr(gk["kerr_p_plain"], env)

        # Also check raw unsimplified R_0101 and R_0123 components!
        r0101_raw = mp_eval_expr(gk["raw_r0101_plain"], env)
        r0123_raw = mp_eval_expr(gk["raw_r0123_plain"], env)
        u = a_v * mp.cos(th_v)
        sig = r_v**2 + u**2
        r0101_ref = -2 * M_v * r_v * (r_v**2 - 3 * u**2) / (sig**3)
        assert abs(r0101_raw - r0101_ref) / abs(r0101_ref) < mp.mpf("1e-44")
        assert abs(abs(r0123_raw) - abs(2 * M_v * u * (3 * r_v**2 - u**2) / (sig**3))) < mp.mpf("1e-44")

        z_inv = mp.mpf(48) * (M_v**2) / ((r_v - mp.j * u) ** 6)
        k_ref = mp.re(z_inv)
        p_ref_mag = abs(mp.im(z_inv))
        if detected_p_sign is None:
            detected_p_sign = mp.mpf(1) if abs(p_sim - mp.im(z_inv)) < abs(p_sim + mp.im(z_inv)) else mp.mpf(-1)
        p_ref = detected_p_sign * mp.im(z_inv)

        ek = abs(k_sim - k_ref) / abs(k_ref)
        ep = abs(p_sim - p_ref) / max(mp.mpf("1e-30"), p_ref_mag)
        if ek > max_k_err:
            max_k_err = ek
        if ep > max_p_err:
            max_p_err = ep

    assert max_k_err < mp.mpf("1e-45"), f"Kerr K error: {max_k_err}"
    assert max_p_err < mp.mpf("1e-45"), f"Kerr *RR error: {max_p_err}"

    return {
        "schwarzschild_max_rel_err_50dps": float(max_schw_err),
        "kerr_K_max_rel_err_50dps": float(max_k_err),
        "kerr_P_max_rel_err_50dps": float(max_p_err),
        "verified": True,
    }


def verify_spinor_helicity(data: dict) -> dict:
    rng = np.random.default_rng(1986)  # Parke-Taylor 1986!
    out = {}

    for bench in data["spinor_helicity"]:
        n = bench["n_gluons"]
        max_raw_sim_err = mp.mpf(0)
        max_sim_pt_err = mp.mpf(0)

        # 1. 50-digit complex massless 2-spinor evaluation `<i j> = det(lambda_i, lambda_j)`
        for _ in range(10):
            spinors = {}
            for i in range(1, n + 1):
                z0 = mp.mpc(str(rng.normal()), str(rng.normal()))
                z1 = mp.mpc(str(rng.normal()), str(rng.normal()))
                spinors[i] = (z0, z1)

            def brk(i, j):
                return spinors[i][0] * spinors[j][1] - spinors[i][1] * spinors[j][0]

            # Sanity-check exact 50-digit Schouten identity on legs (1,2,3,4)
            sch_err = abs(brk(1, 2) * brk(3, 4) - brk(1, 3) * brk(2, 4) + brk(1, 4) * brk(2, 3))
            assert sch_err < mp.mpf("1e-47")

            env = {"Rational": lambda p, q: mp.mpf(p) / mp.mpf(q)}
            for i in range(1, n + 1):
                for j in range(i + 1, n + 1):
                    env[f"s_{i}{j}"] = brk(i, j)

            v_raw = eval(bench["raw_sympy_str"], {"__builtins__": {}}, env)
            v_sim = eval(bench["sim_sympy_str"], {"__builtins__": {}}, env)

            # Exact Parke-Taylor `<12>^4 / (<12><23>...<n1>)`
            denom_pt = mp.mpc(1)
            for i in range(1, n):
                denom_pt *= brk(i, i + 1)
            denom_pt *= brk(n, 1)
            v_pt = (brk(1, 2) ** 4) / denom_pt

            e1 = abs(v_raw - v_sim) / abs(v_pt)
            e2 = abs(v_sim - v_pt) / abs(v_pt)
            if e1 > max_raw_sim_err:
                max_raw_sim_err = e1
            if e2 > max_sim_pt_err:
                max_sim_pt_err = e2

        assert max_raw_sim_err < mp.mpf("1e-45"), f"Spinor raw!=sim on n={n}: {max_raw_sim_err}"
        assert max_sim_pt_err < mp.mpf("1e-45"), f"Spinor sim!=Parke-Taylor on n={n}: {max_sim_pt_err}"

        # 2. Measure `sympy.simplify()` baseline (which lacks the 4D Schouten identity!)
        sym_dict = {"Rational": sp.Rational}
        for i in range(1, n + 1):
            for j in range(i + 1, n + 1):
                sym_dict[f"s_{i}{j}"] = sp.Symbol(f"s_{i}{j}")
        sp_raw = eval(bench["raw_sympy_str"], {"__builtins__": {}}, sym_dict)
        t0 = time.time()
        sp_simp = sp.cancel(sp_raw) if n >= 6 else sp.simplify(sp_raw)
        dt_sp = time.time() - t0
        sp_num, sp_den = sp.fraction(sp_simp)
        sp_num_terms = len(sp.Add.make_args(sp.expand(sp_num)))

        out[bench["name"]] = {
            "max_raw_vs_sim_rel_err_50dps": float(max_raw_sim_err),
            "max_sim_vs_parke_taylor_rel_err_50dps": float(max_sim_pt_err),
            "sympy_simplify_num_terms": sp_num_terms,
            "sympy_simplify_str_len": len(str(sp_simp)),
            "sympy_time_sec": round(dt_sp, 4),
            "verified": True,
        }
    return out


def verify_qm_weyl(data: dict) -> dict:
    # Exact 50-digit truncated Fock-space representation of `[a, ad] = 1` with N_Fock = 24
    # On subspace `0 .. 15` (16 states), operators up to degree 14 have ZERO truncation boundary error!
    n_fock = 24
    n_check = 16
    a_mat = mp.matrix(n_fock, n_fock)
    ad_mat = mp.matrix(n_fock, n_fock)
    ident = mp.eye(n_fock)
    for k in range(n_fock - 1):
        val = mp.sqrt(mp.mpf(k + 1))
        a_mat[k, k + 1] = val
        ad_mat[k + 1, k] = val

    # Confirm `[a, ad] == I` on `0 .. n_check-1` to 50 digits!
    comm_check = a_mat * ad_mat - ad_mat * a_mat
    for r in range(n_check):
        for c in range(n_check):
            target = mp.mpf(1) if r == c else mp.mpf(0)
            assert abs(comm_check[r, c] - target) < mp.mpf("1e-48")

    env = {"a": a_mat, "ad": ad_mat, "I": ident, "mpf": mp.mpf}
    out = {}
    for bench in data["qm_weyl"]:
        m_raw = eval(bench["raw_python_fock_expr"], {"__builtins__": {}}, env)
        m_sim = eval(bench["sim_python_fock_expr"], {"__builtins__": {}}, env)
        max_err = mp.mpf(0)
        max_norm = mp.mpf(1)
        for r in range(n_check):
            for c in range(n_check):
                diff = abs(m_raw[r, c] - m_sim[r, c])
                if diff > max_err:
                    max_err = diff
                if abs(m_raw[r, c]) > max_norm:
                    max_norm = abs(m_raw[r, c])
        rel_err = max_err / max_norm
        assert rel_err < mp.mpf("1e-45"), f"Weyl Fock mismatch on {bench['name']}: {rel_err}"
        out[bench["name"]] = {
            "n_fock_dim": n_fock,
            "exact_subspace_dim": n_check,
            "max_rel_fock_err_50dps": float(rel_err),
            "verified": True,
        }
    return out


def circuit_unitary(n_qubits: int, gates: list) -> np.ndarray:
    """Exact 2^n x 2^n unitary matrix in time-ordered gate sequence (`U = G_m ... G_1 G_0`)."""
    dim = 1 << n_qubits
    U = np.eye(dim, dtype=np.complex128)
    inv_sq2 = 1.0 / math.sqrt(2.0)

    for g in gates:
        op = g["op"]
        G = np.zeros((dim, dim), dtype=np.complex128)
        if op == "Rz8":
            q = g["q"]
            k = g["k"]
            phase = np.exp(1j * k * math.pi / 4.0)
            mask = 1 << q
            for x in range(dim):
                G[x, x] = phase if (x & mask) else 1.0
        elif op == "H":
            q = g["q"]
            mask = 1 << q
            for x in range(dim):
                x0 = x & ~mask
                x1 = x | mask
                if (x & mask) == 0:
                    G[x0, x] = inv_sq2
                    G[x1, x] = inv_sq2
                else:
                    G[x0, x] = inv_sq2
                    G[x1, x] = -inv_sq2
        elif op == "CNOT":
            c = g["c"]
            t = g["t"]
            cmask = 1 << c
            tmask = 1 << t
            for x in range(dim):
                y = (x ^ tmask) if (x & cmask) else x
                G[y, x] = 1.0
        else:
            raise ValueError(f"Unknown gate {op}")
        U = G @ U
    return U


def verify_qm_circuits(data: dict) -> dict:
    out = {}
    for bench in data["qm_circuits"]:
        n = bench["n_qubits"]
        U_raw = circuit_unitary(n, bench["raw_gates"])
        U_sim = circuit_unitary(n, bench["sim_gates"])
        dim = 1 << n
        # Check unitarity U^dag U == I
        assert np.max(np.abs(U_raw.conj().T @ U_raw - np.eye(dim))) < 1e-14
        assert np.max(np.abs(U_sim.conj().T @ U_sim - np.eye(dim))) < 1e-14

        # Global-phase-invariant Frobenius distance: inf_phi || U_raw - e^{i phi} U_sim ||_F
        overlap = np.trace(U_raw.conj().T @ U_sim)
        phase = overlap / abs(overlap) if abs(overlap) > 1e-12 else 1.0
        frob_err = float(np.linalg.norm(U_raw - phase * U_sim, ord="fro"))
        direct_err = float(np.linalg.norm(U_raw - U_sim, ord="fro"))
        assert frob_err < 1e-13, f"Circuit unitary mismatch on {bench['name']}: {frob_err}"
        out[bench["name"]] = {
            "matrix_dim": f"{dim}x{dim}",
            "global_phase_frob_err": frob_err,
            "direct_frob_err": direct_err,
            "verified": True,
        }
    return out


def eval_ccsd_program(O: int, V: int, seed: int, raw_terms: list, sim_ints: list, sim_res: list, brute_raw: bool):
    rng = np.random.default_rng(seed)
    scale = 0.25
    env = {
        "f_oo": rng.normal(scale=scale, size=(O, O)),
        "f_vv": rng.normal(scale=scale, size=(V, V)),
        "t1": rng.normal(scale=scale, size=(V, O)),
        "t2": rng.normal(scale=scale, size=(V, V, O, O)),
        "v_oooo": rng.normal(scale=scale, size=(O, O, O, O)),
        "v_vvoo": rng.normal(scale=scale, size=(V, V, O, O)),
        "v_oovv": rng.normal(scale=scale, size=(O, O, V, V)),
        "v_vvvv": rng.normal(scale=scale, size=(V, V, V, V)),
        "v_ooov": rng.normal(scale=scale, size=(O, O, O, V)),
        "v_ovvv": rng.normal(scale=scale, size=(O, V, V, V)),
    }

    # 1. Evaluate raw unfactored CCSD residual
    R_raw = np.zeros((V, V, O, O), dtype=np.float64)
    for t in raw_terms:
        coeff = float(t["num"]) / float(t["den"])
        ops = [env[name] for name in t["tensors"]]
        R_raw += coeff * np.einsum(t["einsum"], *ops, optimize=(not brute_raw))

    # 2. Execute Sim's Two-Part MDL Intermediate Program step-by-step!
    sim_env = dict(env)
    for w in sim_ints:
        shape = tuple(O if ch in "ijklmn" else V for ch in w["out"])
        W_arr = np.zeros(shape, dtype=np.float64)
        for t in w["terms"]:
            coeff = float(t["num"]) / float(t["den"])
            ops = [sim_env[name] for name in t["tensors"]]
            W_arr += coeff * np.einsum(t["einsum"], *ops, optimize=True)
        sim_env[w["name"]] = W_arr

    R_sim = np.zeros((V, V, O, O), dtype=np.float64)
    for t in sim_res:
        coeff = float(t["num"]) / float(t["den"])
        ops = [sim_env[name] for name in t["tensors"]]
        R_sim += coeff * np.einsum(t["einsum"], *ops, optimize=True)

    return float(np.max(np.abs(R_raw - R_sim)))


def verify_qchem_ccsd(data: dict) -> dict:
    out = {}
    for idx, bench in enumerate(data["qchem_ccsd"]):
        # 1. Unoptimized brute-force check at (O=5, V=11)
        err_small = eval_ccsd_program(
            5,
            11,
            500 + idx,
            bench["raw_residual_terms"],
            bench["sim_intermediates"],
            bench["sim_residual_terms"],
            brute_raw=True,
        )
        assert err_small < 1e-13, f"CCSD small brute-force mismatch on {bench['name']}: {err_small}"

        # 2. Exact target orbital space (O=10, V=50) numerical tensor check!
        t0 = time.time()
        err_full = eval_ccsd_program(
            int(bench["O"]),
            int(bench["V"]),
            600 + idx,
            bench["raw_residual_terms"],
            bench["sim_intermediates"],
            bench["sim_residual_terms"],
            brute_raw=False,
        )
        dt_full = time.time() - t0
        assert err_full < 1e-13, f"CCSD (O=10, V=50) mismatch on {bench['name']}: {err_full}"

        out[bench["name"]] = {
            "max_abs_err_O5_V11_unoptimized": err_small,
            "max_abs_err_O10_V50_full": err_full,
            "numpy_eval_time_sec": round(dt_full, 4),
            "verified": True,
        }
    return out


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    res_path = os.path.join(here, "results.json")
    with open(res_path, "r", encoding="utf-8") as f:
        data = json.load(f)

    t0 = time.time()
    print("Running independent Python verification (`sympy` + 50-digit `mpmath` + `numpy.einsum`)...")

    v_gr_t = verify_gr_tensors(data)
    print("  [PASS] 1A. GR 4D Riemann Tensor Identities:", v_gr_t)

    v_gr_k = verify_gr_kerr(data)
    print("  [PASS] 1B. GR 4D Schwarzschild & Kerr Invariants (50-digit mpmath):", v_gr_k)

    v_spin = verify_spinor_helicity(data)
    print("  [PASS] 2.  Spinor-Helicity 4/5/6-Gluon MHV vs Parke-Taylor (50-digit mpmath):", v_spin)

    v_weyl = verify_qm_weyl(data)
    print("  [PASS] 3A. QM Weyl Algebra & Bogoliubov Modes (50-digit Fock N=24):", v_weyl)

    v_circ = verify_qm_circuits(data)
    print("  [PASS] 3B. QM CNOT + T Circuits (Exact 2^n x 2^n Unitary):", v_circ)

    v_ccsd = verify_qchem_ccsd(data)
    print("  [PASS] 4.  Quantum Chemistry CCSD T2 Intermediates (O=10, V=50 numpy.einsum):", v_ccsd)

    elapsed = time.time() - t0
    data["independent_verification"] = {
        "all_passed": True,
        "verifier_runtime_sec": round(elapsed, 4),
        "gr_tensors": v_gr_t,
        "gr_kerr": v_gr_k,
        "spinor_helicity": v_spin,
        "qm_weyl": v_weyl,
        "qm_circuits": v_circ,
        "qchem_ccsd": v_ccsd,
    }
    with open(res_path, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2)
    print(f"\nALL 6 PHYSICAL-SCIENCE VERIFICATION SUITES PASSED in {elapsed:.3f}s!")


if __name__ == "__main__":
    main()
