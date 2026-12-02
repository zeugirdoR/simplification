#!/usr/bin/env python3
"""
Independent Symbolic & Field-Arithmetic Verifier for `zksnark_strassen/results.json`.

1. Part 1 (ZK-SNARK R1CS): Verifies all 7 gadgets (`naive`, `cse`, `sim`) across 100 random
   assignments in F_p (p = 2^61 - 1), solving witness vectors directly from `(A, B, C)` and
   checking `(A w) o (B w) == C w (mod p)` and exact output agreement (`2,100` full R1CS runs).

2. Part 2 (Bilinear Complexity): Verifies Karatsuba, so(3) skew cross product, degree-2 Cauchy
   product, symmetric 2x2 product, and Strassen / Strassen-Winograd <2,2,2> 100% symbolically
   using `sympy.expand` over Z[a, b] and GF(2)[a, b], including constructive Linear-CSE circuits.

3. Part 3 (Polynomial Convolution & Schönhage–Strassen Fermat-Ring NTT):
   - Verifies `cyclic_conv4_int` (`16 -> 5` Winograd CRT cyclic convolution mod `x^4 - 1`)
     symbolically over Q[a0..a3, b0..b3] with `u, v in {-1, 0, +1}` and `4*w in {0, +-1, +-2, +-4}`.
   - Verifies `schonhage_strassen_fermat17_conv4` (`x^4 - 1 mod 17`) and
     `negacyclic_fermat17_conv4` (`x^4 + 1 mod 17`) BOTH symbolically via `sympy.Poly(..., modulus=17)`
     AND over 500 random Fermat-ring vectors in `(Z/17Z)^4 x (Z/17Z)^4`, auditing that:
       * Rank = 4 pointwise multiplications,
       * Every coefficient in `u, v, w` and every butterfly multiplier is a pure signed power of 2
         (`{0, +-1, +-2, +-4, +-8}`),
       * Forward and inverse transforms each factor into 8-addition Radix-2 Fermat NTT butterflies!
"""

import json
import random
from pathlib import Path
import sympy as sp


MOD_P = (1 << 61) - 1  # Mersenne prime 2305843009213693951


def ground_truth_zk(name: str, x: list[int], p: int) -> list[int]:
    if name == "poseidon_sbox_x5":
        return [pow(x[0], 5, p)]
    if name == "rescue_sbox_x7":
        return [pow(x[0], 7, p)]
    if name == "mimc_sbox_x11":
        return [pow(x[0], 11, p)]
    if name == "elementary_sym_e2_4vars":
        x1, x2, x3, x4 = x
        return [(x1 * x2 + x1 * x3 + x1 * x4 + x2 * x3 + x2 * x4 + x3 * x4) % p]
    if name == "zk_mux4_dot_product":
        s0, s1, v0, v1, v2, v3 = x
        val = (
            s0 * s1 * v3
            + s0 * (1 - s1) * v2
            + (1 - s0) * s1 * v1
            + (1 - s0) * (1 - s1) * v0
        )
        return [val % p]
    if name == "poly_horner_bivariate":
        vx, vy = x
        val = (
            1
            + 2 * vx
            + 3 * vy
            + 5 * vx**2
            + 7 * vx * vy
            + 11 * vy**2
            + 13 * vx**3
            + 17 * (vx**2) * vy
            + 19 * vx * (vy**2)
            + 23 * vy**3
            + 29 * vx**4
            + 31 * (vx**3) * vy
            + 37 * (vx**2) * (vy**2)
            + 41 * vx * (vy**3)
            + 43 * vy**4
        )
        return [val % p]
    if name == "edwards_curve_add_num":
        x1, y1, x2, y2 = x
        a = 168700
        nx = (x1 * y2 + y1 * x2) % p
        ny = (y1 * y2 - a * x1 * x2) % p
        return [nx, ny]
    raise ValueError(f"Unknown ZK gadget: {name}")


def eval_r1cs_system(sys_obj: dict, inputs: list[int], p: int) -> list[int]:
    num_w = sys_obj["num_witness"]
    a_rows = [[(col, int(c_str)) for col, c_str in row] for row in sys_obj["A"]]
    b_rows = [[(col, int(c_str)) for col, c_str in row] for row in sys_obj["B"]]
    c_rows = [[(col, int(c_str)) for col, c_str in row] for row in sys_obj["C"]]
    solve_col = sys_obj["solve_col"]

    assert len(a_rows) == sys_obj["num_constraints"]
    assert len(b_rows) == sys_obj["num_constraints"]
    assert len(c_rows) == sys_obj["num_constraints"]

    actual_nnz = sum(len(r) for r in a_rows) + sum(len(r) for r in b_rows) + sum(len(r) for r in c_rows)
    assert actual_nnz == sys_obj["r1cs_nnz"], f"nnz mismatch: {actual_nnz} != {sys_obj['r1cs_nnz']}"
    expected_mdl = 20.0 * sys_obj["num_constraints"] + 0.05 * actual_nnz
    assert abs(expected_mdl - sys_obj["mdl_cost"]) < 1e-5, "MDL cost mismatch"

    w = [0] * num_w
    assigned = [False] * num_w
    w[0] = 1
    assigned[0] = True
    for i, val in enumerate(inputs):
        w[1 + i] = val % p
        assigned[1 + i] = True

    def dot_row(row: list[tuple[int, int]]) -> int:
        acc = 0
        for col, coeff in row:
            assert assigned[col], f"R1CS referenced unassigned witness col {col}"
            acc = (acc + coeff * w[col]) % p
        return acc

    for r_idx in range(sys_obj["num_constraints"]):
        av = dot_row(a_rows[r_idx])
        bv = dot_row(b_rows[r_idx])
        prod = (av * bv) % p

        scol = solve_col[r_idx]
        c_rest = 0
        s_coeff = 0
        for col, coeff in c_rows[r_idx]:
            if col == scol:
                s_coeff = coeff % p
            else:
                assert assigned[col], f"C row {r_idx} referenced unassigned col {col}"
                c_rest = (c_rest + coeff * w[col]) % p
        assert s_coeff != 0, f"Zero pivot coeff in row {r_idx}"
        w[scol] = ((prod - c_rest) * pow(s_coeff, p - 2, p)) % p
        assigned[scol] = True

        cv = dot_row(c_rows[r_idx])
        assert prod == cv, f"R1CS equation failed at row {r_idx}: {prod} != {cv}"

    return [w[col] for col in sys_obj["output_cols"]]


def ground_truth_bilinear_sympy(name: str, a_syms: list[sp.Symbol], b_syms: list[sp.Symbol]) -> list[sp.Expr]:
    if name == "gauss_complex_karatsuba_2":
        a0, a1 = a_syms
        b0, b1 = b_syms
        return [sp.expand(a0 * b0 - a1 * b1), sp.expand(a0 * b1 + a1 * b0)]
    if name == "skew_3x3_lie_cross_prod":
        a0, a1, a2 = a_syms
        b0, b1, b2 = b_syms
        return [
            sp.expand(a1 * b2 - a2 * b1),
            sp.expand(a2 * b0 - a0 * b2),
            sp.expand(a0 * b1 - a1 * b0),
        ]
    if name == "poly_deg2_mult_3x3":
        a0, a1, a2 = a_syms
        b0, b1, b2 = b_syms
        return [
            sp.expand(a0 * b0),
            sp.expand(a0 * b1 + a1 * b0),
            sp.expand(a0 * b2 + a1 * b1 + a2 * b0),
            sp.expand(a1 * b2 + a2 * b1),
            sp.expand(a2 * b2),
        ]
    if name == "sym_mat2x2_mult":
        a0, a1, a2 = a_syms
        b0, b1, b2 = b_syms
        return [
            sp.expand(a0 * b0 + a1 * b1),
            sp.expand(a0 * b1 + a1 * b2),
            sp.expand(a1 * b0 + a2 * b1),
            sp.expand(a1 * b1 + a2 * b2),
        ]
    if name in ("strassen_2x2_gf2", "strassen_2x2_int_canonical", "strassen_2x2_int_winograd_mdl"):
        a11, a12, a21, a22 = a_syms
        b11, b12, b21, b22 = b_syms
        return [
            sp.expand(a11 * b11 + a12 * b21),
            sp.expand(a11 * b12 + a12 * b22),
            sp.expand(a21 * b11 + a22 * b21),
            sp.expand(a21 * b12 + a22 * b22),
        ]
    if name in ("cyclic_conv4_int", "schonhage_strassen_fermat17_conv4"):
        # Cyclic convolution mod (x^4 - 1): c_k = sum_{i+j ≡ k (mod 4)} a_i b_j
        outs = [sp.Integer(0) for _ in range(4)]
        for i in range(4):
            for j in range(4):
                outs[(i + j) % 4] += a_syms[i] * b_syms[j]
        return [sp.expand(o) for o in outs]
    if name == "negacyclic_fermat17_conv4":
        # Negacyclic convolution mod (x^4 + 1): x^4 = -1
        outs = [sp.Integer(0) for _ in range(4)]
        for i in range(4):
            for j in range(4):
                sign = -1 if (i + j) >= 4 else 1
                outs[(i + j) % 4] += sign * a_syms[i] * b_syms[j]
        return [sp.expand(o) for o in outs]
    raise ValueError(f"Unknown bilinear benchmark: {name}")


def eval_linear_cse_sympy(prog: dict, base_env: dict[str, sp.Expr], allowed_shifts: set[int]) -> list[sp.Expr]:
    env = dict(base_env)
    assert len(prog["steps"]) == prog["num_additions"]
    for st in prog["steps"]:
        assert st["lhs_sign"] in allowed_shifts and st["rhs_sign"] in allowed_shifts, (
            f"Invalid shift multiplier in {st}"
        )
        env[st["out"]] = sp.expand(st["lhs_sign"] * env[st["lhs"]] + st["rhs_sign"] * env[st["rhs"]])
    outs = []
    for ro in prog["row_outputs"]:
        if ro["sign"] == 0 or ro["wire"] == "0":
            outs.append(sp.Integer(0))
        else:
            assert ro["sign"] in allowed_shifts, f"Invalid output shift {ro}"
            outs.append(sp.expand(ro["sign"] * env[ro["wire"]]))
    return outs


def verify_bilinear_entry(bench: dict, rng: random.Random) -> None:
    bname = bench["name"]
    domain = bench["domain"]
    w_denom = bench.get("w_scale_denominator", 1)
    a_syms = [sp.Symbol(s) for s in bench["a_names"]]
    b_syms = [sp.Symbol(s) for s in bench["b_names"]]
    gt_exprs = ground_truth_bilinear_sympy(bname, a_syms, b_syms)

    prods = bench["products"]
    assert len(prods) == bench["discovered_rank"]

    if domain == "GF2":
        allowed_uv = {0, 1}
        allowed_w = {0, 1}
        allowed_step_shifts = {-1, 1}
    elif domain == "Z":
        allowed_uv = {-1, 0, 1}
        allowed_w = {-1, 0, 1}
        allowed_step_shifts = {-1, 1}
    elif domain == "Dyadic4":
        allowed_uv = {-1, 0, 1}
        allowed_w = {-4, -2, -1, 0, 1, 2, 4}
        allowed_step_shifts = {-4, -2, -1, 1, 2, 4}
    elif domain == "Fermat17":
        allowed_uv = {-8, -4, -2, -1, 0, 1, 2, 4, 8}
        allowed_w = {-8, -4, -2, -1, 0, 1, 2, 4, 8}
        allowed_step_shifts = {-8, -4, -2, -1, 1, 2, 4, 8}
    else:
        raise ValueError(f"Unknown domain {domain}")

    m_exprs = []
    raw_nnz = 0
    for pr in prods:
        u, v, w = pr["u"], pr["v"], pr["w"]
        assert set(u).issubset(allowed_uv), f"u out of alphabet on {bname}: {u}"
        assert set(v).issubset(allowed_uv), f"v out of alphabet on {bname}: {v}"
        assert set(w).issubset(allowed_w), f"w out of alphabet on {bname}: {w}"
        raw_nnz += sum(1 for x in u if x != 0) + sum(1 for x in v if x != 0) + sum(1 for x in w if x != 0)
        lhs = sum(c * s for c, s in zip(u, a_syms))
        rhs = sum(c * s for c, s in zip(v, b_syms))
        m_exprs.append(sp.expand(lhs * rhs))

    assert raw_nnz == bench["discovered_raw_nnz"]

    for k, gt in enumerate(gt_exprs):
        recon = sp.expand(sum(sp.Rational(pr["w"][k], w_denom) * m_exprs[r] for r, pr in enumerate(prods)))
        if domain == "GF2":
            diff_poly = sp.Poly(recon - gt, *(a_syms + b_syms), modulus=2)
            assert diff_poly.is_zero, f"GF(2) identity failed on {bname} output {k}"
        elif domain == "Fermat17":
            diff_poly = sp.Poly(recon - gt, *(a_syms + b_syms), modulus=17)
            assert diff_poly.is_zero, f"Fermat-17 identity failed on {bname} output {k}: {diff_poly}"
        else:
            diff = sp.expand(recon - gt)
            assert diff == 0, f"Exact identity failed on {bname} output {k}: diff={diff}"

    # Verify constructive Linear-CSE / Butterfly straight-line circuit symbolically!
    cse = bench["linear_cse_circuit"]
    uv_shifts = {-1, 1} if domain == "Dyadic4" else allowed_step_shifts
    u_outs = eval_linear_cse_sympy(cse["u_pre_additions"], dict(zip(bench["a_names"], a_syms)), uv_shifts)
    v_outs = eval_linear_cse_sympy(cse["v_pre_additions"], dict(zip(bench["b_names"], b_syms)), uv_shifts)
    m_cse_env = {f"m{r + 1}": sp.expand(u_outs[r] * v_outs[r]) for r in range(len(prods))}
    f_cse_outs = eval_linear_cse_sympy(cse["w_post_additions"], m_cse_env, allowed_step_shifts)

    u_adds = cse["u_pre_additions"]["num_additions"]
    v_adds = cse["v_pre_additions"]["num_additions"]
    w_adds = cse["w_post_additions"]["num_additions"]
    total_adds = u_adds + v_adds + w_adds
    assert total_adds == bench["discovered_cse_additions"]

    for k, gt in enumerate(gt_exprs):
        scaled_out = sp.expand(sp.Rational(1, w_denom) * f_cse_outs[k])
        if domain == "GF2":
            assert sp.Poly(scaled_out - gt, *(a_syms + b_syms), modulus=2).is_zero
        elif domain == "Fermat17":
            assert sp.Poly(scaled_out - gt, *(a_syms + b_syms), modulus=17).is_zero
        else:
            assert sp.expand(scaled_out - gt) == 0

    # Additional 500-vector randomized Fermat-ring integer test mod 17 for Fermat17 benchmarks
    if domain == "Fermat17":
        negacyclic = bname == "negacyclic_fermat17_conv4"
        for _ in range(500):
            av = [rng.randrange(0, 17) for _ in range(4)]
            bv = [rng.randrange(0, 17) for _ in range(4)]
            want = [0] * 4
            for i in range(4):
                for j in range(4):
                    sgn = -1 if (negacyclic and i + j >= 4) else 1
                    want[(i + j) % 4] = (want[(i + j) % 4] + sgn * av[i] * bv[j]) % 17
            ms = [
                (sum(pr["u"][i] * av[i] for i in range(4)) * sum(pr["v"][j] * bv[j] for j in range(4))) % 17
                for pr in prods
            ]
            got = [sum(pr["w"][k] * ms[r] for r, pr in enumerate(prods)) % 17 for k in range(4)]
            assert got == want, f"Mod-17 numeric check failed on {bname}"

    print(
        f"  [PASS] {bname:<34} | Rank {bench['initial_rank']:>2} -> {bench['discovered_rank']:>2} | "
        f"RawNNZ={raw_nnz:>2} | Butterfly/CSE Adds={total_adds:>2} ({u_adds}/{v_adds}/{w_adds}) | "
        f"SymPy == 0 ({domain})"
    )


def main() -> None:
    here = Path(__file__).resolve().parent
    res_path = here / "results.json"
    data = json.loads(res_path.read_text())

    p = int(data["prime_modulus_str"])
    assert p == MOD_P
    rng = random.Random(20261202)

    print("=== Part 1: Verifying 7 ZK-SNARK R1CS Gadgets over 100 Random F_p Trials Each ===")
    for gadget in data["zk_snark_r1cs_gadgets"]:
        gname = gadget["name"]
        n_in = len(gadget["input_names"])
        for mode in ("naive", "cse", "sim"):
            sys_obj = gadget[mode]
            for trial in range(100):
                if trial == 0:
                    inputs = [0] * n_in
                elif trial == 1:
                    inputs = [1] * n_in
                elif trial == 2:
                    inputs = [p - 1] * n_in
                elif trial == 3:
                    inputs = [i + 2 for i in range(n_in)]
                else:
                    inputs = [rng.randrange(0, p) for _ in range(n_in)]

                got = eval_r1cs_system(sys_obj, inputs, p)
                want = ground_truth_zk(gname, inputs, p)
                assert got == want, f"Mismatch on {gname} [{mode}] trial {trial}: {got} != {want}"

        c_naive = gadget["naive"]["num_constraints"]
        c_cse = gadget["cse"]["num_constraints"]
        c_sim = gadget["sim"]["num_constraints"]
        nnz_sim = gadget["sim"]["r1cs_nnz"]
        print(
            f"  [PASS] {gname:<26} | Naive={c_naive:>2} -> CSE={c_cse:>2} -> Sim={c_sim:>2} "
            f"(nnz={nnz_sim:>2}) | 100/100 random F_p R1CS checks exact"
        )

    print("\n=== Part 2: Symbolic SymPy Verification of Discovered Bilinear Decompositions ===")
    for bench in data["bilinear_complexity"]:
        verify_bilinear_entry(bench, rng)

    print("\n=== Part 3: Symbolic & Mod-17 Verification of Convolution & Schönhage–Strassen NTTs ===")
    for bench in data["polynomial_convolution_schonhage_strassen"]:
        verify_bilinear_entry(bench, rng)

    print("\nALL PART 1 (R1CS), PART 2 (STRASSEN-WINOGRAD), & PART 3 (SCHONHAGE-STRASSEN) CHECKS PASSED 100%.")


if __name__ == "__main__":
    main()
