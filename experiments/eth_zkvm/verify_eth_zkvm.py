#!/usr/bin/env python3
"""
Independent Symbolic & Field-Arithmetic Verifier for `eth_zkvm/results.json`.

Verifies:
1. Section 1 (RV32IM / leanISA / Poseidon2 / Keccak R1CS Gadgets):
   - Executes `naive`, `unhandicapped_cse`, and `sim` R1CS `(A, B, C)` matrices on 200 random
     inputs (including boolean selector corner cases) over exact KoalaBear (p = 2130706433) and
     BabyBear (p = 2013265921) primes, checking `(A w) o (B w) == C w (mod p)` and exact output match.
2. Section 2 (Discrete Bilinear & Binary Wiedemann Tower Gadgets):
   - Symbolically verifies every discovered bilinear identity via `sympy.expand` / `sympy.Poly(modulus=2)`.
   - Symbolically executes the exported `linear_cse_circuit` (XOR / +/- network).
   - Exhaustively checks all 16 x 16 = 256 field-element pairs of Wiedemann's binary tower F_{2^4},
     plus 200 random KoalaBear / integer vector pairs on F_{p^4}, U256, F_{p^2}, and F_{p^3}.
3. Section 3 (Recursive-SNARK R1CS Witness-MDL Bilinear Gadgets over KoalaBear):
   - Symbolically verifies `sum_r w_fp[r][k] * L_r(a) * R_r(b) == F_k(a, b)` in `F_p[a, b]` via SymPy.
   - Verifies that the exported `R`-row R1CS `(A, B, C)` system has full output rank and satisfies
     `(A w) o (B w) == C w (mod p)` across 200 random KoalaBear input pairs!
"""

import json
import random
from pathlib import Path
import sympy as sp


KOALABEAR_P = (1 << 31) - (1 << 24) + 1  # 2130706433
BABYBEAR_P = (1 << 31) - (1 << 27) + 1   # 2013265921


def ground_truth_r1cs_gadget(name: str, x: list[int], p: int) -> list[int]:
    if name == "rv32i_alu_mux8":
        b0, b1, b2 = x[0], x[1], x[2]
        rs = x[3:11]
        acc = 0
        for i in range(8):
            l0 = b0 if ((i >> 2) & 1) else (1 - b0)
            l1 = b1 if ((i >> 1) & 1) else (1 - b1)
            l2 = b2 if (i & 1) else (1 - b2)
            acc = (acc + l0 * l1 * l2 * rs[i]) % p
        return [acc]

    if name == "rv32im_full_decode16":
        b = x[0:4]
        rs = x[4:20]
        acc = 0
        for i in range(16):
            m = 1
            for bit in range(4):
                lit = b[bit] if ((i >> (3 - bit)) & 1) else (1 - b[bit])
                m = (m * lit) % p
            acc = (acc + m * rs[i]) % p
        return [acc]

    if name == "leanisa_branch_cond4":
        br, f0, f1, z, lt, pc, pc_jump = x
        cond = (
            (1 - f1) * (1 - f0) * z
            + (1 - f1) * f0 * (1 - z)
            + f1 * (1 - f0) * lt
            + f1 * f0 * (1 - lt)
        ) % p
        take = (br * cond) % p
        pc_next = (take * pc_jump + (1 - take) * (pc + 4)) % p
        return [pc_next]

    if name == "poseidon2_koalabear_x3":
        return [pow(x[0], 3, p)]

    if name == "poseidon2_babybear_x7":
        return [pow(x[0], 7, p)]

    if name == "keccak_chi_row5":
        outs = []
        for i in range(5):
            ai = x[i]
            ai1 = x[(i + 1) % 5]
            ai2 = x[(i + 2) % 5]
            and_t = ((1 - ai1) * ai2) % p
            yi = (ai + and_t - 2 * ai * and_t) % p
            outs.append(yi)
        return outs

    raise ValueError(f"Unknown R1CS gadget: {name}")


def eval_causal_r1cs(sys_obj: dict, inputs: list[int], p: int) -> list[int]:
    assert sys_obj["prime"] == p
    num_w = sys_obj["num_witness"]
    a_rows = sys_obj["A"]
    b_rows = sys_obj["B"]
    c_rows = sys_obj["C"]
    solve_col = sys_obj["solve_col"]

    nnz = sum(len(r) for r in a_rows) + sum(len(r) for r in b_rows) + sum(len(r) for r in c_rows)
    assert nnz == sys_obj["r1cs_nnz"]
    assert abs((20.0 * sys_obj["num_constraints"] + 0.05 * nnz) - sys_obj["mdl_cost"]) < 1e-5

    w = [0] * num_w
    assigned = [False] * num_w
    w[0] = 1
    assigned[0] = True
    for i, v in enumerate(inputs):
        w[1 + i] = v % p
        assigned[1 + i] = True

    def dot_r(row: list[list[int]]) -> int:
        acc = 0
        for col, coeff in row:
            assert assigned[col], f"Unassigned col {col}"
            acc = (acc + coeff * w[col]) % p
        return acc

    for r_idx in range(sys_obj["num_constraints"]):
        av = dot_r(a_rows[r_idx])
        bv = dot_r(b_rows[r_idx])
        prod = (av * bv) % p
        scol = solve_col[r_idx]
        c_rest = 0
        s_coeff = 0
        for col, coeff in c_rows[r_idx]:
            if col == scol:
                s_coeff = coeff % p
            else:
                assert assigned[col], f"C row {r_idx} unassigned col {col}"
                c_rest = (c_rest + coeff * w[col]) % p
        assert s_coeff != 0
        w[scol] = ((prod - c_rest) * pow(s_coeff, p - 2, p)) % p
        assigned[scol] = True
        assert prod == dot_r(c_rows[r_idx]), f"R1CS row {r_idx} failed"

    return [w[c] for c in sys_obj["output_cols"]]


def ground_truth_bilinear_sympy(name: str, a_s: list[sp.Symbol], b_s: list[sp.Symbol]) -> list[sp.Expr]:
    if name in ("fp4_koalabear_tower_mdl", "fp4_koalabear_r1cs_7mult"):
        # (a0 + a1 X + a2 X^2 + a3 X^3)(b0 + b1 X + b2 X^2 + b3 X^3) mod (X^4 - 3)
        outs = [sp.Integer(0) for _ in range(4)]
        for i in range(4):
            for j in range(4):
                c = 3 if (i + j) >= 4 else 1
                outs[(i + j) % 4] += c * a_s[i] * b_s[j]
        return [sp.expand(o) for o in outs]

    if name in ("binius_gf2_4_1part_mdl", "binius_gf2_4_2part_xor_mdl"):
        # Wiedemann Binary Tower F_{2^4} = F_2[x0, x1] / (x0^2 + x0 + 1, x1^2 + x1*x0 + 1)
        # Basis: 1, x0, x1, x0*x1
        x0, x1 = sp.symbols("x0 x1")
        basis = [sp.Integer(1), x0, x1, x0 * x1]
        A_el = sum(a_s[i] * basis[i] for i in range(4))
        B_el = sum(b_s[j] * basis[j] for j in range(4))
        prod = sp.expand(A_el * B_el)
        # Reduce high powers of x1 then x0 over GF(2): x1^2 -> x0*x1 + 1, x0^2 -> x0 + 1
        prod = sp.Poly(prod, x1).rem(sp.Poly(x1**2 - x0 * x1 - 1, x1)).as_expr()
        prod = sp.Poly(sp.expand(prod), x0).rem(sp.Poly(x0**2 - x0 - 1, x0)).as_expr()
        prod = sp.expand(prod)
        p_xy = sp.Poly(prod, x0, x1)
        c0 = p_xy.coeff_monomial(1)
        c1 = p_xy.coeff_monomial(x0)
        c2 = p_xy.coeff_monomial(x1)
        c3 = p_xy.coeff_monomial(x0 * x1)
        return [sp.expand(c0), sp.expand(c1), sp.expand(c2), sp.expand(c3)]

    if name in ("evm_u256_4limb_karatsuba_mdl", "evm_u256_4limb_toom4_r1cs"):
        outs = [sp.Integer(0) for _ in range(7)]
        for i in range(4):
            for j in range(4):
                outs[i + j] += a_s[i] * b_s[j]
        return [sp.expand(o) for o in outs]

    if name == "eip197_bn254_fp2":
        return [sp.expand(a_s[0] * b_s[0] - a_s[1] * b_s[1]), sp.expand(a_s[0] * b_s[1] + a_s[1] * b_s[0])]

    if name in ("eip197_bn254_fp3_karatsuba", "eip197_bn254_fp3_toom3_r1cs"):
        outs = [sp.Integer(0) for _ in range(3)]
        for i in range(3):
            for j in range(3):
                c = 2 if (i + j) >= 3 else 1
                outs[(i + j) % 3] += c * a_s[i] * b_s[j]
        return [sp.expand(o) for o in outs]

    raise ValueError(f"Unknown bilinear benchmark: {name}")


def eval_cse_sympy(prog: dict, env_in: dict[str, sp.Expr]) -> list[sp.Expr]:
    env = dict(env_in)
    assert len(prog["steps"]) == prog["num_additions"]
    for st in prog["steps"]:
        env[st["out"]] = sp.expand(st["lhs_sign"] * env[st["lhs"]] + st["rhs_sign"] * env[st["rhs"]])
    outs = []
    for ro in prog["row_outputs"]:
        if ro["sign"] == 0 or ro["wire"] == "0":
            outs.append(sp.Integer(0))
        else:
            outs.append(sp.expand(ro["sign"] * env[ro["wire"]]))
    return outs


def main() -> None:
    here = Path(__file__).resolve().parent
    data = json.loads((here / "results.json").read_text())
    assert data["koalabear_prime"] == KOALABEAR_P
    assert data["babybear_prime"] == BABYBEAR_P
    rng = random.Random(20261202)

    print("=== [1] Verifying 6 RV32IM / leanISA / Poseidon2 / Keccak R1CS Gadgets (200 Trials Each) ===")
    for g in data["r1cs_gadgets"]:
        gname = g["name"]
        p = g["prime"]
        n_in = len(g["input_names"])
        for mode in ("naive", "unhandicapped_cse", "sim"):
            sys_obj = g[mode]
            for trial in range(200):
                if trial < 16:
                    # Boolean selector / corner inputs
                    inputs = [((trial >> (i % 4)) & 1) if i < 5 else rng.randrange(0, p) for i in range(n_in)]
                else:
                    inputs = [rng.randrange(0, p) for _ in range(n_in)]
                got = eval_causal_r1cs(sys_obj, inputs, p)
                want = ground_truth_r1cs_gadget(gname, inputs, p)
                assert got == want, f"R1CS mismatch on {gname} [{mode}] trial {trial}: {got} != {want}"

        cn = g["naive"]["num_constraints"]
        cc = g["unhandicapped_cse"]["num_constraints"]
        cs = g["sim"]["num_constraints"]
        nnz_s = g["sim"]["r1cs_nnz"]
        print(
            f"  [PASS] {gname:<26} | Naive={cn:>2} -> UnhandCSE={cc:>2} -> Sim={cs:>2} "
            f"(nnz={nnz_s:>2}) | 200/200 F_p R1CS checks exact"
        )

    print("\n=== [2] Symbolic & Exhaustive Verification of Discrete Tower & Limb Bilinear Gadgets ===")
    for b in data["discrete_bilinear_towers"]:
        bname = b["name"]
        domain = b["domain"]
        a_s = [sp.Symbol(s) for s in b["a_names"]]
        b_s = [sp.Symbol(s) for s in b["b_names"]]
        gt = ground_truth_bilinear_sympy(bname, a_s, b_s)

        prods = b["products"]
        assert len(prods) == b["discovered_rank"]
        m_exprs = []
        for pr in prods:
            if domain == "GF2":
                assert set(pr["u"]).issubset({0, 1}) and set(pr["v"]).issubset({0, 1}) and set(pr["w"]).issubset({0, 1})
            elif domain == "Z":
                assert set(pr["u"]).issubset({-1, 0, 1}) and set(pr["v"]).issubset({-1, 0, 1}) and set(pr["w"]).issubset({-1, 0, 1})
            else:
                assert set(pr["u"]).issubset({-1, 0, 1}) and set(pr["v"]).issubset({-1, 0, 1}) and set(pr["w"]).issubset(set(range(-3, 4)))
            lhs = sum(c * s for c, s in zip(pr["u"], a_s))
            rhs = sum(c * s for c, s in zip(pr["v"], b_s))
            m_exprs.append(sp.expand(lhs * rhs))

        for k, gk in enumerate(gt):
            recon = sp.expand(sum(pr["w"][k] * m_exprs[r] for r, pr in enumerate(prods)))
            if domain == "GF2":
                assert sp.Poly(recon - gk, *(a_s + b_s), modulus=2).is_zero, f"GF2 mismatch on {bname} out {k}"
            else:
                assert sp.expand(recon - gk) == 0, f"Z mismatch on {bname} out {k}"

        # Verify CSE linear circuit symbolically
        cse = b["linear_cse_circuit"]
        u_o = eval_cse_sympy(cse["u_pre_additions"], dict(zip(b["a_names"], a_s)))
        v_o = eval_cse_sympy(cse["v_pre_additions"], dict(zip(b["b_names"], b_s)))
        m_env = {f"m{r + 1}": sp.expand(u_o[r] * v_o[r]) for r in range(len(prods))}
        f_o = eval_cse_sympy(cse["w_post_additions"], m_env)
        for k, gk in enumerate(gt):
            if domain == "GF2":
                assert sp.Poly(f_o[k] - gk, *(a_s + b_s), modulus=2).is_zero
            else:
                assert sp.expand(f_o[k] - gk) == 0

        # Exhaustive 256-pair test on Wiedemann GF(2^4); 200 random KoalaBear tests on prime-field towers
        if domain == "GF2":
            for a_mask in range(16):
                av = [(a_mask >> i) & 1 for i in range(4)]
                for b_mask in range(16):
                    bv = [(b_mask >> j) & 1 for j in range(4)]
                    ms = [(sum(pr["u"][i] * av[i] for i in range(4)) & 1) & (sum(pr["v"][j] * bv[j] for j in range(4)) & 1) for pr in prods]
                    got = [sum(pr["w"][k] * ms[r] for r, pr in enumerate(prods)) & 1 for k in range(4)]
                    sub_map = {**dict(zip(a_s, av)), **dict(zip(b_s, bv))}
                    want = [int(gk.subs(sub_map)) & 1 for gk in gt]
                    assert got == want
        else:
            for _ in range(200):
                av = [rng.randrange(0, KOALABEAR_P) for _ in range(b["m"])]
                bv = [rng.randrange(0, KOALABEAR_P) for _ in range(b["n"])]
                ms = [
                    (sum(pr["u"][i] * av[i] for i in range(b["m"])) * sum(pr["v"][j] * bv[j] for j in range(b["n"]))) % KOALABEAR_P
                    for pr in prods
                ]
                got = [sum(pr["w"][k] * ms[r] for r, pr in enumerate(prods)) % KOALABEAR_P for k in range(b["p"])]
                sub_map = {**dict(zip(a_s, av)), **dict(zip(b_s, bv))}
                want = [int(gk.subs(sub_map)) % KOALABEAR_P for gk in gt]
                assert got == want

        print(
            f"  [PASS] {bname:<30} | Rank {b['naive_mults']:>2} -> {b['discovered_rank']:>2} "
            f"(K_ref={b['reference_karatsuba_mults']}) | CSE_Adds={b['discovered_cse_adds']:>2} | SymPy+200x exact"
        )

    print("\n=== [3] Symbolic & R1CS Verification of KoalaBear Witness-Compressed Tower/Limb Gadgets ===")
    for rb in data["r1cs_witness_bilinear"]:
        bname = rb["name"]
        p = rb["prime"]
        assert p == KOALABEAR_P
        a_s = [sp.Symbol(s) for s in rb["a_names"]]
        b_s = [sp.Symbol(s) for s in rb["b_names"]]
        gt = ground_truth_bilinear_sympy(bname, a_s, b_s)

        prods = rb["products"]
        assert len(prods) == rb["discovered_rank"]
        m_exprs = [
            sp.expand(sum(c * s for c, s in zip(pr["u"], a_s)) * sum(c * s for c, s in zip(pr["v"], b_s)))
            for pr in prods
        ]
        for k, gk in enumerate(gt):
            recon = sp.expand(sum(pr["w_fp"][k] * m_exprs[r] for r, pr in enumerate(prods)))
            diff_poly = sp.Poly(recon - gk, *(a_s + b_s), modulus=p)
            assert diff_poly.is_zero, f"KoalaBear symbolic identity failed on {bname} output {k}"

        # Verify exported R-row R1CS system `(A w) o (B w) == C w (mod p)` + output invertibility across 200 random trials!
        sys_obj = rb["r1cs"]
        assert sys_obj["num_constraints"] == rb["discovered_rank"]
        out_cols = sys_obj["output_cols"]
        # Check that the `p_out x p_out` submatrix of C on output rows x output_cols is invertible mod p!
        p_out = len(out_cols)
        r_tot = sys_obj["num_constraints"]
        c_sub = sp.Matrix(p_out, p_out, lambda rr, cc: dict(sys_obj["C"][r_tot - p_out + rr]).get(out_cols[cc], 0))
        assert int(c_sub.det()) % p != 0, f"Output block of C is singular on {bname}!"

        for _ in range(200):
            av = [rng.randrange(0, p) for _ in range(rb["m"])]
            bv = [rng.randrange(0, p) for _ in range(rb["n"])]
            inputs = av + bv
            sub_map = {**dict(zip(a_s, av)), **dict(zip(b_s, bv))}
            want = [int(gk.subs(sub_map)) % p for gk in gt]

            # Solve witness vector `w` SOLELY from `(A, B, C)` via linear system on `C`!
            num_w = sys_obj["num_witness"]
            w = [0] * num_w
            w[0] = 1
            for idx, val in enumerate(inputs):
                w[1 + idx] = val

            # Rows `0 .. r_tot - p_out` solve auxiliary witnesses directly; last `p_out` rows solve `out_cols` via `c_sub^{-1}`!
            n_aux = r_tot - p_out
            for r_i in range(n_aux):
                aval = sum(c * w[col] for col, c in sys_obj["A"][r_i]) % p
                bval = sum(c * w[col] for col, c in sys_obj["B"][r_i]) % p
                scol = sys_obj["solve_col"][r_i]
                w[scol] = (aval * bval) % p

            rhs_vec = []
            for rr in range(p_out):
                r_i = n_aux + rr
                aval = sum(c * w[col] for col, c in sys_obj["A"][r_i]) % p
                bval = sum(c * w[col] for col, c in sys_obj["B"][r_i]) % p
                known_c = sum(c * w[col] for col, c in sys_obj["C"][r_i] if col not in out_cols) % p
                rhs_vec.append((aval * bval - known_c) % p)

            c_sub_inv = c_sub.inv_mod(p)
            solved_outs = [int(x) % p for x in list(c_sub_inv * sp.Matrix(rhs_vec))]
            for col, val in zip(out_cols, solved_outs):
                w[col] = val

            # Verify ALL `r_tot` R1CS quadratic constraints `(A_r . w) * (B_r . w) == (C_r . w) mod p`
            for r_i in range(r_tot):
                aval = sum(c * w[col] for col, c in sys_obj["A"][r_i]) % p
                bval = sum(c * w[col] for col, c in sys_obj["B"][r_i]) % p
                cval = sum(c * w[col] for col, c in sys_obj["C"][r_i]) % p
                assert (aval * bval) % p == cval
            assert solved_outs == want, f"R1CS witness output mismatch on {bname}: {solved_outs} != {want}"

        print(
            f"  [PASS] {bname:<30} | Naive={rb['naive_mults']:>2} -> Karatsuba={rb['reference_karatsuba_mults']} "
            f"-> Sim_R1CS={rb['discovered_rank']} (nnz={sys_obj['r1cs_nnz']}) | SymPy+200x R1CS exact"
        )

    print("\nALL LEAN ETHEREUM (eth_zkvm) R1CS, KOALABEAR WHIR F_p^4, BINIUS F_2^4, & U256 CHECKS PASSED 100%.")


if __name__ == "__main__":
    main()
