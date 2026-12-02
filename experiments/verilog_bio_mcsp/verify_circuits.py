#!/usr/bin/env python3
"""
Independent Bit-Exact Logical Equivalence Checker (LEC), Verilog (.v) Parser,
Cello {NOR2, NOT} & GRN Attractor Verifier, and MCSP Khrapchenko Bound Checker.
Zero external dependencies (pure Python 3 stdlib).
"""

import json
import os
import re
import sys
from pathlib import Path


# ==============================================================================
# 1. Independent Mathematical Ground-Truth Specifications
# ==============================================================================

def gf16_mul(a: int, b: int) -> int:
    p = 0
    for _ in range(4):
        if b & 1:
            p ^= a
        hi = a & 0x8
        a = (a << 1) & 0xF
        if hi:
            a ^= 0x3  # x^4 + x + 1
        b >>= 1
    return p


def gf16_inv(x: int) -> int:
    if x == 0:
        return 0
    acc = 1
    for _ in range(14):
        acc = gf16_mul(acc, x)
    # Double-check multiplicative inverse property: x * x^14 == 1 in GF(2^4)
    assert gf16_mul(x, acc) == 1
    return acc


def ground_truth_eval(bench_id: str, idx: int) -> list[int]:
    """Evaluate exact mathematical specification on integer bit-vector `idx`."""
    if bench_id == "cello_0x69_xnor_parity":
        return [1 if (idx.bit_count() % 2 == 0) else 0]
    elif bench_id == "cello_majority3":
        return [1 if idx.bit_count() >= 2 else 0]
    elif bench_id == "cello_mux4":
        s0 = (idx >> 0) & 1
        s1 = (idx >> 1) & 1
        d0 = (idx >> 2) & 1
        d1 = (idx >> 3) & 1
        return [d0 if (s0 == s1) else d1]
    elif bench_id == "cello_0xF601_4in":
        return [(0xF601 >> idx) & 1]
    elif bench_id == "cello_half_adder_2out":
        a = (idx >> 0) & 1
        b = (idx >> 1) & 1
        return [a ^ b, a & b]
    elif bench_id == "grn_lac_cellcycle":
        g0 = (idx >> 0) & 1
        g1 = (idx >> 1) & 1
        g2 = (idx >> 2) & 1
        g3 = (idx >> 3) & 1
        g4 = (idx >> 4) & 1
        g5 = (idx >> 5) & 1
        ng0 = g0
        ng1 = 1 if (g0 == 0 and g2 == 0) else 0
        ng2 = 1 if (g1 == 0 and g5 == 1 and (g0 == 1 or g2 == 1)) else 0
        ng3 = 1 if (((g0 == 1 and g2 == 1 and g5 == 1) or g3 == 1) and g4 == 0) else 0
        ng4 = 1 if (g3 == 0 and not (g0 == 1 and g2 == 1 and g5 == 1)) else 0
        ng5 = g5
        return [ng0, ng1, ng2, ng3, ng4, ng5]
    elif bench_id in ("gf16_sbox_area", "gf16_sbox_crypto_mc", "mcsp_gf16_sbox"):
        y = gf16_inv(idx & 0xF)
        return [(y >> b) & 1 for b in range(4)]
    elif bench_id in ("maj5", "mcsp_maj5"):
        return [1 if idx.bit_count() >= 3 else 0]
    elif bench_id == "popcount5":
        c = idx.bit_count()
        return [(c >> 0) & 1, (c >> 1) & 1, (c >> 2) & 1]
    elif bench_id == "mod3_6bit":
        return [1 if (idx % 3 == 0) else 0]
    elif bench_id == "bitnet_mac_slice":
        s = (idx >> 0) & 1
        nz = (idx >> 1) & 1
        x_raw = (idx >> 2) & 0xF
        x_val = x_raw - 16 if (x_raw & 8) else x_raw
        a_raw = (idx >> 6) & 0xF
        a_val = a_raw - 16 if (a_raw & 8) else a_raw
        w = 0 if nz == 0 else (-1 if s == 1 else 1)
        res = w * x_val + a_val
        assert -16 <= res <= 15
        return [(res >> b) & 1 for b in range(5)]
    elif bench_id == "mcsp_parity6_demorgan":
        return [idx.bit_count() & 1]
    else:
        raise ValueError(f"Unknown benchmark id: {bench_id}")


# ==============================================================================
# 2. Independent Synthesizable Verilog (.v) Parser & Simulator
# ==============================================================================

def parse_verilog_file(filepath: Path):
    text = filepath.read_text(encoding="utf-8")
    # Strip single-line comments
    lines = [re.sub(r"//.*$", "", ln).strip() for ln in text.splitlines()]
    clean = " ".join(ln for ln in lines if ln)

    m_mod = re.search(r"module\s+(\w+)\s*\((.*?)\)\s*;(.*)endmodule", clean)
    if not m_mod:
        raise ValueError(f"Failed to parse module structure in {filepath}")

    mod_name = m_mod.group(1)
    ports_blob = m_mod.group(2)
    body_blob = m_mod.group(3)

    inputs = []
    outputs = []
    for p in ports_blob.split(","):
        p = p.strip()
        m_in = re.match(r"input\s+wire\s+(\w+)$", p)
        m_out = re.match(r"output\s+wire\s+(\w+)$", p)
        if m_in:
            inputs.append(m_in.group(1))
        elif m_out:
            outputs.append(m_out.group(1))
        else:
            raise ValueError(f"Unrecognized port declaration '{p}' in {filepath}")

    internal_wires = set()
    assigns = []
    for stmt in body_blob.split(";"):
        stmt = stmt.strip()
        if not stmt:
            continue
        m_wire = re.match(r"wire\s+(\w+)$", stmt)
        if m_wire:
            internal_wires.add(m_wire.group(1))
            continue
        m_asg = re.match(r"assign\s+(\w+)\s*=\s*(.+)$", stmt)
        if m_asg:
            lhs, rhs = m_asg.group(1), m_asg.group(2).strip()
            assigns.append((lhs, rhs))
            continue
        raise ValueError(f"Unrecognized Verilog statement '{stmt}' in {filepath}")

    return {
        "module": mod_name,
        "inputs": inputs,
        "outputs": outputs,
        "wires": internal_wires,
        "assigns": assigns,
    }


def eval_verilog_rhs(rhs: str, env: dict[str, int]) -> tuple[int, str, list[str]]:
    """Evaluate a single gate or wire RHS in topological order; return (bit_val, op_kind, fanins)."""
    def val_of(tok: str) -> int:
        if tok == "1'b0":
            return 0
        if tok == "1'b1":
            return 1
        if tok not in env:
            raise KeyError(f"Wire '{tok}' used before definition (cycle or missing wire!)")
        return env[tok]

    # Constant or direct wire alias
    if re.match(r"^(1'b[01]|\w+)$", rhs):
        refs = [] if rhs.startswith("1'b") else [rhs]
        return val_of(rhs), "ALIAS", refs

    # Unary NOT: ~a
    m = re.match(r"^~\s*(\w+|1'b[01])$", rhs)
    if m:
        a = m.group(1)
        return 1 - val_of(a), "NOT", ([] if a.startswith("1'b") else [a])

    # NOR2: ~(a | b)
    m = re.match(r"^~\s*\(\s*(\w+|1'b[01])\s*\|\s*(\w+|1'b[01])\s*\)$", rhs)
    if m:
        a, b = m.group(1), m.group(2)
        refs = [x for x in (a, b) if not x.startswith("1'b")]
        return 1 - (val_of(a) | val_of(b)), "NOR2", refs

    # Binary gates: a & b, a | b, a ^ b
    m = re.match(r"^(\w+|1'b[01])\s*([&|^])\s*(\w+|1'b[01])$", rhs)
    if m:
        a, op, b = m.group(1), m.group(2), m.group(3)
        va, vb = val_of(a), val_of(b)
        refs = [x for x in (a, b) if not x.startswith("1'b")]
        if op == "&":
            return va & vb, "AND2", refs
        elif op == "|":
            return va | vb, "OR2", refs
        elif op == "^":
            return va ^ vb, "XOR2", refs

    # Ternary MUX2: s ? a : b
    m = re.match(r"^(\w+|1'b[01])\s*\?\s*(\w+|1'b[01])\s*:\s*(\w+|1'b[01])$", rhs)
    if m:
        s, a, b = m.group(1), m.group(2), m.group(3)
        vs, va, vb = val_of(s), val_of(a), val_of(b)
        refs = [x for x in (s, a, b) if not x.startswith("1'b")]
        return (va if vs == 1 else vb), "MUX2", refs

    raise ValueError(f"Unsupported Verilog RHS expression: '{rhs}'")


def verify_verilog_against_spec(filepath: Path, bench_id: str) -> dict:
    parsed = parse_verilog_file(filepath)
    inputs = parsed["inputs"]
    outputs = parsed["outputs"]
    n = len(inputs)
    total_vecs = 1 << n

    # Track structural fanout on vector 0
    fanout_counts = {w: 0 for w in parsed["wires"]}
    op_counts = {"NOT": 0, "NOR2": 0, "AND2": 0, "OR2": 0, "XOR2": 0, "MUX2": 0}

    mismatches = 0
    for vec in range(total_vecs):
        env = {}
        for i, inp in enumerate(inputs):
            env[inp] = (vec >> i) & 1

        for lhs, rhs in parsed["assigns"]:
            val, op_kind, refs = eval_verilog_rhs(rhs, env)
            env[lhs] = val
            if vec == 0:
                if op_kind != "ALIAS":
                    op_counts[op_kind] += 1
                for r in refs:
                    if r in fanout_counts:
                        fanout_counts[r] += 1

        got = [env[o] for o in outputs]
        exp = ground_truth_eval(bench_id, vec)
        if got != exp:
            mismatches += 1

    max_fanout = max(fanout_counts.values(), default=0)
    return {
        "mismatches": mismatches,
        "num_vectors": total_vecs,
        "op_counts": op_counts,
        "max_internal_fanout": max_fanout,
    }


# ==============================================================================
# 3. Independent JSON Netlist Simulator (Cello {NOR2, NOT} & GRN Attractors)
# ==============================================================================

def simulate_json_netlist(net_obj: dict, bench_id: str, require_cello_nor: bool = False):
    inputs = net_obj["inputs"]
    outputs = net_obj["outputs"]
    gates = net_obj["gates"]
    n = len(inputs)
    total_vecs = 1 << n

    if require_cello_nor:
        for g in gates:
            if g["op"] not in ("NOR2", "NOT"):
                raise AssertionError(
                    f"Cello basis violation in {bench_id}: illegal gate {g['op']}"
                )

    mismatches = 0
    transition_map = []
    for vec in range(total_vecs):
        env = {"0": 0, "1": 1}
        for i, inp in enumerate(inputs):
            env[inp] = (vec >> i) & 1
        for g in gates:
            op = g["op"]
            args = [env[a] for a in g["args"]]
            if op == "NOT":
                env[g["wire"]] = 1 - args[0]
            elif op == "NOR2":
                env[g["wire"]] = 1 - (args[0] | args[1])
            elif op == "AND2":
                env[g["wire"]] = args[0] & args[1]
            elif op == "OR2":
                env[g["wire"]] = args[0] | args[1]
            elif op == "XOR2":
                env[g["wire"]] = args[0] ^ args[1]
            elif op == "MUX2":
                env[g["wire"]] = args[1] if args[0] == 1 else args[2]
            else:
                raise ValueError(f"Unknown JSON gate op: {op}")

        got = [env[o["driver"]] for o in outputs]
        exp = ground_truth_eval(bench_id, vec)
        if got != exp:
            mismatches += 1
        if len(outputs) == n:
            nxt = sum((got[b] << b) for b in range(n))
            transition_map.append(nxt)

    return mismatches, total_vecs, transition_map


def compute_attractors(transition_map: list[int]):
    num_states = len(transition_map)
    fixed_points = []
    cycles = []
    dest_of = {}

    for s in range(num_states):
        seen = []
        cur = s
        while cur not in seen and cur not in dest_of:
            seen.append(cur)
            cur = transition_map[cur]
        if cur in dest_of:
            rep = dest_of[cur]
        else:
            idx = seen.index(cur)
            cyc = seen[idx:]
            m = min(cyc)
            rot = cyc.index(m)
            canon = tuple(cyc[rot:] + cyc[:rot])
            rep = canon
            if len(canon) == 1:
                fixed_points.append(canon[0])
            else:
                cycles.append(canon)
        for node in seen:
            dest_of[node] = rep

    basins = {}
    for s, rep in dest_of.items():
        basins[rep] = basins.get(rep, 0) + 1
    return sorted(fixed_points), sorted(cycles), basins


def compute_khrapchenko_bound(num_vars: int, bench_id: str) -> float:
    total = 1 << num_vars
    vals = [ground_truth_eval(bench_id, x)[0] for x in range(total)]
    a_cnt = sum(1 for v in vals if v == 1)
    b_cnt = total - a_cnt
    edges = 0
    for x in range(total):
        if vals[x] == 1:
            for bit in range(num_vars):
                if vals[x ^ (1 << bit)] == 0:
                    edges += 1
    return (edges * edges) / (a_cnt * b_cnt)


# ==============================================================================
# 4. Main Verification Suite
# ==============================================================================

def main():
    root = Path(__file__).resolve().parent
    res_path = root / "results.json"
    v_dir = root / "verilog_out"

    if not res_path.exists():
        print("ERROR: results.json not found!", file=sys.stderr)
        sys.exit(1)

    data = json.loads(res_path.read_text(encoding="utf-8"))
    total_circuits_checked = 0
    total_vectors_simulated = 0

    print("==========================================================================")
    print("  Independent Verification: Verilog (.v), Cello DNA {NOR2,NOT}, & MCSP    ")
    print("==========================================================================")

    # 1. Verify Domain A Cello {NOR2, NOT} & GRN Attractors
    print("\n[1/3] Verifying Domain A Cello {NOR2, NOT} & GRN Netlists from results.json...")
    for entry in data["domain_a_cello_dna"]:
        bid = entry["id"]
        maps = {}
        variants = ("orig", "greedy_strash", "greedy", "sim") if "greedy_strash" in entry else ("orig", "greedy", "sim")
        for variant in variants:
            mism, nvec, tmap = simulate_json_netlist(
                entry[variant], bid, require_cello_nor=True
            )
            assert mism == 0, f"LEC MISMATCH in Domain A {bid} ({variant}): {mism}"
            total_circuits_checked += 1
            total_vectors_simulated += nvec
            maps[variant] = tmap
        gates_o = entry["orig"]["metrics"]["total_gates"]
        gates_gs = entry.get("greedy_strash", entry["greedy"])["metrics"]["total_gates"]
        gates_g = entry["greedy"]["metrics"]["total_gates"]
        gates_s = entry["sim"]["metrics"]["total_gates"]
        print(
            f"  PASS {bid:24s} | {1 << entry['orig']['num_inputs']:4d} vecs x {len(variants)} netlists | "
            f"NOR/NOT gates: {gates_o:2d} -> strash {gates_gs:2d} -> FRAIG {gates_g:2d} -> Sim {gates_s:2d} (0 mismatches)"
        )
        if bid == "grn_lac_cellcycle":
            assert maps["orig"] == maps["greedy"] == maps["sim"], "GRN state transition mismatch!"
            fp_o, cyc_o, bas_o = compute_attractors(maps["orig"])
            fp_s, cyc_s, bas_s = compute_attractors(maps["sim"])
            assert (fp_o, cyc_o, bas_o) == (fp_s, cyc_s, bas_s), "GRN attractors mismatch!"
            print(
                f"       -> Verified GRN {len(maps['sim'])}-state transition map & attractors: "
                f"{len(fp_s)} fixed points {fp_s}, {len(cyc_s)} limit cycles {cyc_s}"
            )

    # 2. Verify Domain B Synthesizable Verilog (.v) Files
    print("\n[2/3] Parsing & Simulating Domain B Synthesizable Verilog (.v) Files...")
    for entry in data["domain_b_verilog_rtl"]:
        bid = entry["id"]
        vfiles = entry["verilog_files"]
        stats = {}
        for variant in ("orig", "greedy", "sim"):
            vpath = root / vfiles[variant]
            assert vpath.exists(), f"Missing Verilog file: {vpath}"
            res = verify_verilog_against_spec(vpath, bid)
            assert res["mismatches"] == 0, (
                f"LEC MISMATCH in Verilog {vpath}: {res['mismatches']} errors"
            )
            total_circuits_checked += 1
            total_vectors_simulated += res["num_vectors"]
            stats[variant] = res
            # Cross-check parsed gate counts against JSON metrics
            jm = entry[variant]["metrics"]
            oc = res["op_counts"]
            assert oc["AND2"] == jm["and_count"], f"AND count mismatch in {vpath}"
            assert oc["XOR2"] == jm["xor_count"], f"XOR count mismatch in {vpath}"
            assert oc["OR2"] == jm["or_count"], f"OR count mismatch in {vpath}"
            assert oc["NOT"] == jm["not_count"], f"NOT count mismatch in {vpath}"
            assert oc["MUX2"] == jm["mux_count"], f"MUX count mismatch in {vpath}"

        print(
            f"  PASS {bid:24s} | {stats['sim']['num_vectors']:4d} vecs x 3 .v files | "
            f"Sim ops={stats['sim']['op_counts']} (0 mismatches)"
        )

    # 3. Verify Domain C MCSP Formula (NC^1, fanout=1) vs. DAG (P/poly) & Khrapchenko Bound
    print("\n[3/3] Verifying Domain C MCSP Formula (fanout=1) vs. DAG & Khrapchenko Bounds...")
    for entry in data["domain_c_mcsp_complexity"]:
        bid = entry["id"]
        vfiles = entry["verilog_files"]
        for variant_key, json_key in [
            ("orig", "orig_formula"),
            ("sim_formula", "sim_single_part_formula"),
            ("sim_dag", "sim_two_part_dag"),
        ]:
            vpath = root / vfiles[variant_key]
            assert vpath.exists(), f"Missing MCSP Verilog file: {vpath}"
            res = verify_verilog_against_spec(vpath, bid)
            assert res["mismatches"] == 0, f"LEC MISMATCH in {vpath}"
            total_circuits_checked += 1
            total_vectors_simulated += res["num_vectors"]

            if variant_key in ("orig", "sim_formula"):
                assert res["max_internal_fanout"] <= 1, (
                    f"Formula tree fanout violation in {vpath}: max_fanout={res['max_internal_fanout']}"
                )

        if bid == "mcsp_parity6_demorgan":
            k_bound = compute_khrapchenko_bound(6, bid)
            assert abs(k_bound - 36.0) < 1e-9, f"Expected Khrapchenko=36, got {k_bound}"
            f_leaves = entry["sim_single_part_formula"]["metrics"]["formula_leaves"]
            f_bin = entry["sim_single_part_formula"]["metrics"]["binary_gates"]
            d_bin = entry["sim_two_part_dag"]["metrics"]["binary_gates"]
            assert f_leaves >= 36, (
                f"Khrapchenko bound violated: formula_leaves={f_leaves} < 36!"
            )
            assert f_bin == f_leaves - 1, "De Morgan binary tree identity B = L - 1 failed!"
            assert d_bin < 36, (
                f"Expected Two-Part DAG to break Khrapchenko formula bound, got {d_bin}"
            )
            print(
                f"  PASS {bid:24s} | Khrapchenko K(PARITY_6) = {k_bound:.1f} | "
                f"Formula leaves = {f_leaves} (>= 36, fanout=1) vs. DAG binary gates = {d_bin} (< 36)!"
            )
        else:
            f_ops = entry["sim_single_part_formula"]["metrics"]["total_gates"]
            d_ops = entry["sim_two_part_dag"]["metrics"]["total_gates"]
            print(
                f"  PASS {bid:24s} | Formula total ops = {f_ops} (fanout=1) vs. "
                f"Two-Part DAG total gates = {d_ops}!"
            )

    # Ensure no unverified .v files exist in verilog_out/
    all_v_files = list(v_dir.glob("*.v"))
    assert len(all_v_files) == 27, f"Expected 27 .v files, found {len(all_v_files)}"

    print("\n--------------------------------------------------------------------------")
    print(
        f"Verified {total_circuits_checked} circuits ({len(all_v_files)} Verilog .v files + "
        f"{total_circuits_checked - len(all_v_files)} Cello JSON netlists) across {total_vectors_simulated:,} input vector evaluations: "
        f"0 truth-table mismatches!"
    )
    print("ALL VERILOG, BIO-DNA, AND MCSP CIRCUITS PASSED 100% EXACT LEC!")


if __name__ == "__main__":
    main()
