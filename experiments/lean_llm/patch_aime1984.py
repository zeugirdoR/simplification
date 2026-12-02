import json
import pathlib
import sys

ROOT = pathlib.Path("/home/crod569/antigravity/simplification/experiments/lean_llm")
sys.path.insert(0, str(ROOT))

import antiunify_mdl
import compress_dsv2_minif2f as comp

def main():
    jpath = ROOT / "results.json"
    data = json.loads(jpath.read_text())

    p = next(ROOT.rglob("aime_1984_p7.lean"))
    name, sig, body = comp.extract_theorem_block(p.read_text())
    sig_clean = comp.sanitize_notation(sig)
    body_clean = comp.sanitize_notation(body)
    cands = antiunify_mdl.discover_two_part_mdl_antiunification(sig_clean, body_clean)
    tag, c_body = cands[0]
    checked = comp.run_lean_batch_check([(tag, sig_clean, c_body)], heartbeats=600000)
    assert tag in checked, "Failed C++ kernel check!"
    _, tr, dg = checked[tag]
    full_c = sig_clean + "\n" + "\n".join("  " + l for l in c_body.splitlines() if l.strip())
    c_loc = len([l for l in full_c.splitlines() if l.strip() and not l.strip().startswith("--")])
    c_chars = len(full_c)

    for r in data["theorems"]:
        if r["name"] == name:
            r["strategy"] = tag
            r["best_loc"] = c_loc
            r["best_chars"] = c_chars
            r["best_kernel_tree"] = tr
            r["best_kernel_dag"] = dg
            r["best_code"] = full_c
            print(f"=== {name} ===")
            print(f"  strategy:    {r['strategy']}")
            print(f"  LoC:         {r['orig_loc']} -> {r['best_loc']} ({r['orig_loc']/r['best_loc']:.2f}x)")
            print(f"  chars:       {r['orig_chars']} -> {r['best_chars']} ({r['orig_chars']/r['best_chars']:.2f}x)")
            print(f"  kernel tree: {r['orig_kernel_tree']} -> {r['best_kernel_tree']} ({r['orig_kernel_tree']/r['best_kernel_tree']:.2f}x)")
            print(f"  kernel dag:  {r['orig_kernel_dag']} -> {r['best_kernel_dag']} ({r['orig_kernel_dag']/r['best_kernel_dag']:.2f}x)")
            break

    theorems = data["theorems"]
    data["total_orig_loc"] = sum(r["orig_loc"] for r in theorems)
    data["total_best_loc"] = sum(r["best_loc"] for r in theorems)
    data["total_orig_chars"] = sum(r["orig_chars"] for r in theorems)
    data["total_best_chars"] = sum(r["best_chars"] for r in theorems)
    data["total_orig_kernel_tree"] = sum(r["orig_kernel_tree"] for r in theorems)
    data["total_best_kernel_tree"] = sum(r["best_kernel_tree"] for r in theorems)
    data["total_orig_kernel_dag"] = sum(r["orig_kernel_dag"] for r in theorems)
    data["total_best_kernel_dag"] = sum(r["best_kernel_dag"] for r in theorems)
    jpath.write_text(json.dumps(data, indent=2))

    print("\n=== FINAL 20-THEOREM SUMMARY ===")
    for k, v in data.items():
        if k != "theorems":
            print(f"  {k}: {v}")
    print("\nPer-theorem table:")
    for r in theorems:
        print(
            f"  {r['name']:36s} | {r['orig_loc']:4d} -> {r['best_loc']:3d} LoC ({r['orig_loc']/r['best_loc']:5.1f}x) "
            f"| Tree {r['orig_kernel_tree']:7d} -> {r['best_kernel_tree']:7d} | DAG {r['orig_kernel_dag']:5d} -> {r['best_kernel_dag']:5d} | {r['strategy']}"
        )

if __name__ == "__main__":
    main()
