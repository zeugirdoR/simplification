#!/usr/bin/env python3
"""
Two-Part MDL Structural X-Ray & Live Algebraic/Kernel Pilot on lsernau/grh-lean
(`grh/` Readable Edition vs. `grh-compact/` Compact Edition).

Part 1:
  1. Exact Full-Corpus Census across all .lean files in grh/ and grh-compact/
  2. Empirical Proof of the Source-Golf vs. Kernel-Bloat Paradox (300k LoC / 4.49 GB -> 76k LoC / 5.17 GB)
  3. Exact Reachability & Dead-Code Compression from the 5 Main Theorems (src/Main.lean)
  4. Meta-Simmy Two-Part MDL Concept Bottleneck Ranking on grh/src/New (306 files)

Part 2a:
  Native Rust `sim_rs.Sim` symbolic simplification & Two-Part MDL dictionary invention
  on `star_inequality` (Readable & Compact formulations) and `primeRemainder` cancellation.
"""

from __future__ import annotations

import collections
import json
import math
import os
import re
import subprocess
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

REPO_ROOT = Path("/home/crod569/antigravity/simplification")
EXP_DIR = REPO_ROOT / "experiments" / "grh_mdl_xray"
GRH_ROOT = Path("/tmp/grh-lean")
LEAN_BIN = REPO_ROOT / ".toolchain" / "lean4" / "bin" / "lean"

sys.path.insert(0, str(REPO_ROOT / "python"))
from sim_rs import Sim, SimSession  # type: ignore

# Published lean4export sizes reported in lsernau/grh-lean READMEs:
# grh/GUIDE.md & README: ~300k LoC, 4.49 GB lean4export
# grh-compact/GUIDE.md & README: ~76k LoC, 5.17 GB lean4export
PUBLISHED_EXPORT_GB = {
    "grh": 4.49,
    "grh-compact": 5.17,
}

FIVE_ROOT_THEOREMS = [
    "riemannHypothesis",
    "riemannZeta_eq_zero_re",
    "LFunction_ne_zero_of_half_lt_re",
    "LFunction_eq_zero_re",
    "LFunction_eq_zero_re_of_isPrimitive",
]

DECL_KEYWORDS = {
    "theorem",
    "lemma",
    "def",
    "abbrev",
    "structure",
    "class",
    "instance",
    "inductive",
    "opaque",
    "axiom",
}

MODIFIER_WORDS = {
    "private",
    "protected",
    "noncomputable",
    "unsafe",
    "partial",
    "scoped",
    "local",
    "irreducible_def",
}

AUTOMATION_ATTR_PATTERNS = re.compile(
    r"\b(simp|simps|grind|aesop|ext|norm_cast|push_cast|fun_prop|measurability|"
    r"continuity|positivity|bound|instance|default_instance|refl|symm|trans|congr)\b"
)

STD_EXTERNAL_PREFIXES = {
    "Nat", "Int", "Rat", "Real", "Complex", "NNReal", "ENNReal",
    "Finset", "Set", "Multiset", "List", "Array", "Vector", "Fin",
    "Matrix", "Polynomial", "MvPolynomial", "PowerSeries",
    "Submodule", "Module", "Ideal", "RingHom", "AlgHom", "LinearMap", "LinearEquiv",
    "MulEquiv", "RingEquiv", "AlgEquiv", "Equiv",
    "Filter", "Topology", "Metric", "MeasureTheory", "Measure",
    "ZMod", "Units", "Associates", "UniqueFactorizationMonoid",
    "Function", "Prod", "Sum", "Option", "Bool", "String", "Char", "Subtype", "Quotient",
    "Order", "WithTop", "WithBot", " Classical", "Fintype", "Finite", "SetLike",
    "MonoidAlgebra", "AddMonoidAlgebra", "Finsupp", "DFinsupp", "Pi",
}

IDENT_CHAR_RE = re.compile(r"[A-Za-z0-9_₀₁₂₃₄₅₆₇₈₉ᵃᵇᶜᵈᵉᶠᵍʰⁱʲᵏˡᵐⁿᵒᵖʳˢᵗᵘᵛʷˣʸᶻ'!?α-ωΑ-Ωℂℝℚℤℕ𝓞ΦΨχζστρλμνδεηθικξπφψω]")


def strip_lean_comments(src: str) -> Tuple[List[str], List[str], List[str]]:
    """
    Lexes Lean 4 source accurately handling:
      - nested block comments `/- ... -/` (including `/--` and `/-!`)
      - line comments `-- ...`
      - string literals `"..."` and french-quote identifiers `«...»`
    Returns:
      raw_lines: original lines
      code_lines: lines with comments replaced by spaces (preserving column offsets)
      line_kinds: per-line tag in {"blank", "code", "doc_comment", "comment"}
    """
    n = len(src)
    out_chars = []
    i = 0
    block_depth = 0
    in_doc_block = False
    in_string = False
    in_guillemet = False

    # Track per-line whether it saw doc comment or regular comment
    cur_line_saw_doc = False
    cur_line_saw_comment = False
    line_doc_flags: List[bool] = []
    line_comment_flags: List[bool] = []

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if ch == "\n":
            out_chars.append("\n")
            line_doc_flags.append(cur_line_saw_doc or (block_depth > 0 and in_doc_block))
            line_comment_flags.append(cur_line_saw_comment or (block_depth > 0))
            cur_line_saw_doc = block_depth > 0 and in_doc_block
            cur_line_saw_comment = block_depth > 0
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out_chars.append("  ")
                i += 2
                continue
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                if block_depth == 0:
                    in_doc_block = False
                out_chars.append("  ")
                i += 2
                continue
            else:
                out_chars.append(" ")
                i += 1
                continue

        if in_string:
            out_chars.append(ch)
            if ch == "\\" and i + 1 < n and src[i + 1] != "\n":
                out_chars.append(src[i + 1])
                i += 2
                continue
            elif ch == '"':
                in_string = False
            i += 1
            continue

        if in_guillemet:
            out_chars.append(ch)
            if ch == "»":
                in_guillemet = False
            i += 1
            continue

        # Normal code state
        if ch == '"':
            in_string = True
            out_chars.append(ch)
            i += 1
            continue
        if ch == "«":
            in_guillemet = True
            out_chars.append(ch)
            i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            third = src[i + 2] if i + 2 < n else ""
            if third in ("-", "!"):
                in_doc_block = True
                cur_line_saw_doc = True
            cur_line_saw_comment = True
            out_chars.append("  ")
            i += 2
            continue
        if ch == "-" and nxt == "-":
            # Line comment until \n
            cur_line_saw_comment = True
            while i < n and src[i] != "\n":
                out_chars.append(" ")
                i += 1
            continue

        out_chars.append(ch)
        i += 1

    # Final line flags
    line_doc_flags.append(cur_line_saw_doc)
    line_comment_flags.append(cur_line_saw_comment)

    code_src = "".join(out_chars)
    raw_lines = src.split("\n")
    code_lines = code_src.split("\n")
    # If file ends with trailing newline, split("\n") adds an empty trailing element; drop it consistently
    if src.endswith("\n"):
        raw_lines.pop()
        code_lines.pop()
        line_doc_flags.pop()
        line_comment_flags.pop()

    line_kinds: List[str] = []
    for rline, cline, is_doc, is_comm in zip(raw_lines, code_lines, line_doc_flags, line_comment_flags):
        if rline.strip() == "":
            line_kinds.append("blank")
        elif cline.strip() != "":
            line_kinds.append("code")
        elif is_doc:
            line_kinds.append("doc_comment")
        else:
            line_kinds.append("comment")

    return raw_lines, code_lines, line_kinds


def strip_leading_attrs_and_context(s: str) -> Tuple[str, List[str]]:
    """
    Given a trimmed top-level code line, strips leading `@[...]` blocks and
    `omit ... in` / `include ... in` / `open ... in` prefixes, returning
    (remaining_str, extracted_attr_strings).
    """
    attrs: List[str] = []
    cur = s.lstrip()
    changed = True
    while changed:
        changed = False
        if cur.startswith("@["):
            depth = 0
            idx = 1
            while idx < len(cur):
                if cur[idx] == "[":
                    depth += 1
                elif cur[idx] == "]":
                    depth -= 1
                    if depth == 0:
                        attrs.append(cur[2:idx])
                        cur = cur[idx + 1:].lstrip()
                        changed = True
                        break
                idx += 1
            continue
        # Check `omit ... in `, `include ... in `, `open ... in `
        m_in = re.match(r"^(?:omit|include|open)\b.*?\bin\s+(.*)$", cur)
        if m_in:
            cur = m_in.group(1).lstrip()
            changed = True
            continue
    return cur, attrs


def parse_decl_header(s: str) -> Optional[Tuple[str, str]]:
    """
    Checks if `s` starts with optional modifiers followed by a declaration keyword.
    Returns (decl_kind, raw_decl_name_or_anon) or None.
    """
    tokens = s.split()
    if not tokens:
        return None
    idx = 0
    while idx < len(tokens) and tokens[idx] in MODIFIER_WORDS:
        if tokens[idx] == "irreducible_def":
            kind = "def"
            idx += 1
            name = extract_decl_name(tokens[idx:]) if idx < len(tokens) else "_anon"
            return kind, name
        idx += 1
    if idx >= len(tokens):
        return None
    kw = tokens[idx]
    if kw not in DECL_KEYWORDS:
        return None
    rest = " ".join(tokens[idx + 1:])
    if kw == "instance":
        # `instance : Foo` or `instance [Bar] : Foo` or `instance myInst ... : Foo`
        rest_l = rest.lstrip()
        if not rest_l or rest_l[0] in (":", "[", "{", "("):
            return kw, "_anon_instance"
    name = extract_decl_name_from_str(rest)
    return kw, name


def extract_decl_name_from_str(rest: str) -> str:
    rest = rest.lstrip()
    if not rest:
        return "_anon"
    if rest.startswith("«"):
        end = rest.find("»", 1)
        if end != -1:
            # Might continue with `.foo`
            i = end + 1
            while i < len(rest) and (rest[i] == "." or IDENT_CHAR_RE.match(rest[i])):
                i += 1
            return rest[:i].rstrip(".")
    # Read Lean identifier / dotted name (stopping at whitespace, `(`, `{`, `[`, `:`, `:=`)
    i = 0
    while i < len(rest):
        ch = rest[i]
        if ch in (" ", "\t", "(", "{", "[", ":", "=", "⦃", "where"):
            break
        i += 1
    name = rest[:i].strip().rstrip(".")
    return name if name else "_anon"


def extract_decl_name(tokens: List[str]) -> str:
    return extract_decl_name_from_str(" ".join(tokens))


@dataclass
class DeclInfo:
    decl_id: int
    edition: str
    rel_path: str
    module: str
    section_group: str  # "Lib", "New", "Root", "Other"
    new_pillar: str     # e.g. "Reduction", "Derivatives", ... or ""
    kind: str
    raw_name: str
    full_name: str
    short_name: str
    start_line: int     # 1-indexed
    end_line: int       # 1-indexed inclusive
    total_lines: int
    active_loc: int
    attrs: List[str]
    has_auto_attr: bool
    has_autoparam_by: bool
    code_text: str


@dataclass
class FileInfo:
    edition: str
    rel_path: str
    in_src: bool
    module: str
    section_group: str
    new_pillar: str
    total_lines: int
    blank_lines: int
    active_loc: int
    doc_comment_lines: int
    regular_comment_lines: int
    imports: List[str]
    open_namespaces: Set[str]
    attr_commands: List[str]
    set_options: List[str]
    seal_commands: int
    decl_ids: List[int] = field(default_factory=list)


TOP_COMMAND_PREFIXES = (
    "import ",
    "open ",
    "variable ",
    "variable(",
    "variable{",
    "variable[",
    "universe ",
    "namespace ",
    "section",
    "mutual",
    "end",
    "attribute ",
    "set_option ",
    "notation",
    " prefix",
    "infix",
    "postfix",
    "macro",
    "syntax",
    "elab",
    "seal ",
    "noncomputable section",
    "#check",
    "#eval",
    "#print",
    "export ",
    "alias ",
    "abbrev ",
    "def ",
    "lemma ",
    "theorem ",
    "structure ",
    "class ",
    "instance",
    "inductive ",
    "opaque ",
    "axiom ",
)


def classify_path(rel_path: str) -> Tuple[bool, str, str, str]:
    """
    Returns (in_src, module_name, section_group, new_pillar)
    """
    parts = Path(rel_path).parts
    if parts[0] == "src":
        in_src = True
        sub = parts[1:]
        mod_name = ".".join(sub)[:-5]  # strip .lean
        if sub[0] == "Lib":
            return True, mod_name, "Lib", ""
        elif sub[0] == "New":
            pillar = sub[1][:-5] if len(sub) == 2 and sub[1].endswith(".lean") else (sub[1] if len(sub) >= 2 else "Root")
            return True, mod_name, "New", pillar
        else:
            return True, mod_name, "Root", ""
    else:
        mod_name = ".".join(parts)[:-5]
        return False, mod_name, "Other", ""


# Precompile regexes for tactic & proof structure census
TACTIC_PATTERNS = {
    "grind": re.compile(r"\bgrind\b"),
    "grind_splits": re.compile(r"\bgrind\s*\(\s*splits\s*:="),
    "simp_family": re.compile(r"\b(?:simp|simp_all|simpa|simp_rw|dsimp)\b"),
    "simp_all": re.compile(r"\bsimp_all\b"),
    "omega_lia": re.compile(r"\b(?:omega|lia)\b"),
    "linarith": re.compile(r"\b(?:linarith|nlinarith)\b"),
    "ring_field": re.compile(r"\b(?:ring|ring_nf|field|field_simp)\b"),
    "aesop_tauto": re.compile(r"\b(?:aesop|tauto)\b"),
    "grw_gcongr": re.compile(r"\b(?:grw|gcongr)\b"),
    "bound_positivity": re.compile(r"\b(?:bound|positivity)\b"),
    "norm_num_cast": re.compile(r"\b(?:norm_num|norm_cast|push_cast)\b"),
    "seq_combinator": re.compile(r"<;>"),
    "repeat_all_goals": re.compile(r"\b(?:repeat|all_goals)\b"),
}

LOCAL_STEP_PATTERNS = {
    "have": re.compile(r"\bhave\b"),
    "let": re.compile(r"\blet\b"),
    "set": re.compile(r"\bset\b"),
    "suffices": re.compile(r"\bsuffices\b"),
    "calc": re.compile(r"\bcalc\b"),
    "obtain_rcases": re.compile(r"\b(?:obtain|rcases)\b"),
}

IDENT_TOKEN_RE = re.compile(
    r"[A-Za-z_α-ωΑ-Ωℂℝℚℤℕ𝓞ΦΨ][A-Za-z0-9_₀₁₂₃₄₅₆₇₈₉ᵃᵇᶜᵈᵉᶠᵍʰⁱʲᵏˡᵐⁿᵒᵖʳˢᵗᵘᵛʷˣʸᶻ'!?α-ωΑ-Ωℂℝℚℤℕ𝓞ΦΨ]*(?:\.[A-Za-z_α-ωΑ-Ωℂℝℚℤℕ𝓞ΦΨ][A-Za-z0-9_₀₁₂₃₄₅₆₇₇₈₉ᵃᵇᶜᵈᵉᶠᵍʰⁱʲᵏˡᵐⁿᵒᵖʳˢᵗᵘᵛʷˣʸᶻ'!?α-ωΑ-Ωℂℝℚℤℕ𝓞ΦΨ]*)*"
)


def parse_edition(edition_name: str, root_dir: Path) -> Dict:
    lean_files = sorted(root_dir.rglob("*.lean"))
    files_info: List[FileInfo] = []
    decls: List[DeclInfo] = []

    tactic_totals = collections.Counter()
    local_step_totals = collections.Counter()
    attr_grind_count = 0
    sorry_tokens_in_src = 0

    for fpath in lean_files:
        rel_path = str(fpath.relative_to(root_dir))
        in_src, mod_name, sec_group, new_pillar = classify_path(rel_path)
        raw_text = fpath.read_text(encoding="utf-8")
        raw_lines, code_lines, line_kinds = strip_lean_comments(raw_text)

        total_lines = len(raw_lines)
        blank_lines = sum(1 for k in line_kinds if k == "blank")
        active_loc = sum(1 for k in line_kinds if k == "code")
        doc_lines = sum(1 for k in line_kinds if k == "doc_comment")
        comm_lines = sum(1 for k in line_kinds if k == "comment")

        code_joined = "\n".join(code_lines)
        if in_src:
            # Check for actual sorry tactic/term token in active code
            sorry_tokens_in_src += len(re.findall(r"\bsorry\b", code_joined))
            for tname, pat in TACTIC_PATTERNS.items():
                tactic_totals[tname] += len(pat.findall(code_joined))
            for sname, pat in LOCAL_STEP_PATTERNS.items():
                local_step_totals[sname] += len(pat.findall(code_joined))
            attr_grind_count += len(re.findall(r"\[[^\]]*\bgrind\b[^\]]*\]", code_joined))

        imports: List[str] = []
        open_ns: Set[str] = set()
        attr_cmds: List[str] = []
        set_opts: List[str] = []
        seal_cmds = 0

        # Scope stack: list of (frame_kind, label, ns_segments)
        scope_stack: List[Tuple[str, str, List[str]]] = []
        in_mutual = 0

        pending_attrs: List[str] = []
        pending_start_line: Optional[int] = None
        in_multiline_attr = False
        multiline_attr_buf: List[str] = []
        multiline_attr_depth = 0

        # Active declaration being accumulated
        cur_decl: Optional[Dict] = None

        def close_cur_decl(stop_line_idx: int) -> None:
            nonlocal cur_decl
            if cur_decl is None:
                return
            s_idx = cur_decl["start_idx"]
            # Trim trailing non-code lines
            e_idx = stop_line_idx - 1
            while e_idx > s_idx and line_kinds[e_idx] != "code":
                e_idx -= 1
            d_total = e_idx - s_idx + 1
            d_active = sum(1 for idx in range(s_idx, e_idx + 1) if line_kinds[idx] == "code")
            d_code = "\n".join(code_lines[s_idx : e_idx + 1])

            # Check autoparam `:= by` inside signature (before top-level `:=` or `where`)
            # Specifically `(x : T := by ...)`
            has_autoparam_by = bool(re.search(r"\([^()]*:=\s*by\b", d_code))
            has_auto_attr = cur_decl["kind"] == "instance" or any(
                AUTOMATION_ATTR_PATTERNS.search(a) for a in cur_decl["attrs"]
            )

            did = len(decls)
            decls.append(
                DeclInfo(
                    decl_id=did,
                    edition=edition_name,
                    rel_path=rel_path,
                    module=mod_name,
                    section_group=sec_group,
                    new_pillar=new_pillar,
                    kind=cur_decl["kind"],
                    raw_name=cur_decl["raw_name"],
                    full_name=cur_decl["full_name"],
                    short_name=cur_decl["short_name"],
                    start_line=s_idx + 1,
                    end_line=e_idx + 1,
                    total_lines=d_total,
                    active_loc=max(1, d_active),
                    attrs=cur_decl["attrs"],
                    has_auto_attr=has_auto_attr,
                    has_autoparam_by=has_autoparam_by,
                    code_text=d_code,
                )
            )
            finfo_decl_ids.append(did)
            cur_decl = None

        finfo_decl_ids: List[int] = []

        for idx, cline in enumerate(code_lines):
            stripped = cline.strip()
            if not stripped:
                continue
            indent = len(cline) - len(cline.lstrip(" "))

            # Handle multi-line `@[ ... ]` started at top-level
            if in_multiline_attr:
                multiline_attr_buf.append(stripped)
                for ch in stripped:
                    if ch == "[":
                        multiline_attr_depth += 1
                    elif ch == "]":
                        multiline_attr_depth -= 1
                        if multiline_attr_depth <= 0:
                            in_multiline_attr = False
                            joined_attr = " ".join(multiline_attr_buf)
                            # Strip leading @[ and trailing ]
                            m_at = re.match(r"^@\[(.*)\](.*)$", joined_attr)
                            if m_at:
                                pending_attrs.append(m_at.group(1))
                                remainder = m_at.group(2).strip()
                                if remainder:
                                    stripped = remainder
                                    indent = 0
                                else:
                                    stripped = ""
                            multiline_attr_buf = []
                            break
                if in_multiline_attr or not stripped:
                    continue

            is_top = (indent == 0) or (in_mutual > 0 and indent <= 2)
            if not is_top:
                continue

            # Check `import`
            if stripped.startswith("import "):
                close_cur_decl(idx)
                pending_attrs.clear()
                pending_start_line = None
                for imp in stripped[len("import "):].split():
                    imports.append(imp.strip())
                continue

            # Check `namespace`
            m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.'«»α-ωΑ-Ωℂℝℚℤℕ]+)", stripped)
            if m_ns:
                close_cur_decl(idx)
                pending_attrs.clear()
                pending_start_line = None
                ns_str = m_ns.group(1)
                for seg in ns_str.split("."):
                    scope_stack.append(("namespace", seg, [seg]))
                open_ns.add(ns_str)
                continue

            # Check `section` or `noncomputable section`
            m_sec = re.match(r"^(?:noncomputable\s+)?section(?:\s+([A-Za-z0-9_.'«»α-ωΑ-Ωℂℝℚℤℕ]+))?\s*$", stripped)
            if m_sec:
                close_cur_decl(idx)
                pending_attrs.clear()
                pending_start_line = None
                sec_name = m_sec.group(1) or ""
                scope_stack.append(("section", sec_name, []))
                continue

            # Check `mutual`
            if re.match(r"^mutual\s*$", stripped):
                close_cur_decl(idx)
                pending_attrs.clear()
                pending_start_line = None
                scope_stack.append(("mutual", "", []))
                in_mutual += 1
                continue

            # Check `end`
            m_end = re.match(r"^end(?:\s+([A-Za-z0-9_.'«»α-ωΑ-Ωℂℝℚℤℕ]+))?\s*$", stripped)
            if m_end:
                close_cur_decl(idx)
                pending_attrs.clear()
                pending_start_line = None
                end_target = m_end.group(1) or ""
                if not end_target:
                    if scope_stack:
                        fk, _, _ = scope_stack.pop()
                        if fk == "mutual":
                            in_mutual = max(0, in_mutual - 1)
                else:
                    segs = list(reversed(end_target.split(".")))
                    for seg in segs:
                        if scope_stack:
                            fk, lbl, _ = scope_stack.pop()
                            if fk == "mutual":
                                in_mutual = max(0, in_mutual - 1)
                continue

            # Check standalone or multi-line `@[...` at column 0
            if stripped.startswith("@["):
                close_cur_decl(idx)
                if pending_start_line is None:
                    pending_start_line = idx
                # Check if balanced on this line
                rem, line_attrs = strip_leading_attrs_and_context(stripped)
                if line_attrs:
                    pending_attrs.extend(line_attrs)
                    if not rem:
                        continue
                    stripped = rem
                else:
                    # Multi-line attribute
                    in_multiline_attr = True
                    multiline_attr_buf = [stripped]
                    multiline_attr_depth = stripped.count("[") - stripped.count("]")
                    continue

            # Check standalone `omit ... in` or `include ... in` or `open ... in` with nothing after `in`
            if re.match(r"^(?:omit|include|open)\b.*\bin\s*$", stripped):
                close_cur_decl(idx)
                if pending_start_line is None:
                    pending_start_line = idx
                continue

            # Check other top-level commands that close an active declaration
            if re.match(r"^(?:open|variable|universe|attribute|set_option|seal|notation|prefix|infix|postfix|macro|syntax|elab|export|alias|#check|#eval|#print)\b", stripped):
                # Wait: `open ... in lemma ...` has ` in ` followed by a declaration!
                rem_after_in, more_attrs = strip_leading_attrs_and_context(stripped)
                parsed_after_in = parse_decl_header(rem_after_in) if rem_after_in != stripped else None
                if parsed_after_in is None:
                    close_cur_decl(idx)
                    pending_attrs.clear()
                    pending_start_line = None
                    if stripped.startswith("open "):
                        # Extract opened namespaces
                        open_body = re.sub(r"^open\s+(?:scoped\s+)?", "", stripped)
                        for tok in open_body.split():
                            if tok == "in":
                                break
                            if re.match(r"^[A-Za-z_]", tok):
                                open_ns.add(tok)
                    elif stripped.startswith("attribute "):
                        attr_cmds.append(stripped)
                    elif stripped.startswith("set_option "):
                        set_opts.append(stripped)
                    elif stripped.startswith("seal "):
                        seal_cmds += 1
                    continue

            # Try parsing declaration header (include next line if name wrapped after keyword)
            rem_decl, inline_attrs = strip_leading_attrs_and_context(stripped)
            probe_hdr = rem_decl
            if idx + 1 < len(code_lines) and rem_decl.split() and rem_decl.split()[-1] in (DECL_KEYWORDS | MODIFIER_WORDS):
                probe_hdr = rem_decl + " " + code_lines[idx + 1].strip()
            parsed = parse_decl_header(probe_hdr)
            if parsed is not None:
                close_cur_decl(idx)
                kind, raw_name = parsed
                all_attrs = pending_attrs + inline_attrs
                start_i = pending_start_line if pending_start_line is not None else idx
                pending_attrs = []
                pending_start_line = None

                # Compute full_name using current namespace stack
                cur_ns = [seg for fk, _, segs in scope_stack if fk == "namespace" for seg in segs]
                if raw_name.startswith("_root_."):
                    clean_raw = raw_name[len("_root_."):]
                    full_name = clean_raw
                elif raw_name.startswith("_anon"):
                    full_name = (".".join(cur_ns + [f"{raw_name}_{idx+1}"])) if cur_ns else f"{raw_name}_{idx+1}"
                else:
                    full_name = ".".join(cur_ns + [raw_name]) if cur_ns else raw_name

                short_name = full_name.split(".")[-1]
                cur_decl = {
                    "start_idx": start_i,
                    "kind": kind,
                    "raw_name": raw_name,
                    "full_name": full_name,
                    "short_name": short_name,
                    "attrs": all_attrs,
                }

        close_cur_decl(len(code_lines))

        files_info.append(
            FileInfo(
                edition=edition_name,
                rel_path=rel_path,
                in_src=in_src,
                module=mod_name,
                section_group=sec_group,
                new_pillar=new_pillar,
                total_lines=total_lines,
                blank_lines=blank_lines,
                active_loc=active_loc,
                doc_comment_lines=doc_lines,
                regular_comment_lines=comm_lines,
                imports=imports,
                open_namespaces=open_ns,
                attr_commands=attr_cmds,
                set_options=set_opts,
                seal_commands=seal_cmds,
                decl_ids=finfo_decl_ids,
            )
        )

    return {
        "edition": edition_name,
        "files": files_info,
        "decls": decls,
        "tactic_totals": dict(tactic_totals),
        "local_step_totals": dict(local_step_totals),
        "attr_grind_count": attr_grind_count,
        "sorry_tokens_in_src": sorry_tokens_in_src,
    }


def quantiles(vals: List[int]) -> Dict[str, float]:
    if not vals:
        return {"count": 0, "mean": 0.0, "median": 0.0, "p90": 0.0, "p95": 0.0, "p99": 0.0, "max": 0}
    s = sorted(vals)
    n = len(s)
    def pct(p: float) -> float:
        k = (n - 1) * p
        f = math.floor(k)
        c = min(n - 1, f + 1)
        return float(s[f] + (k - f) * (s[c] - s[f]))
    return {
        "count": n,
        "mean": round(sum(s) / n, 2),
        "median": round(pct(0.50), 2),
        "p90": round(pct(0.90), 2),
        "p95": round(pct(0.95), 2),
        "p99": round(pct(0.99), 2),
        "max": int(s[-1]),
    }


def summarize_census(parsed: Dict) -> Dict:
    ed = parsed["edition"]
    files: List[FileInfo] = parsed["files"]
    decls: List[DeclInfo] = parsed["decls"]

    src_files = [f for f in files if f.in_src]
    src_decls = [d for d in decls if d.section_group in ("Lib", "New", "Root")]

    by_section = {}
    for sec in ("Lib", "New", "Root"):
        sf = [f for f in src_files if f.section_group == sec]
        sd = [d for d in src_decls if d.section_group == sec]
        by_section[sec] = {
            "files": len(sf),
            "total_lines": sum(f.total_lines for f in sf),
            "active_loc": sum(f.active_loc for f in sf),
            "doc_comment_lines": sum(f.doc_comment_lines for f in sf),
            "regular_comment_lines": sum(f.regular_comment_lines for f in sf),
            "blank_lines": sum(f.blank_lines for f in sf),
            "declarations": len(sd),
            "decl_active_loc_dist": quantiles([d.active_loc for d in sd]),
        }

    by_kind = collections.Counter(d.kind for d in src_decls)
    set_opts_all = [opt for f in src_files for opt in f.set_options]
    max_hb_opts = [o for o in set_opts_all if "maxHeartbeats" in o]
    seal_total = sum(f.seal_commands for f in src_files)

    src_active_loc = sum(f.active_loc for f in src_files)
    src_total_lines = sum(f.total_lines for f in src_files)
    export_gb = PUBLISHED_EXPORT_GB[ed]

    return {
        "edition": ed,
        "all_repo_lean_files": len(files),
        "all_repo_total_lines": sum(f.total_lines for f in files),
        "all_repo_active_loc": sum(f.active_loc for f in files),
        "src_files": len(src_files),
        "src_total_lines": src_total_lines,
        "src_active_loc": src_active_loc,
        "src_doc_comment_lines": sum(f.doc_comment_lines for f in src_files),
        "src_regular_comment_lines": sum(f.regular_comment_lines for f in src_files),
        "src_blank_lines": sum(f.blank_lines for f in src_files),
        "src_declarations": len(src_decls),
        "declarations_by_kind": dict(by_kind),
        "decl_active_loc_dist": quantiles([d.active_loc for d in src_decls]),
        "decl_total_lines_dist": quantiles([d.total_lines for d in src_decls]),
        "by_section": by_section,
        "sorry_tokens_in_src": parsed["sorry_tokens_in_src"],
        "published_lean4export_gb": export_gb,
        "export_kb_per_active_loc": round((export_gb * 1e6) / max(1, src_active_loc), 2),
        "export_kb_per_total_line": round((export_gb * 1e6) / max(1, src_total_lines), 2),
        "set_option_count": len(set_opts_all),
        "maxHeartbeats_set_option_count": len(max_hb_opts),
        "maxHeartbeats_set_options": max_hb_opts,
        "seal_command_count": seal_total,
    }


def analyze_reachability_and_graph(parsed: Dict) -> Dict:
    """
    Builds:
      1. Exact Module Import DAG starting from `Main` (`src/Main.lean`)
      2. Import-scoped Declaration Reference Graph across `src/`
      3. Tier 1 (Syntactic Call-Graph) & Tier 2 (Automation-Preserving Conservative) Reachability
      4. Reuse fanout & autoparam call-site statistics
    """
    files: List[FileInfo] = [f for f in parsed["files"] if f.in_src]
    decls: List[DeclInfo] = parsed["decls"]

    mod_to_file: Dict[str, FileInfo] = {f.module: f for f in files}
    src_modules: Set[str] = set(mod_to_file.keys())

    # 1. Module Import DAG
    mod_imports: Dict[str, List[str]] = {}
    for f in files:
        mod_imports[f.module] = [imp for imp in f.imports if imp in src_modules]

    # Transitive ancestor modules for every module in src/
    mod_ancestors: Dict[str, Set[str]] = {}
    def get_ancestors(m: str) -> Set[str]:
        if m in mod_ancestors:
            return mod_ancestors[m]
        anc: Set[str] = set()
        stack = list(mod_imports.get(m, []))
        while stack:
            cur = stack.pop()
            if cur not in anc:
                anc.add(cur)
                stack.extend(mod_imports.get(cur, []))
        mod_ancestors[m] = anc
        return anc

    for m in src_modules:
        get_ancestors(m)

    reachable_modules = {"Main"} | get_ancestors("Main")
    unreachable_files = [f for f in files if f.module not in reachable_modules]

    # 2. Index named declarations in `src/`
    src_decl_ids: Set[int] = {did for f in files for did in f.decl_ids}
    short_to_decls: Dict[str, List[int]] = collections.defaultdict(list)
    project_prefixes: Set[str] = set()

    for did in src_decl_ids:
        d = decls[did]
        if not d.raw_name.startswith("_anon"):
            short_to_decls[d.short_name].append(did)
            parts = d.full_name.split(".")
            for p in parts[:-1]:
                project_prefixes.add(p)
            if d.kind in ("structure", "class", "inductive", "def", "abbrev"):
                project_prefixes.add(d.short_name)

    # Also map `attribute [...] foo bar` in reachable files
    explicitly_attributed_names: Set[str] = set()
    for f in files:
        if f.module in reachable_modules:
            for acmd in f.attr_commands:
                # Extract identifiers after `]`
                m_br = re.search(r"\](.*)$", acmd)
                if m_br and AUTOMATION_ATTR_PATTERNS.search(acmd):
                    for tok in IDENT_TOKEN_RE.findall(m_br.group(1)):
                        explicitly_attributed_names.add(tok.split(".")[-1])

    # 3. Build Import-Scoped Declaration Reference Graph
    # edges_callees[u] = set of v in src_decl_ids referenced by u
    edges_callees: Dict[int, Set[int]] = {did: set() for did in src_decl_ids}
    edges_callers: Dict[int, Set[int]] = {did: set() for did in src_decl_ids}

    for f in files:
        anc_mods = mod_ancestors[f.module]
        file_open_ns = f.open_namespaces

        for pos_in_file, did in enumerate(f.decl_ids):
            d = decls[did]
            prior_in_same_file = set(f.decl_ids[:pos_in_file])

            # Extract all identifier / dotted tokens from d.code_text, AND expand all dotted prefixes
            # (e.g. `D.exists_err_gaugeLe_compositeLift.choose` -> `D`, `D.exists_err_gaugeLe_compositeLift`,
            # `D.exists_err_gaugeLe_compositeLift.choose`) so chained dot-projections never hide middle lemmas!
            raw_tokens = IDENT_TOKEN_RE.findall(d.code_text)
            seen_tokens: Set[str] = set()
            for rtok in raw_tokens:
                rparts = rtok.split(".")
                for j in range(len(rparts)):
                    seen_tokens.add(".".join(rparts[: j + 1]))

            callees: Set[int] = set()
            for tok in seen_tokens:
                parts = tok.split(".")
                leaf = parts[-1]
                cands = short_to_decls.get(leaf)
                if not cands:
                    continue

                # Filter candidates to imported modules or earlier in same module
                valid_cands = [
                    cid for cid in cands
                    if cid != did and (decls[cid].module in anc_mods or cid in prior_in_same_file)
                ]
                if not valid_cands:
                    continue

                if len(parts) > 1:
                    first_seg = parts[0]
                    # Check if any candidate's full_name ends with `tok`
                    exact_suffix_cands = [
                        cid for cid in valid_cands
                        if decls[cid].full_name == tok or decls[cid].full_name.endswith("." + tok)
                    ]
                    if exact_suffix_cands:
                        callees.update(exact_suffix_cands)
                        continue
                    # Also check last 2 segments `parts[-2].parts[-1]` (e.g. `h.Foo.bar` or `P.Parameters.dvd`)
                    if len(parts) >= 3:
                        tail2 = ".".join(parts[-2:])
                        tail2_cands = [
                            cid for cid in valid_cands
                            if decls[cid].full_name == tail2 or decls[cid].full_name.endswith("." + tail2)
                        ]
                        if tail2_cands:
                            callees.update(tail2_cands)
                            continue
                    # If first_seg is a standard external prefix (e.g. `Nat.one_le`, `Complex.one_re`)
                    # and NOT a project namespace/type prefix, skip false match!
                    if first_seg in STD_EXTERNAL_PREFIXES and first_seg not in project_prefixes:
                        continue
                    # Otherwise it may be dot-projection on a local variable (`D.star_inequality`, `P.sixty_four_lt_d`)
                    callees.update(valid_cands)
                else:
                    # Unqualified `leaf`
                    if leaf == d.short_name and tok == d.raw_name:
                        occ = len(re.findall(r"(?<![A-Za-z0-9_.])" + re.escape(leaf) + r"(?![A-Za-z0-9_'])", d.code_text))
                        if occ <= 1:
                            continue
                    callees.update(valid_cands)

            edges_callees[did] = callees
            for cid in callees:
                edges_callers[cid].add(did)

    # Also build a Namespace-Disambiguated DAG specifically for `New` bottleneck analysis
    new_decl_ids = {did for did in src_decl_ids if decls[did].section_group == "New"}
    new_callees: Dict[int, Set[int]] = {did: set() for did in new_decl_ids}
    new_callers: Dict[int, Set[int]] = {did: set() for did in new_decl_ids}

    for f in files:
        if f.section_group != "New":
            continue
        anc_mods = mod_ancestors[f.module]
        file_open_ns = f.open_namespaces
        for pos_in_file, did in enumerate(f.decl_ids):
            d = decls[did]
            prior_in_same_file = set(f.decl_ids[:pos_in_file])
            raw_tokens = IDENT_TOKEN_RE.findall(d.code_text)
            tokens: Set[str] = set()
            for rtok in raw_tokens:
                rparts = rtok.split(".")
                for j in range(len(rparts)):
                    tokens.add(".".join(rparts[: j + 1]))
            for tok in tokens:
                parts = tok.split(".")
                leaf = parts[-1]
                cands = [
                    cid for cid in short_to_decls.get(leaf, [])
                    if cid in new_decl_ids and cid != did
                    and (decls[cid].module in anc_mods or cid in prior_in_same_file)
                ]
                if not cands:
                    continue
                if len(parts) > 1:
                    exact = [
                        cid for cid in cands
                        if decls[cid].full_name == tok or decls[cid].full_name.endswith("." + tok)
                    ]
                    if exact:
                        chosen = exact
                    elif parts[0] in STD_EXTERNAL_PREFIXES and parts[0] not in project_prefixes:
                        continue
                    else:
                        if len(cands) > 1:
                            same_mod = [cid for cid in cands if decls[cid].module == d.module]
                            chosen = same_mod if same_mod else cands
                        else:
                            chosen = cands
                else:
                    if leaf == d.short_name:
                        occ = len(re.findall(r"(?<![A-Za-z0-9_.])" + re.escape(leaf) + r"(?![A-Za-z0-9_'])", d.code_text))
                        if occ <= 1:
                            continue
                    if len(cands) > 1:
                        same_mod = [cid for cid in cands if decls[cid].module == d.module]
                        if same_mod:
                            chosen = same_mod
                        else:
                            ns_match = [
                                cid for cid in cands
                                if any(decls[cid].full_name.startswith(ns + ".") for ns in file_open_ns)
                            ]
                            chosen = ns_match if ns_match else cands
                    else:
                        chosen = cands
                for cid in chosen:
                    new_callees[did].add(cid)
                    new_callers[cid].add(did)

    # 4. Root Theorems in `Main` (`src/Main.lean`)
    main_file = mod_to_file["Main"]
    root_decl_ids = [
        did for did in main_file.decl_ids
        if decls[did].short_name in FIVE_ROOT_THEOREMS or decls[did].full_name in FIVE_ROOT_THEOREMS
    ]

    # Tier 1: Direct Syntactic Call-Graph Reachability from the 5 root theorems
    tier1_reachable: Set[int] = set(root_decl_ids)
    stack = list(root_decl_ids)
    while stack:
        u = stack.pop()
        for v in edges_callees[u]:
            if v not in tier1_reachable:
                tier1_reachable.add(v)
                stack.append(v)

    # Tier 2: Conservative Automation-Preserving Reachability
    # Includes Tier 1 + all `instance` / `@[simp]` / `@[grind]` / etc. declarations in reachable modules
    # AND all transitive callees of those automation declarations!
    tier2_reachable: Set[int] = set(tier1_reachable)
    auto_seeds = [
        did for did in src_decl_ids
        if decls[did].module in reachable_modules
        and (decls[did].has_auto_attr or decls[did].short_name in explicitly_attributed_names)
    ]
    stack2 = []
    for aid in auto_seeds:
        if aid not in tier2_reachable:
            tier2_reachable.add(aid)
            stack2.append(aid)
    while stack2:
        u = stack2.pop()
        for v in edges_callees[u]:
            if v not in tier2_reachable:
                tier2_reachable.add(v)
                stack2.append(v)

    tier1_dead = [decls[did] for did in sorted(src_decl_ids - tier1_reachable)]
    tier2_dead = [decls[did] for did in sorted(src_decl_ids - tier2_reachable)]

    # Dictionary & Reuse Fanout Metrics (for named declarations in src/)
    named_decls = [decls[did] for did in sorted(src_decl_ids) if not decls[did].raw_name.startswith("_anon")]
    fanouts = [len(edges_callers[d.decl_id]) for d in named_decls]
    dict_loc = sum(d.active_loc for d in named_decls)
    total_reuse_calls = sum(max(0, len(edges_callers[d.decl_id]) - 1) for d in named_decls)
    inlined_expansion_loc = sum(max(0, len(edges_callers[d.decl_id]) - 1) * d.active_loc for d in named_decls)

    # Autoparam `(h : P := by ...)` call-site multiplication
    autoparam_decls = [d for d in named_decls if d.has_autoparam_by]
    autoparam_total_callers = sum(len(edges_callers[d.decl_id]) for d in autoparam_decls)
    top_autoparam = sorted(
        autoparam_decls,
        key=lambda d: len(edges_callers[d.decl_id]),
        reverse=True,
    )[:10]

    return {
        "reachability": {
            "total_src_modules": len(src_modules),
            "reachable_src_modules": len(reachable_modules),
            "unreachable_src_modules": len(unreachable_files),
            "unreachable_src_module_list": [
                {
                    "module": f.module,
                    "rel_path": f.rel_path,
                    "active_loc": f.active_loc,
                    "total_lines": f.total_lines,
                    "declarations": len(f.decl_ids),
                }
                for f in unreachable_files
            ],
            "root_theorems_found": [decls[did].full_name for did in root_decl_ids],
            "total_src_declarations": len(src_decl_ids),
            "tier1_syntactic_reachable_decls": len(tier1_reachable),
            "tier1_syntactic_unreachable_decls": len(tier1_dead),
            "tier1_unreachable_active_loc": sum(d.active_loc for d in tier1_dead),
            "tier1_unreachable_total_lines": sum(d.total_lines for d in tier1_dead),
            "tier2_conservative_reachable_decls": len(tier2_reachable),
            "tier2_provably_dead_decls": len(tier2_dead),
            "tier2_provably_dead_active_loc": sum(d.active_loc for d in tier2_dead),
            "tier2_provably_dead_total_lines": sum(d.total_lines for d in tier2_dead),
            "tier2_dead_by_section": dict(collections.Counter(d.section_group for d in tier2_dead)),
            "tier2_dead_by_kind": dict(collections.Counter(d.kind for d in tier2_dead)),
            "tier2_dead_sample_top_loc": [
                {
                    "full_name": d.full_name,
                    "kind": d.kind,
                    "rel_path": d.rel_path,
                    "active_loc": d.active_loc,
                }
                for d in sorted(tier2_dead, key=lambda x: x.active_loc, reverse=True)[:15]
            ],
        },
        "dictionary_and_reuse": {
            "named_declarations_count": len(named_decls),
            "named_declarations_Lib": sum(1 for d in named_decls if d.section_group == "Lib"),
            "named_declarations_New": sum(1 for d in named_decls if d.section_group == "New"),
            "dictionary_active_loc_L_D": dict_loc,
            "total_cross_decl_edges": sum(fanouts),
            "total_reuse_events_beyond_first": total_reuse_calls,
            "unfactored_inline_equivalent_loc": dict_loc + inlined_expansion_loc,
            "two_part_mdl_reuse_ratio": round((dict_loc + inlined_expansion_loc) / max(1, dict_loc), 2),
            "fanout_dist": quantiles(fanouts),
            "autoparam_by_decl_count": len(autoparam_decls),
            "autoparam_by_total_caller_decls": autoparam_total_callers,
            "top_autoparam_by_decls": [
                {
                    "full_name": d.full_name,
                    "rel_path": d.rel_path,
                    "caller_decls": len(edges_callers[d.decl_id]),
                }
                for d in top_autoparam
            ],
        },
        "_internal": {
            "new_decl_ids": new_decl_ids,
            "new_callees": new_callees,
            "new_callers": new_callers,
            "mod_to_file": mod_to_file,
            "root_decl_ids": root_decl_ids,
            "edges_callees": edges_callees,
        },
    }


def compute_new_concept_bottlenecks(parsed: Dict, graph_data: Dict) -> Dict:
    """
    Part 1.4: Meta-Simmy Two-Part MDL Concept Bottleneck Ranking on `grh/src/New` (306 files).
    """
    decls: List[DeclInfo] = parsed["decls"]
    new_decl_ids: Set[int] = graph_data["_internal"]["new_decl_ids"]
    new_callees: Dict[int, Set[int]] = graph_data["_internal"]["new_callees"]
    new_callers: Dict[int, Set[int]] = graph_data["_internal"]["new_callers"]
    mod_to_file: Dict[str, FileInfo] = graph_data["_internal"]["mod_to_file"]
    root_decl_ids: List[int] = graph_data["_internal"]["root_decl_ids"]
    edges_callees: Dict[int, Set[int]] = graph_data["_internal"]["edges_callees"]

    # Pillar census inside grh/src/New
    pillar_stats = collections.defaultdict(lambda: {"files": 0, "active_loc": 0, "declarations": 0})
    for f in parsed["files"]:
        if f.section_group == "New":
            pillar_stats[f.new_pillar]["files"] += 1
            pillar_stats[f.new_pillar]["active_loc"] += f.active_loc
            pillar_stats[f.new_pillar]["declarations"] += len(f.decl_ids)

    # Roots of `New`: all `New` declarations directly invoked by the 5 root theorems in `src/Main.lean`
    # (`New.grh` in `New.Reduction.OneSidedBound`, plus `New.zeros_on_line` & `New.zeta_zeros_on_line` in `New.Main`)!
    new_roots_set: Set[int] = set(mod_to_file["New.Main"].decl_ids)
    for rdid in root_decl_ids:
        for cid in edges_callees.get(rdid, ()):
            if cid in new_decl_ids:
                new_roots_set.add(cid)
    new_roots = sorted(new_roots_set)

    # Restrict to the `New` spine (transitive ancestors of `New.Main` inside `New`)
    spine_nodes: Set[int] = set(new_roots)
    st = list(new_roots)
    while st:
        u = st.pop()
        for v in new_callees.get(u, ()):
            if v not in spine_nodes:
                spine_nodes.add(v)
                st.append(v)

    # Ensure strict DAG order using declaration topological precedence (imported module depth, then decl_id)
    # Build DAG edges strictly from callee -> caller (upstream -> downstream)
    # Break any accidental lexical self/mutual cycle using `(module_topo_rank, decl_id)`
    files_new = [f for f in parsed["files"] if f.section_group == "New"]
    mod_rank: Dict[str, int] = {}
    vis_state: Dict[str, int] = {}
    rank_counter = 0

    def dfs_mod(m: str) -> None:
        nonlocal rank_counter
        if vis_state.get(m, 0) != 0:
            return
        vis_state[m] = 1
        f = mod_to_file.get(m)
        if f:
            for imp in f.imports:
                if imp in mod_to_file and mod_to_file[imp].section_group == "New":
                    dfs_mod(imp)
        vis_state[m] = 2
        mod_rank[m] = rank_counter
        rank_counter += 1

    for f in files_new:
        dfs_mod(f.module)

    node_order_key = lambda did: (mod_rank.get(decls[did].module, 0), did)
    ordered_spine = sorted(spine_nodes, key=node_order_key)
    order_pos = {did: i for i, did in enumerate(ordered_spine)}

    dag_parents: Dict[int, List[int]] = {did: [] for did in ordered_spine}   # upstream callees
    dag_children: Dict[int, List[int]] = {did: [] for did in ordered_spine}  # downstream callers
    for u in ordered_spine:
        pu = order_pos[u]
        for v in new_callees.get(u, ()):
            if v in order_pos and order_pos[v] < pu:
                dag_parents[u].append(v)
                dag_children[v].append(u)

    # 1. Exact Path-Betweenness Share (Leaf -> Main paths in `New` DAG)
    paths_from_leaves: Dict[int, int] = {}
    for u in ordered_spine:
        if not dag_parents[u]:
            paths_from_leaves[u] = 1
        else:
            paths_from_leaves[u] = sum(paths_from_leaves[p] for p in dag_parents[u])

    root_set = set(new_roots)
    paths_to_roots: Dict[int, int] = {}
    for u in reversed(ordered_spine):
        base = 1 if u in root_set else 0
        paths_to_roots[u] = base + sum(paths_to_roots[c] for c in dag_children[u])

    leaves = [u for u in ordered_spine if not dag_parents[u]]
    total_spine_paths = sum(paths_to_roots[l] for l in leaves)

    # 2. Exact Ancestor Cone & Descendant Cone using Python int bitsets (ultra-fast for ~4,000 nodes!)
    anc_bits: Dict[int, int] = {}
    for i, u in enumerate(ordered_spine):
        b = 1 << i
        for p in dag_parents[u]:
            b |= anc_bits[p]
        anc_bits[u] = b

    desc_bits: Dict[int, int] = {}
    for i in range(len(ordered_spine) - 1, -1, -1):
        u = ordered_spine[i]
        b = 1 << i
        for c in dag_children[u]:
            b |= desc_bits[c]
        desc_bits[u] = b

    # Precompute active_loc and pillar bitmasks per index
    CORE_PILLARS = ["Reduction", "UpperBound", "Derivatives", "Spanning", "Determinant", "OneLift", "Congruences"]
    pillar_to_bit = {p: (1 << idx) for idx, p in enumerate(CORE_PILLARS)}

    idx_loc = [decls[u].active_loc for u in ordered_spine]
    anc_pillar_mask: Dict[int, int] = {}
    for u in ordered_spine:
        pm = pillar_to_bit.get(decls[u].new_pillar, 0)
        for p in dag_parents[u]:
            pm |= anc_pillar_mask[p]
        anc_pillar_mask[u] = pm

    def sum_loc_from_bits(bits: int) -> Tuple[int, int]:
        cnt = bits.bit_count()
        total = 0
        temp = bits
        while temp:
            lsb = temp & -temp
            bit_idx = lsb.bit_length() - 1
            total += idx_loc[bit_idx]
            temp ^= lsb
        return cnt, total

    node_metrics = []
    for u in ordered_spine:
        d = decls[u]
        if d.raw_name.startswith("_anon"):
            continue
        anc_cnt, anc_loc = sum_loc_from_bits(anc_bits[u])
        desc_cnt = desc_bits[u].bit_count() - 1
        p_through = paths_from_leaves[u] * paths_to_roots[u]
        path_share = p_through / max(1, total_spine_paths)
        p_count = anc_pillar_mask[u].bit_count()

        # Count cross-pillar outgoing edges (where u in pillar A is called by c in pillar B != A, or in New.Main)
        cross_pillar_callers = sum(
            1 for c in dag_children[u]
            if decls[c].new_pillar != d.new_pillar
        )
        cross_pillar_callees = sum(
            1 for p in dag_parents[u]
            if decls[p].new_pillar != d.new_pillar
        )

        # Two-Part MDL Information Leverage:
        # Measures how much upstream proof description length `anc_loc` is compressed behind `u`
        # times downstream & cross-pillar transmission!
        # Specifically:
        #   mdl_bottleneck_bits = log2(1 + anc_loc) * log2(1 + desc_cnt + 1) * (1 + 0.5 * p_count + 0.5 * (1 if cross_pillar_callers > 0 else 0))
        # And pure Rissanen Two-Part Dictionary Savings:
        #   rissanen_direct_loc_saved = max(0, len(dag_children[u]) - 1) * d.active_loc
        #   cone_reuse_leverage = anc_loc * math.log2(1 + len(dag_children[u]))
        mdl_bottleneck_score = (
            math.log2(1.0 + anc_loc)
            * math.log2(2.0 + desc_cnt)
            * (1.0 + 0.35 * p_count + (0.65 if cross_pillar_callers > 0 else 0.0))
        )
        # Architectural Cut Leverage: theorems/lemmas that sit at cross-pillar boundaries or narrow spine cuts
        # encapsulating large ancestor cones (`anc_loc`) with concise statements
        interface_leverage = anc_loc * (1.0 + cross_pillar_callers + 0.5 * cross_pillar_callees) * (p_count / 7.0)

        node_metrics.append({
            "full_name": d.full_name,
            "short_name": d.short_name,
            "kind": d.kind,
            "pillar": d.new_pillar,
            "rel_path": d.rel_path,
            "decl_active_loc": d.active_loc,
            "anc_new_decls": anc_cnt - 1,
            "anc_new_loc": anc_loc,
            "anc_pillars_count": p_count,
            "anc_pillars": [p for p in CORE_PILLARS if anc_pillar_mask[u] & pillar_to_bit[p]],
            "direct_callers_new": len(dag_children[u]),
            "desc_spine_decls": desc_cnt,
            "cross_pillar_callers": cross_pillar_callers,
            "cross_pillar_callees": cross_pillar_callees,
            "spine_path_share": round(path_share, 6),
            "mdl_bottleneck_score": round(mdl_bottleneck_score, 3),
            "interface_leverage": round(interface_leverage, 1),
            "rissanen_direct_loc_saved": max(0, len(dag_children[u]) - 1) * d.active_loc,
        })

    # Ranking A: Top 15 Architectural Theorem/Lemma Bottlenecks (Cross-Pillar / Spine Cut Theorems)
    # For theorem/lemma declarations on the spine, rank by Spine Path-Betweenness + Cross-Pillar Ancestor Mass:
    # Let's define `theorem_cut_score = anc_new_loc * (0.25 + spine_path_share) * (1 + 0.5 * (cross_pillar_callers > 0) + 0.25 * anc_pillars_count)`
    thm_nodes = [m for m in node_metrics if m["kind"] in ("theorem", "lemma")]
    for m in thm_nodes:
        m["theorem_cut_score"] = round(
            m["anc_new_loc"]
            * (0.15 + m["spine_path_share"])
            * (1.0 + (0.8 if m["cross_pillar_callers"] > 0 else 0.0) + 0.2 * m["anc_pillars_count"]),
            2,
        )

    # Deduplicate trivial wrapper chain inside same file if needed? No, show exact transparent top 20!
    top_spine_theorems = sorted(thm_nodes, key=lambda m: m["theorem_cut_score"], reverse=True)[:20]

    # Also specifically inspect Cross-Pillar Bridge Theorems: theorems in each of the 6 upstream pillars
    # (`UpperBound`, `Derivatives`, `Spanning`, `Determinant`, `OneLift`, `Congruences`) + `Reduction`
    # that export the largest `anc_new_loc` across a pillar boundary (`cross_pillar_callers > 0` or `pillar == "Main"`)!
    cross_pillar_exports = [
        m for m in thm_nodes
        if m["cross_pillar_callers"] > 0 or m["rel_path"].endswith(("MainInequality.lean", "OneSidedBound.lean", "New/Main.lean"))
    ]
    # Pick top theorems per pillar + overall so every pillar's bottleneck gateway is visible
    pillar_gateways = {}
    for p in CORE_PILLARS:
        p_cands = [
            m for m in thm_nodes
            if m["pillar"] == p and (m["cross_pillar_callers"] > 0 or p == "Reduction")
        ]
        p_cands.sort(key=lambda m: (m["anc_new_loc"], m["direct_callers_new"]), reverse=True)
        pillar_gateways[p] = p_cands[:5]

    # Ranking B: Top 15 Two-Part MDL Concept Definitions / Structures (`def`, `abbrev`, `structure`, `class`)
    def_nodes = [m for m in node_metrics if m["kind"] in ("def", "abbrev", "structure", "class")]
    top_mdl_defs = sorted(def_nodes, key=lambda m: m["mdl_bottleneck_score"], reverse=True)[:15]

    # Ranking C: Unified Top 15 Meta-Simmy Concept Bottlenecks (combining overall MDL bottleneck score & cross-pillar gateways)
    top_overall_mdl = sorted(node_metrics, key=lambda m: m["mdl_bottleneck_score"], reverse=True)[:20]

    # Look up specific named landmarks mentioned in GUIDE.md / doweunderstandtheriemannhypothesisproofyet
    landmark_names = {
        "grh",
        "eventually_primeRemainder_le_rpow",
        "star_inequality",
        "enough_forms",
        "short_forms",
        "span_short_integralRamified_eq_top",
        "integral_forms_long",
        "seesaw_identity",
        "exchange_identity",
        "indexLe_normalizedPoincare",
        "exists_isFitFamily",
        "scale_inequalities",
        "Data",
        "Parameters",
        "HasLogBound",
    }
    landmarks_found = [
        m for m in node_metrics
        if m["short_name"] in landmark_names
    ]
    landmarks_found.sort(key=lambda m: m["anc_new_loc"], reverse=True)

    return {
        "new_pillar_census": dict(pillar_stats),
        "total_new_declarations": len(new_decl_ids),
        "spine_new_declarations": len(ordered_spine),
        "total_leaf_to_main_paths_log10": round(math.log10(max(1, total_spine_paths)), 2),
        "top_20_spine_cut_theorems": top_spine_theorems,
        "pillar_gateway_theorems": pillar_gateways,
        "top_15_mdl_concept_definitions": top_mdl_defs,
        "top_20_overall_mdl_leverage": top_overall_mdl,
        "key_architectural_landmarks": landmarks_found,
    }


def run_sim_rs_star_inequality() -> Dict:
    """
    Part 2a: Native Rust `sim_rs.Sim` execution on the unsimplified symbolic height/cancellation
    expressions of `star_inequality` (Readable & Compact editions) and `primeRemainder` window cancellation.
    """
    cases = [
        {
            "id": "star_inequality_readable_gap",
            "source_ref": "grh/src/New/Reduction/MainInequality.lean:87-157",
            "description": (
                "Readable edition (⋆) covolume upper-minus-lower gap per row dimension: "
                "n good forms at (mainAmount - m*rem + f*a*logB^4), (dim - n) completion forms at "
                "(mainAmount + f*a*logB^4), index 2*dim*(10*log1p2b2*f*a*logB^3), minus lower bound "
                "dim*(mainAmount - 3*f*a*logB^4), divided by dim."
            ),
            "expr": (
                "((n * (mainAmount - m * rem + f * a * logB^4) "
                "+ (dim - n) * (mainAmount + f * a * logB^4) "
                "+ 2 * dim * (10 * log1p2b2 * f * a * logB^3)) "
                "- dim * (mainAmount - 3 * f * a * logB^4)) / dim"
            ),
            "positive": ["dim", "n", "m", "f", "a", "logB", "log1p2b2"],
        },
        {
            "id": "star_inequality_compact_gap",
            "source_ref": "grh-compact/src/New/Main.lean:121-145",
            "description": (
                "Compact edition (⋆) covolume upper-minus-lower gap per row dimension: "
                "d*(mainHeight - m*rem + logB*f*a*logB^3) + (4 / b^2 * d)*(b^2 * x^99) + "
                "2*(5*d*log1pb2*f*a*logB^3) - d*(mainHeight - 3*logB*f*a*logB^3), divided by d."
            ),
            "expr": (
                "(d * (mainHeight - m * rem + logB * f * a * logB^3) "
                "+ (4 / b^2 * d) * (b^2 * x^99) "
                "+ 2 * (5 * d * log1pb2 * f * a * logB^3) "
                "- d * (mainHeight - 3 * logB * f * a * logB^3)) / d"
            ),
            "positive": ["d", "b", "x", "m", "f", "a", "logB", "log1pb2"],
        },
        {
            "id": "one_sided_window_cancellation",
            "source_ref": "grh-compact/src/New/Main.lean:161-165 & grh/src/New/Reduction/OneSidedBound.lean:191-208",
            "description": (
                "One-sided bound identity isolating R_N0(x) by cancelling m, a, #thick, and "
                "the x1 window error (R_N0(x1) - (#tops/#thick)*R_1(x1)) against m*remainder/(m*a*#thick)."
            ),
            "expr": (
                "(m * (a * thick * R_N0_x - (a * thick * R_N0_x1 - a * tops * R_1_x1))) "
                "/ m / a / thick + (R_N0_x1 - (tops / thick) * R_1_x1)"
            ),
            "positive": ["m", "a", "thick", "tops"],
        },
        {
            "id": "coupled_error_budget_dictionary",
            "source_ref": "grh/src/New/Reduction/MainInequality.lean & grh-compact/src/New/Main.lean (Data.budget = f*a*logB^3)",
            "description": (
                "Multi-term height/index/window functional across Theorem A, Theorem C, and OneSidedBound "
                "where the fundamental error unit B = f * a * logB^3 recurs across four non-linear terms, "
                "testing autonomous Two-Part MDL concept invention (`two_part_mdl=True`)."
            ),
            "expr": (
                "log(1 + f * a * logB^3) "
                "+ exp(-m * rem / (1 + f * a * logB^3)) "
                "+ sqrt(4 + (f * a * logB^3)^2) "
                "+ 10 * log1pb2 * (f * a * logB^3) / (2 + f * a * logB^3)"
            ),
            "positive": ["f", "a", "logB", "log1pb2", "m"],
        },
    ]

    results = []
    for c in cases:
        t0 = time.perf_counter()
        res_std = Sim(
            c["expr"],
            steps=3000,
            replicas=8,
            positive=c["positive"],
            two_part_mdl=False,
            seed=42,
        )
        res_mdl = Sim(
            c["expr"],
            steps=3000,
            replicas=8,
            positive=c["positive"],
            two_part_mdl=True,
            seed=42,
        )
        dt_ms = (time.perf_counter() - t0) * 1000.0
        results.append({
            "id": c["id"],
            "source_ref": c["source_ref"],
            "description": c["description"],
            "input_expr": c["expr"],
            "input_chars": len(c["expr"]),
            "standard_sim": {
                "plain": res_std.plain,
                "latex": res_std.latex,
                "output_chars": len(res_std.plain),
                "initial_energy": round(res_std.initial_energy, 3),
                "final_energy": round(res_std.final_energy, 3),
                "energy_reduction_ratio": round(res_std.initial_energy / max(1e-9, res_std.final_energy), 2),
            },
            "two_part_mdl_sim": {
                "plain": res_mdl.plain,
                "latex": res_mdl.latex,
                "output_chars": len(res_mdl.plain),
                "dictionary": dict(res_mdl.dictionary),
                "initial_energy": round(res_mdl.initial_energy, 3),
                "final_energy": round(res_mdl.final_energy, 3),
                "energy_reduction_ratio": round(res_mdl.initial_energy / max(1e-9, res_mdl.final_energy), 2),
            },
            "elapsed_ms": round(dt_ms, 2),
        })
    return {"cases": results}


def run_lean_kernel_pilot() -> Optional[Dict]:
    """
    If `verify_grh_pilot.lean` exists, runs Lean 4.36.0 standalone and parses its JSON report.
    """
    pilot_file = EXP_DIR / "verify_grh_pilot.lean"
    if not pilot_file.exists():
        return None
    env = os.environ.copy()
    env["PATH"] = f"{LEAN_BIN.parent}:/usr/bin:/bin"
    t0 = time.perf_counter()
    proc = subprocess.run(
        [str(LEAN_BIN), str(pilot_file)],
        capture_output=True,
        text=True,
        env=env,
        cwd=str(EXP_DIR),
    )
    dt_s = time.perf_counter() - t0
    if proc.returncode != 0:
        raise RuntimeError(
            f"Lean 4.36.0 failed on verify_grh_pilot.lean (exit {proc.returncode}):\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    # Extract JSON payload between BEGIN_PILOT_JSON and END_PILOT_JSON
    m = re.search(r"BEGIN_PILOT_JSON\s*(\{.*?\})\s*END_PILOT_JSON", proc.stdout, re.S)
    if not m:
        return {
            "verified": True,
            "elapsed_sec": round(dt_s, 3),
            "raw_stdout": proc.stdout.strip(),
        }
    payload = json.loads(m.group(1))
    payload["elapsed_sec"] = round(dt_s, 3)

    # Measure exact active code LoC & chars for CompactGolf vs SimmyMDL in verify_grh_pilot.lean
    pilot_src = pilot_file.read_text(encoding="utf-8")
    def measure_block(begin_tag: str, end_tag: str) -> Dict[str, int]:
        mb = re.search(re.escape(begin_tag) + r"(.*?)" + re.escape(end_tag), pilot_src, re.S)
        if not mb:
            return {"active_loc": 0, "chars": 0}
        blk = mb.group(1)
        _, clines, kinds = strip_lean_comments(blk)
        aloc = sum(1 for k in kinds if k == "code")
        achars = sum(len(cl.strip()) for cl, k in zip(clines, kinds) if k == "code")
        return {"active_loc": aloc, "active_chars": achars}

    cg_src = measure_block("-- BEGIN_COMPACT_GOLF_SOURCE", "-- END_COMPACT_GOLF_SOURCE")
    sm_src = measure_block("-- BEGIN_SIMMY_MDL_SOURCE", "-- END_SIMMY_MDL_SOURCE")
    payload["compact_golf_suite"].update(cg_src)
    payload["simmy_mdl_suite"].update(sm_src)
    payload["comparison_ratios"] = {
        "source_active_loc_simmy_over_golf": round(sm_src["active_loc"] / max(1, cg_src["active_loc"]), 2),
        "hidden_aux_constants_golf_over_simmy": round(
            payload["compact_golf_suite"]["hidden_aux_constant_count"]
            / max(1, payload["simmy_mdl_suite"]["hidden_aux_constant_count"]),
            2,
        ),
        "unfolded_tree_golf_over_simmy": round(
            payload["compact_golf_suite"]["unfolded_sum_tree_nodes"]
            / max(1, payload["simmy_mdl_suite"]["unfolded_sum_tree_nodes"]),
            2,
        ),
        "per_decl_dag_golf_over_simmy": round(
            payload["compact_golf_suite"]["sum_per_decl_dag_nodes"]
            / max(1, payload["simmy_mdl_suite"]["sum_per_decl_dag_nodes"]),
            2,
        ),
        "full_export_shared_dag_golf_over_simmy": round(
            payload["compact_golf_suite"]["full_export_shared_dag_nodes"]
            / max(1, payload["simmy_mdl_suite"]["full_export_shared_dag_nodes"]),
            2,
        ),
        "shared_dag_bloat_pct_from_golfing": round(
            (
                payload["compact_golf_suite"]["full_export_shared_dag_nodes"]
                / max(1, payload["simmy_mdl_suite"]["full_export_shared_dag_nodes"])
                - 1.0
            )
            * 100.0,
            1,
        ),
    }
    return payload


def build_golf_vs_bloat_comparison(
    c_grh: Dict,
    c_comp: Dict,
    p_grh: Dict,
    p_comp: Dict,
    g_grh: Dict,
    g_comp: Dict,
) -> Dict:
    loc_grh = c_grh["src_active_loc"]
    loc_comp = c_comp["src_active_loc"]
    lines_grh = c_grh["src_total_lines"]
    lines_comp = c_comp["src_total_lines"]

    def per_1k(cnt: int, loc: int) -> float:
        return round(cnt * 1000.0 / max(1, loc), 2)

    tactic_comp = {}
    for k in sorted(TACTIC_PATTERNS.keys()):
        v_g = p_grh["tactic_totals"].get(k, 0)
        v_c = p_comp["tactic_totals"].get(k, 0)
        tactic_comp[k] = {
            "grh_count": v_g,
            "grh_per_1k_active_loc": per_1k(v_g, loc_grh),
            "compact_count": v_c,
            "compact_per_1k_active_loc": per_1k(v_c, loc_comp),
            "density_multiplier_compact_over_grh": round(
                per_1k(v_c, loc_comp) / max(0.01, per_1k(v_g, loc_grh)), 2
            ),
        }

    local_steps_comp = {}
    for k in sorted(LOCAL_STEP_PATTERNS.keys()):
        v_g = p_grh["local_step_totals"].get(k, 0)
        v_c = p_comp["local_step_totals"].get(k, 0)
        local_steps_comp[k] = {
            "grh_count": v_g,
            "grh_per_decl": round(v_g / max(1, c_grh["src_declarations"]), 3),
            "grh_per_1k_active_loc": per_1k(v_g, loc_grh),
            "compact_count": v_c,
            "compact_per_decl": round(v_c / max(1, c_comp["src_declarations"]), 3),
            "compact_per_1k_active_loc": per_1k(v_c, loc_comp),
        }

    dict_g = g_grh["dictionary_and_reuse"]
    dict_c = g_comp["dictionary_and_reuse"]

    return {
        "total_lines_ratio_grh_over_compact": round(lines_grh / max(1, lines_comp), 3),
        "active_loc_ratio_grh_over_compact": round(loc_grh / max(1, loc_comp), 3),
        "lean4export_gb_grh": c_grh["published_lean4export_gb"],
        "lean4export_gb_compact": c_comp["published_lean4export_gb"],
        "lean4export_delta_mb": round((c_comp["published_lean4export_gb"] - c_grh["published_lean4export_gb"]) * 1000.0, 1),
        "lean4export_pct_increase": round(
            (c_comp["published_lean4export_gb"] / c_grh["published_lean4export_gb"] - 1.0) * 100.0, 2
        ),
        "export_kb_per_active_loc_grh": c_grh["export_kb_per_active_loc"],
        "export_kb_per_active_loc_compact": c_comp["export_kb_per_active_loc"],
        "export_kb_per_active_loc_multiplier": round(
            c_comp["export_kb_per_active_loc"] / max(0.01, c_grh["export_kb_per_active_loc"]), 2
        ),
        "dictionary_erosion": {
            "grh_named_declarations": dict_g["named_declarations_count"],
            "compact_named_declarations": dict_c["named_declarations_count"],
            "deleted_helper_declarations": dict_g["named_declarations_count"] - dict_c["named_declarations_count"],
            "deleted_pct": round(
                (1.0 - dict_c["named_declarations_count"] / max(1, dict_g["named_declarations_count"])) * 100.0, 2
            ),
            "grh_New_declarations": dict_g["named_declarations_New"],
            "compact_New_declarations": dict_c["named_declarations_New"],
            "grh_total_reuse_events": dict_g["total_reuse_events_beyond_first"],
            "compact_total_reuse_events": dict_c["total_reuse_events_beyond_first"],
        },
        "autoparam_callsite_proof_duplication": {
            "grh_autoparam_by_decls": dict_g["autoparam_by_decl_count"],
            "grh_autoparam_caller_decls": dict_g["autoparam_by_total_caller_decls"],
            "compact_autoparam_by_decls": dict_c["autoparam_by_decl_count"],
            "compact_autoparam_caller_decls": dict_c["autoparam_by_total_caller_decls"],
        },
        "grind_and_seal_infrastructure": {
            "grh_grind_attr_blocks": p_grh["attr_grind_count"],
            "compact_grind_attr_blocks": p_comp["attr_grind_count"],
            "grh_seal_commands": c_grh["seal_command_count"],
            "compact_seal_commands": c_comp["seal_command_count"],
            "grh_maxHeartbeats_overrides": c_grh["maxHeartbeats_set_option_count"],
            "compact_maxHeartbeats_overrides": c_comp["maxHeartbeats_set_option_count"],
            "lakefile_maxHeartbeats_both": 4000000,
            "lakefile_tstack_kb_both": 400000,
        },
        "tactic_density_comparison": tactic_comp,
        "local_step_comparison": local_steps_comp,
    }


def main() -> None:
    t_start = time.perf_counter()
    print("[1/5] Parsing /tmp/grh-lean/grh/ ...")
    p_grh = parse_edition("grh", GRH_ROOT / "grh")
    c_grh = summarize_census(p_grh)

    print("[2/5] Parsing /tmp/grh-lean/grh-compact/ ...")
    p_comp = parse_edition("grh-compact", GRH_ROOT / "grh-compact")
    c_comp = summarize_census(p_comp)

    print("[3/5] Computing Import DAG, Declaration Graph & Reachability ...")
    g_grh = analyze_reachability_and_graph(p_grh)
    g_comp = analyze_reachability_and_graph(p_comp)

    print("[4/5] Computing Meta-Simmy Two-Part MDL Concept Bottlenecks on grh/src/New ...")
    bottlenecks = compute_new_concept_bottlenecks(p_grh, g_grh)

    paradox = build_golf_vs_bloat_comparison(c_grh, c_comp, p_grh, p_comp, g_grh, g_comp)

    print("[5/5] Running native Rust sim_rs.Sim on star_inequality & primeRemainder ...")
    sim_results = run_sim_rs_star_inequality()

    pilot_results = run_lean_kernel_pilot()

    # Strip internal graph caches before JSON serialization
    g_grh_clean = {k: v for k, v in g_grh.items() if k != "_internal"}
    g_comp_clean = {k: v for k, v in g_comp.items() if k != "_internal"}

    out = {
        "metadata": {
            "target_repo": "/tmp/grh-lean (lsernau/grh-lean)",
            "lean_pilot_toolchain": "Lean 4.36.0-nightly",
            "combined_src_lean_files": c_grh["src_files"] + c_comp["src_files"],
            "combined_all_lean_files": c_grh["all_repo_lean_files"] + c_comp["all_repo_lean_files"],
            "total_xray_runtime_sec": round(time.perf_counter() - t_start, 2),
        },
        "part1_census": {
            "grh": c_grh,
            "grh_compact": c_comp,
        },
        "part1_golf_vs_kernel_bloat_paradox": paradox,
        "part1_reachability_and_dead_code": {
            "grh": g_grh_clean,
            "grh_compact": g_comp_clean,
        },
        "part1_meta_simmy_concept_bottlenecks": bottlenecks,
        "part2a_sim_rs_symbolic_cancellation": sim_results,
        "part2b_lean4_kernel_pilot": pilot_results,
    }

    out_path = EXP_DIR / "results.json"
    out_path.write_text(json.dumps(out, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    print(f"\n=== X-RAY COMPLETE in {out['metadata']['total_xray_runtime_sec']}s ===")
    print(f"Combined src/ .lean files: {out['metadata']['combined_src_lean_files']} "
          f"(grh: {c_grh['src_files']}, grh-compact: {c_comp['src_files']})")
    print(f"Total lines (src/): grh={c_grh['src_total_lines']:,} vs grh-compact={c_comp['src_total_lines']:,} "
          f"({paradox['total_lines_ratio_grh_over_compact']}x)")
    print(f"Active code LoC (src/): grh={c_grh['src_active_loc']:,} vs grh-compact={c_comp['src_active_loc']:,} "
          f"({paradox['active_loc_ratio_grh_over_compact']}x)")
    print(f"Declarations (src/): grh={c_grh['src_declarations']:,} vs grh-compact={c_comp['src_declarations']:,} "
          f"(deleted {paradox['dictionary_erosion']['deleted_helper_declarations']:,} declarations = "
          f"-{paradox['dictionary_erosion']['deleted_pct']}%)")
    print(f"Sorry tokens in src/: grh={c_grh['sorry_tokens_in_src']}, grh-compact={c_comp['sorry_tokens_in_src']}")
    print(f"Reachability grh: Tier1 unreachable={g_grh_clean['reachability']['tier1_syntactic_unreachable_decls']:,}, "
          f"Tier2 provably dead={g_grh_clean['reachability']['tier2_provably_dead_decls']:,} "
          f"({g_grh_clean['reachability']['tier2_provably_dead_active_loc']:,} active LoC)")
    print(f"Reachability grh-compact: Tier1 unreachable={g_comp_clean['reachability']['tier1_syntactic_unreachable_decls']:,}, "
          f"Tier2 provably dead={g_comp_clean['reachability']['tier2_provably_dead_decls']:,} "
          f"({g_comp_clean['reachability']['tier2_provably_dead_active_loc']:,} active LoC)")
    print("\n--- sim_rs Results ---")
    for sc in sim_results["cases"]:
        print(f"  [{sc['id']}]")
        print(f"    std : {sc['standard_sim']['plain']}  (E: {sc['standard_sim']['initial_energy']} -> {sc['standard_sim']['final_energy']})")
        print(f"    mdl : {sc['two_part_mdl_sim']['plain']}  dict={sc['two_part_mdl_sim']['dictionary']}  "
              f"(E: {sc['two_part_mdl_sim']['initial_energy']} -> {sc['two_part_mdl_sim']['final_energy']})")


if __name__ == "__main__":
    main()
