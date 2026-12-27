#!/usr/bin/env python3
"""Track T1 hygiene checks (AGENTS.md §2.3).

Two independent lines of defence:

1. **Semantic (primary).** `scripts/Axioms.lean` audits every constant of the package and prints
   `AUDIT-AXIOM <axiom> <- <constant>` for each axiom outside propext / Classical.choice /
   Quot.sound. This catches `sorry`, `admit`, `stop`, `native_decide`, `decide +native` and
   `axiom` declarations however they are spelled. Any such line is a violation (`sorryAx` is
   tolerated only with --allow-sorry, i.e. on statement-freeze branches).
2. **Textual (secondary).** Scan of the Lean sources (comments and string/char literals
   stripped) for: sorry, admit, stop, `axiom` declarations, native_decide, `decide +native`,
   `maxHeartbeats 0`; and of the build log for "declaration uses".

usage: hygiene.py <lean-project-dir> <axioms-output-file> <build-log-file> [--allow-sorry]
Exit code 0 = clean, 1 = violation.

History: hardened after the P0 review (REVIEWS/P0_review.md, Finding 3), which demonstrated five
bypasses of the first version.
"""
import re
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
IDENT = re.compile(r"[A-Za-z0-9_'.!?\u0370-\u03FF\u2070-\u209F\u2100-\u214F]")


def strip_comments(src: str) -> str:
    """Remove `--` comments, nested `/- -/` comments, string, raw-string and char literals."""
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        two = src[i:i + 2]
        ch = src[i]
        if depth > 0:
            if two == "/-":
                depth += 1; i += 2
            elif two == "-/":
                depth -= 1; i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if two == "/-":
            depth = 1; i += 2; continue
        if two == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        # character literals that contain a double quote: '"' and '\"'
        if src[i:i + 3] == "'\"'":
            out.append("' '"); i += 3; continue
        if src[i:i + 4] == "'\\\"'":
            out.append("' '"); i += 4; continue
        # raw strings r"..." and r#"..."# (no escapes inside)
        if ch == "r" and (i == 0 or not IDENT.match(src[i - 1])):
            m = re.match(r'r(#*)"', src[i:])
            if m:
                close = '"' + m.group(1)
                j = src.find(close, i + len(m.group(0)))
                j = n if j < 0 else j + len(close)
                out.append('""' + "\n" * src.count("\n", i, j)); i = j; continue
        if ch == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append('""' + "\n" * src.count("\n", i, min(j + 1, n))); i = j + 1; continue
        out.append(ch); i += 1
    return "".join(out)


def main() -> int:
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    allow_sorry = "--allow-sorry" in sys.argv
    proj, axioms_file, build_log = Path(args[0]), Path(args[1]), Path(args[2])
    word = lambda w: re.compile(r"(?<![\w.])" + w + r"(?![\w.'])")
    patterns = {
        "admit": word("admit"),
        "stop (tactic; closes the goal with sorryAx)": word("stop"),
        "axiom declaration": re.compile(r"(?<![\w.'])axiom\s"),
        "native_decide": re.compile(r"native_decide"),
        "decide +native": re.compile(r"\+\s*native\b"),
        "maxHeartbeats 0": re.compile(r"maxHeartbeats\s*(?::=|=)?\s*0+(?![\d.])"),
    }
    if not allow_sorry:
        patterns["sorry"] = word("sorry")
    bad = 0
    # every Lean file of the project (not only the library directory) + the audit script
    files = sorted(p for p in proj.rglob("*.lean") if ".lake" not in p.parts)
    files += sorted((proj.parent / "scripts").glob("*.lean"))
    for f in files:
        code = strip_comments(f.read_text(encoding="utf-8"))
        for name, pat in patterns.items():
            if f.name == "Axioms.lean" and name == "axiom declaration":
                continue  # the audit script mentions the word in identifiers/strings only
            for m in pat.finditer(code):
                line = code.count("\n", 0, m.start()) + 1
                print(f"HYGIENE VIOLATION [{name}] {f}:{line}")
                bad += 1
    # global options in the Lake configuration
    for cfg in ("lakefile.toml", "lakefile.lean"):
        c = proj / cfg
        if c.exists() and patterns["maxHeartbeats 0"].search(c.read_text(encoding="utf-8")):
            print(f"HYGIENE VIOLATION [maxHeartbeats 0] {c}"); bad += 1
    # build log
    log = build_log.read_text(encoding="utf-8", errors="replace") if build_log.exists() else ""
    if not log.strip():
        print(f"HYGIENE VIOLATION [build] {build_log} is missing or empty"); bad += 1
    if "Build completed successfully" not in log:
        print("HYGIENE VIOLATION [build] build did not complete successfully"); bad += 1
    n_sorry_warn = log.count("declaration uses")
    if n_sorry_warn and not allow_sorry:
        print(f"HYGIENE VIOLATION [build] {n_sorry_warn} 'declaration uses sorry' warning(s)"); bad += 1
    # semantic audit
    text = axioms_file.read_text(encoding="utf-8") if axioms_file.exists() else ""
    m = re.search(r"AUDIT: audited (\d+) constants", text)
    if not m or int(m.group(1)) == 0:
        print(f"HYGIENE VIOLATION [audit] no package audit found in {axioms_file}"); bad += 1
    if re.search(r"\berror\b", text):
        print(f"HYGIENE VIOLATION [audit] {axioms_file} contains an error message"); bad += 1
    n_sorry_ax = 0
    for ax, decl in re.findall(r"^AUDIT-AXIOM (\S+) <- (\S+)", text, flags=re.M):
        if ax == "sorryAx" and allow_sorry:
            n_sorry_ax += 1
            continue
        print(f"HYGIENE VIOLATION [axiom {ax}] used by {decl}"); bad += 1
    for decl, axs in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, flags=re.S):
        for ax in [a.strip() for a in axs.split(",") if a.strip()]:
            if ax == "sorryAx" and allow_sorry:
                continue
            if ax not in ALLOWED_AXIOMS:
                print(f"HYGIENE VIOLATION [axiom {ax}] used by {decl}"); bad += 1
    print(f"hygiene: scanned {len(files)} Lean files, audited {m.group(1) if m else 0} constants, "
          f"{bad} violation(s)"
          + (f" [statement-freeze mode: {n_sorry_ax} constants depend on sorryAx, "
             f"{n_sorry_warn} sorry warnings]" if allow_sorry else ""))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
