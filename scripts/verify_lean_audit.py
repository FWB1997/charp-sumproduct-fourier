#!/usr/bin/env python3
"""
Automated Verification & Audit Script for charp-sumproduct-fourier.

Checks:
  1. Static forbidden-token scan across all Lean 4 source files (zero sorry, admit,
     custom axiom, unsafe, implemented_by, @[extern], native_decide, partial, opaque).
  2. Live `lake build` and `#print axioms` audit (strictly `[propext, Classical.choice, Quot.sound]`)
     when run without `--static-only`.
  3. LaTeX structural integrity of `paper/main.tex`: balanced braces/environments,
     100% `\\ref`/`\\eqref` -> `\\label` resolution, 100% `\\cite` <-> `\\bibitem` closure.
  4. Markdown hygiene across `README.md` and `paper/charp_sumproduct_fourier.md`:
     zero bare half-width tilde `~` outside inline code / fenced code blocks (prevents
     accidental GFM strikethrough).
  5. Privacy & portability hygiene: zero absolute local paths (e.g. `C:\\Users`, `f:\\`),
     zero personal usernames, zero references to internal agent configuration files.

Usage:
  python scripts/verify_lean_audit.py               # full audit including live `lake build`
  python scripts/verify_lean_audit.py --static-only # static checks only (no Lean toolchain needed)
"""

import argparse
import pathlib
import re
import subprocess
import sys


REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"
PAPER_TEX = REPO_ROOT / "paper" / "main.tex"
PAPER_MD = REPO_ROOT / "paper" / "charp_sumproduct_fourier.md"
README_MD = REPO_ROOT / "README.md"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_PATTERNS = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"^\s*axiom\b", "custom axiom"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bimplemented_by\b", "implemented_by"),
    (r"@\[extern", "@[extern]"),
    (r"\bnative_decide\b", "native_decide"),
    (r"^\s*partial\b", "partial"),
    (r"^\s*opaque\b", "opaque"),
    (r"\bsorryAx\b", "sorryAx"),
    (r"\bLean\.ofReduceBool\b", "ofReduceBool"),
    (r"\bLean\.trustCompiler\b", "trustCompiler"),
]

PRIVACY_PATTERNS = [
    (r"[A-Za-z]:\\Users\\", "Windows user path"),
    (r"[A-Za-z]:/Users/", "Windows user path (slash)"),
    (r"f:\\AntiGravity", "Local workspace path"),
    (r"F:\\AntiGravity", "Local workspace path"),
    (r"f:/AntiGravity", "Local workspace path (slash)"),
    (r"F:/AntiGravity", "Local workspace path (slash)"),
    (r"\bfwb45\b", "Local OS username"),
    (r"formal-math-research", "Internal skill reference"),
    (r"SKILL\.md", "Internal skill file reference"),
]


def strip_lean_comments(text: str) -> str:
    """Remove Lean block comments /- ... -/ and line comments -- ... preserving line breaks."""
    out = []
    i = 0
    n = len(text)
    depth = 0
    in_string = False
    while i < n:
        if depth == 0 and not in_string and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if not in_string and text[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            if text[i] == '"' and (i == 0 or text[i - 1] != "\\"):
                in_string = not in_string
            out.append(text[i])
        elif text[i] == "\n":
            out.append("\n")
        i += 1
    return "".join(out)


def check_lean_static() -> list[str]:
    errors: list[str] = []
    lean_files = sorted(LEAN_DIR.glob("*.lean")) + sorted((LEAN_DIR / "CharpSumProduct").glob("*.lean"))
    if not lean_files:
        return ["No Lean source files found in lean/"]
    print(f"[INFO] Scanning {len(lean_files)} Lean files for forbidden tokens...")
    for path in lean_files:
        raw = path.read_text(encoding="utf-8")
        cleaned = strip_lean_comments(raw)
        for lineno, line in enumerate(cleaned.splitlines(), 1):
            for pat, label in FORBIDDEN_PATTERNS:
                if re.search(pat, line):
                    errors.append(f"{path.relative_to(REPO_ROOT)}:{lineno}: forbidden token `{label}`: {line.strip()}")
    if not errors:
        print(f"[PASS] Static Lean forbidden-token scan clean across {len(lean_files)} files.")
    return errors


def check_lean_live() -> list[str]:
    errors: list[str] = []
    print("[INFO] Running live `lake build` and checking `#print axioms`...")
    proc = subprocess.run(
        ["lake", "build"],
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    if proc.returncode != 0:
        errors.append(f"`lake build` failed with exit code {proc.returncode}:\n{combined[-3000:]}")
        return errors

    # Verify `#print axioms` output by running `lake env lean CharpSumProduct.lean`
    root_file = LEAN_DIR / "CharpSumProduct.lean"
    if not root_file.exists():
        errors.append("Missing root file lean/CharpSumProduct.lean")
        return errors
    ax_proc = subprocess.run(
        ["lake", "env", "lean", "CharpSumProduct.lean"],
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    ax_out = (ax_proc.stdout or "") + "\n" + (ax_proc.stderr or "")
    if ax_proc.returncode != 0:
        errors.append(f"`lake env lean CharpSumProduct.lean` failed with exit code {ax_proc.returncode}:\n{ax_out[-3000:]}")
        return errors

    # Parse all `'...' depends on axioms: [...]` blocks (may wrap across lines)
    pattern = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", re.MULTILINE | re.DOTALL)
    no_ax_pattern = re.compile(r"'([^']+)'\s+does not depend on any axioms", re.MULTILINE)
    checked = 0
    for m in pattern.finditer(ax_out):
        thm = m.group(1)
        axs = {tok.strip() for tok in m.group(2).split(",") if tok.strip()}
        checked += 1
        disallowed = axs - ALLOWED_AXIOMS
        if disallowed:
            errors.append(f"Theorem `{thm}` depends on disallowed axioms: {sorted(disallowed)}")
    for _ in no_ax_pattern.finditer(ax_out):
        checked += 1
    if checked == 0:
        errors.append("No `#print axioms` lines parsed from `CharpSumProduct.lean`!")
    elif not errors:
        print(f"[PASS] Live `lake build` succeeded and {checked} exported theorems verified strictly within {sorted(ALLOWED_AXIOMS)}.")
    return errors


def check_latex() -> list[str]:
    errors: list[str] = []
    if not PAPER_TEX.exists():
        return [f"Missing {PAPER_TEX.relative_to(REPO_ROOT)}"]
    text = PAPER_TEX.read_text(encoding="utf-8")
    # Strip LaTeX % comments (excluding escaped \%)
    lines = []
    for line in text.splitlines():
        m = re.search(r"(?<!\\)%", line)
        lines.append(line[: m.start()] if m else line)
    cleaned = "\n".join(lines)

    # Check \begin{env} / \end{env} balance
    env_stack = []
    for m in re.finditer(r"\\(begin|end)\{([^}]+)\}", cleaned):
        kind, env = m.group(1), m.group(2)
        if kind == "begin":
            env_stack.append(env)
        else:
            if not env_stack or env_stack[-1] != env:
                errors.append(f"LaTeX environment mismatch: \\end{{{env}}} (stack top: {env_stack[-1] if env_stack else 'EMPTY'})")
            else:
                env_stack.pop()
    if env_stack:
        errors.append(f"Unclosed LaTeX environments: {env_stack}")

    # Check labels & refs
    labels = set(re.findall(r"\\label\{([^}]+)\}", cleaned))
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", cleaned))
    missing_refs = sorted(refs - labels)
    if missing_refs:
        errors.append(f"Unresolved LaTeX \\ref/\\eqref targets: {missing_refs}")

    # Check cites & bibitems
    bibitems = set(re.findall(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}", cleaned))
    cites: set[str] = set()
    for m in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", cleaned):
        for key in m.group(1).split(","):
            if key.strip():
                cites.add(key.strip())
    missing_cites = sorted(cites - bibitems)
    unused_bibs = sorted(bibitems - cites)
    if missing_cites:
        errors.append(f"Unresolved LaTeX \\cite keys: {missing_cites}")
    if unused_bibs:
        errors.append(f"Unused \\bibitem entries in bibliography: {unused_bibs}")

    if not errors:
        print(f"[PASS] LaTeX audit clean: {len(labels)} labels, {len(refs)} refs, {len(bibitems)} bibitems (100% closed).")
    return errors


def check_markdown_no_bare_tilde(path: pathlib.Path) -> list[str]:
    errors: list[str] = []
    if not path.exists():
        return [f"Missing {path.relative_to(REPO_ROOT)}"]
    text = path.read_text(encoding="utf-8")
    in_fence = False
    for lineno, line in enumerate(text.splitlines(), 1):
        stripped = line.lstrip()
        if stripped.startswith("```"):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        # Remove inline code spans `...` and display/inline math $...$ where \sim or ~ may legitimately occur?
        # Even stricter: remove only backtick inline code spans; in prose & tables no bare ~ allowed!
        no_code = re.sub(r"`[^`]*`", "", line)
        no_escaped = no_code.replace(r"\~", "")
        if "~" in no_escaped:
            errors.append(f"{path.relative_to(REPO_ROOT)}:{lineno}: bare half-width `~` outside code span: {line.strip()}")
    if not errors:
        print(f"[PASS] Markdown no-bare-tilde check clean for {path.relative_to(REPO_ROOT)}.")
    return errors


def check_privacy() -> list[str]:
    errors: list[str] = []
    targets = (
        sorted(REPO_ROOT.glob("*.md"))
        + sorted((REPO_ROOT / "paper").glob("*"))
        + sorted((REPO_ROOT / "scripts").glob("*.py"))
        + sorted(LEAN_DIR.glob("*.lean"))
        + sorted((LEAN_DIR / "CharpSumProduct").glob("*.lean"))
    )
    for path in targets:
        if not path.is_file() or path.name == "verify_lean_audit.py":
            continue
        text = path.read_text(encoding="utf-8", errors="replace")
        for lineno, line in enumerate(text.splitlines(), 1):
            for pat, label in PRIVACY_PATTERNS:
                if re.search(pat, line):
                    errors.append(f"{path.relative_to(REPO_ROOT)}:{lineno}: privacy/portability leak ({label}): {line.strip()}")
    if not errors:
        print(f"[PASS] Privacy & portability scan clean across {len(targets)} tracked files.")
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Lean 4, LaTeX, Markdown, and portability invariants.")
    parser.add_argument("--static-only", action="store_true", help="Skip live `lake build` and `#print axioms`.")
    args = parser.parse_args()

    all_errors: list[str] = []
    all_errors.extend(check_lean_static())
    if not args.static_only:
        all_errors.extend(check_lean_live())
    all_errors.extend(check_latex())
    for md in (README_MD, PAPER_MD):
        all_errors.extend(check_markdown_no_bare_tilde(md))
    all_errors.extend(check_privacy())

    if all_errors:
        print("\n=== AUDIT FAILURES ===")
        for err in all_errors:
            print(f"[FAIL] {err}")
        return 1

    print("\nALL_LEAN_AND_REPO_AUDITS_PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
