#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Build every library module, compile the examples, and audit axioms and docstrings.

Run it from anywhere: `python3 scripts/check.py`. CI runs the same command. It

1. scans the Lean sources, outside comments and strings, for `sorry`, `admit`, added axioms,
   native evaluation and `debug.skipKernelTC`;
2. discovers every `.lean` file of the library from the checkout, never from a list kept by
   hand, and builds each one with `lake build --wfail`, so that a module that nothing
   imports is still checked and any warning fails the check;
3. compiles each example file with `autoImplicit` off and warnings as errors;
4. generates a temporary Lean file importing every module, and checks that every constant,
   private ones included, depends only on the axioms `propext`, `Classical.choice` and
   `Quot.sound`;
5. checks that every declaration named in `docs/result-index.json` exists, in the module that
   the index gives;
6. runs `#lint only docBlame` (from Batteries, which Mathlib brings).

`--lint-report` runs the environment linters (`#lint`) over every built module instead and
prints the findings by linter; it exits 0 unless `--strict` is given.

The audit of axioms does not replay declarations in the kernel. For that, run
`lake env leanchecker` after a build.
"""

import argparse
import json
from collections import Counter
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]

LIBRARY = "Kallenberg"  # name of the `lean_lib` and of its root folder and root file
EXAMPLES = ["KallenbergTest"]  # files or folders of self-contained example files
INDEX = "docs/result-index.json"
ALLOWED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
EXAMPLE_OPTIONS = ["-DautoImplicit=false", "-DwarningAsError=true"]
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|bv_decide|axiom|debug\.skipKernelTC)\b")

IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")


def lean_name(module: str) -> str:
    """Write a module name for Lean source, quoting components that need `«…»`."""
    return ".".join(c if IDENT.fullmatch(c) else f"«{c}»" for c in module.split("."))


def modules(package: Path, root: str) -> list[str]:
    """Return the module names of `root`, its root file first when it exists."""
    sources = sorted(p for p in (package / root).rglob("*.lean") if ".lake" not in p.parts)
    if (package / f"{root}.lean").is_file():
        sources.insert(0, package / f"{root}.lean")
    if not sources:
        raise SystemExit(f"No Lean sources found for {root} in {package}")
    return [".".join(p.relative_to(package).with_suffix("").parts) for p in sources]


def run(*args: str) -> None:
    shown = " ".join(args)
    print("+ " + (shown if len(shown) < 300 else shown[:300] + f" … ({len(args)} arguments)"),
          flush=True)
    done = subprocess.run(args, cwd=ROOT)
    if done.returncode != 0:
        raise SystemExit(done.returncode)


def has_mathlib() -> bool:
    """Whether Mathlib is among the dependencies recorded in the Lake manifest."""
    try:
        manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return False
    return any(p.get("name") == "mathlib" for p in manifest.get("packages", []))


def read_index(path: Path) -> list[tuple[str, str]]:
    """The (declaration, module) pairs of the result index."""
    index = json.loads(path.read_text(encoding="utf-8"))
    pairs = {(d["name"], d["module"])
             for item in index["items"] for row in item["rows"] for d in row["declarations"]}
    return sorted(pairs)


def code_only(text: str) -> str:
    """Blank the comments and string literals of a Lean source, keeping the line breaks."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        elif depth:
            out.append("\n" if text[i] == "\n" else "")
            i += 1
        elif text.startswith("--", i):
            i = text.find("\n", i) if "\n" in text[i:] else len(text)
        elif text[i] == '"' and text[i - 1:i + 2] != "'\"'":
            i += 1
            while i < len(text) and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def scan_sources(names: list[str]) -> None:
    """Fail on an unfinished proof, an added axiom or native evaluation in the sources."""
    found = []
    for name in names:
        path = ROOT / (name.replace(".", "/") + ".lean")
        code = code_only(path.read_text(encoding="utf-8"))
        for number, line in enumerate(code.splitlines(), 1):
            if hit := FORBIDDEN.search(line):
                found.append(f"{path.relative_to(ROOT)}:{number}: {hit[0]}")
    if found:
        raise SystemExit("Forbidden in the sources:\n" + "\n".join(found))
    print(f"Source scan passed: {len(names)} files.", flush=True)


def audit_source(names: list[str], library: str, doc_lint: bool,
                 index: list[tuple[str, str]]) -> str:
    imports = "\n".join(f"import {lean_name(name)}" for name in names)
    tools = ["Lean.Elab.Command", "Lean.Util.CollectAxioms"]
    tools += ["Batteries.Tactic.Lint"] if doc_lint else []
    tool_imports = "\n".join(f"import {name}" for name in tools)
    # the names are read from strings: Lean's compiler refuses array literals of thousands of names
    expected = " ".join(lean_name(name) for name in names)
    allowed = ", ".join(f"`{name}" for name in ALLOWED_AXIOMS)
    lint_cmd = f"\n#lint only docBlame in {library}\n" if doc_lint else ""
    listed = " ".join(f"{lean_name(name)}" for pair in index for name in pair)
    return f"""{imports}
{tool_imports}

/-! Generated axiom audit of every project constant, private and generated ones included. -/

open Lean in
set_option maxHeartbeats 0 in
-- One pass over every constant of the audited modules.
run_cmd do
  let env ← getEnv
  let names (s : String) : Array Name := (s.splitOn " ").toArray.map String.toName
  let expected := names "{expected}"
  let allowed : Array Name := #[{allowed}]
  let index := names "{listed}"
  let mut wrong : Array Name := #[]
  for i in [:index.size / 2] do
    let name := index[2 * i]!
    let modName := index[2 * i + 1]!
    let found := (env.getModuleIdxFor? name).map (env.header.moduleNames[·]!)
    unless found == some modName do
      wrong := wrong.push name
  unless wrong.isEmpty do
    throwError "{{wrong.size}} names of the index are not in the module given: {{wrong.toList}}"
  logInfo m!"Result index: {{index.size / 2}} declarations found in their modules."
  let audited : NameSet := expected.foldl (·.insert ·) {{}}
  let mut checked : Nat := 0
  for modName in expected do
    unless env.header.moduleNames.contains modName do
      throwError "Missing audited module {{modName}}"
  for idx in [:env.header.moduleNames.size] do
    if audited.contains env.header.moduleNames[idx]! then
      for name in env.header.moduleData[idx]!.constNames do
        for ax in (← collectAxioms name) do
          unless allowed.contains ax do
            throwError "Forbidden axiom {{ax}} in {{name}}"
        checked := checked + 1
  if checked == 0 then throwError "Audit selected no project constants"
  logInfo m!"Axiom audit passed: {{checked}} constants from {{expected.size}} modules."
{lint_cmd}"""


def example_files(entries: list[str]) -> list[Path]:
    files = []
    for entry in entries:
        path = ROOT / entry
        if path.is_dir():
            files.extend(sorted(p for p in path.rglob("*.lean") if ".lake" not in p.parts))
        elif path.is_file():
            files.append(path)
        else:
            raise SystemExit(f"Example path not found: {entry}")
    return files


def lint_report(names: list[str], library: str, strict: bool) -> int:
    probe = "\n".join(f"import {lean_name(name)}" for name in names)
    probe += "\nimport Batteries.Tactic.Lint"
    probe += "\nimport Mathlib.Tactic.Linter.Lint" if has_mathlib() else ""
    probe += f"\n\n#lint in {library}\n"
    with tempfile.TemporaryDirectory(prefix="lint-report-") as temporary:
        path = Path(temporary) / "Lint.lean"
        path.write_text(probe, encoding="utf-8")
        done = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                              capture_output=True, text=True)
    output = done.stdout + done.stderr
    counts: Counter[str] = Counter()
    linter = None
    for line in output.splitlines():
        found = re.match(r"/- The `(\w+)` linter reports", line)
        if found:
            linter = found.group(1)
        elif line.startswith("#check") and linter:
            counts[linter] += 1
    if done.returncode != 0 and not counts:
        print(output)
        print("lint probe failed: build the library first", file=sys.stderr)
        return 2
    summary = [ln for ln in output.splitlines() if "errors in" in ln or "linting checks" in ln]
    print(output if counts else "\n".join(summary))
    for name, count in sorted(counts.items()):
        print(f"{name}: {count}")
    return 1 if strict and counts else 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--lint-report", action="store_true",
                        help="run Mathlib's environment linters instead of the check")
    parser.add_argument("--strict", action="store_true",
                        help="with --lint-report, exit 1 if any linter reports a finding")
    args = parser.parse_args()
    names = modules(ROOT, LIBRARY)
    if args.lint_report:
        return lint_report(names, LIBRARY, args.strict)
    scan_sources(names)
    run("lake", "build", "--wfail", LIBRARY, *(f"+{lean_name(name)}" for name in names))
    examples = example_files(EXAMPLES)
    for path in examples:
        run("lake", "env", "lean", *EXAMPLE_OPTIONS, str(path))
    with tempfile.TemporaryDirectory(prefix="library-check-") as temporary:
        audit = Path(temporary) / "Audit.lean"
        index = read_index(ROOT / INDEX)
        audit.write_text(audit_source(names, LIBRARY, True, index), encoding="utf-8")
        run("lake", "env", "lean", str(audit))
    print(f"Check passed: {len(names)} library modules, {len(examples)} example files, "
          f"{len(index)} declarations of the result index.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
