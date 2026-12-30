#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""The English statements of the results, and the check that they still match the Lean.

    python3 docs/build/statements.py

`docs/statements.json` gives, for a group of rows of `docs/result-index.json`, a text in English written
from the Lean statements of the group, and the fingerprint of these statements: the hash of their full
internal form and of the definitions of the library that they use. A text whose fingerprint has changed
must be read again against the Lean; this script then fails, and so does `make_site.py`. `settings`
gives, for some results, what their texts have in common; it is part of each of these texts. `notions`
gives, for some results, the entries of `docs/glossary.json` that their texts use without explaining them.
In the glossary each notion has its text, the definitions of the library behind it and their fingerprint.
"""
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def groups(item):
    """The rows of a result, those with the same declarations and the same coverage together."""
    out = []
    for row in item["rows"]:
        key = (row["variant"], row["relationship"], row["result"],
               tuple(d["name"] for d in row["declarations"]))
        for k, rows in out:
            if k == key and key[3]:
                rows.append(row)
                break
        else:
            out.append((key, [row]))
    return [rows for _, rows in out]


def label(item, rows):
    """The name of a group in `statements.json`."""
    parts = " ".join(r["part"] for r in rows if r["part"])
    variant = "" if rows[0]["variant"] == "literal" else f" [{rows[0]['variant']}]"
    return f"{item['item']} {parts}".strip() + variant


def printed(names):
    """What `Statements.lean` prints for every name."""
    with tempfile.TemporaryDirectory() as tmp:
        given, result = Path(tmp) / "names", Path(tmp) / "statements.json"
        given.write_text("\n".join(names) + "\n")
        done = subprocess.run(
            ["lake", "env", "lean", "-DautoImplicit=false", str(HERE / "Statements.lean")], cwd=ROOT,
            capture_output=True, text=True,
            env={**os.environ, "STATEMENTS_IN": str(given), "STATEMENTS_OUT": str(result)})
        if done.returncode or not result.exists():
            sys.exit(f"Statements.lean failed\n{done.stdout[-2000:]}{done.stderr[-1000:]}")
        return {n: r for n, r in zip(names, json.loads(result.read_text()))}


def fingerprint(records):
    """The hash of the statements of a group and of the definitions that they use."""
    full = {}
    for r in records:
        for d in [r["statement"], *r["definitions"]]:
            full[d["name"]] = d["raw"]
    text = "\n".join(f"{n}\n{full[n]}" for n in sorted(full))
    return hashlib.sha256(text.encode()).hexdigest()[:16]


def load(index):
    """The settings by result, the texts by group name and what Lean prints, once all is checked."""
    data = json.loads((ROOT / "docs/statements.json").read_text())
    texts, settings = data["statements"], data["settings"]
    wanted = {}
    items = {name.split()[0] for name in texts}
    for item in index:
        for rows in groups(item):
            if rows[0]["declarations"]:
                wanted[label(item, rows)] = [d["name"] for d in rows[0]["declarations"]]
    problems = [f"{n}: no text" for n in wanted if n not in texts]
    problems += [f"{n}: no such group of rows" for n in texts if n not in wanted]
    problems += [f"{n}: a setting without texts" for n in settings if n not in items]
    found = printed(sorted({d for ds in wanted.values() for d in ds}))
    for n in wanted.keys() & texts.keys():
        if fingerprint([found[d] for d in wanted[n]]) != texts[n]["fingerprint"]:
            problems.append(f"{n}: the Lean statement has changed since this text was written")
    glossary, notions = load_glossary(), data.get("notions", {})
    problems += [f"{n}: notions without texts" for n in notions if n not in items]
    problems += [f"{n}: no notion {x!r}" for n, used in notions.items() for x in used if x not in glossary]
    if problems:
        sys.exit("docs/statements.json\n  " + "\n  ".join(sorted(problems)))
    return settings, {n: t["text"] for n, t in texts.items()}, found, notions, glossary


def load_glossary():
    """The notions of the glossary, once their definitions are checked."""
    path = ROOT / "docs/glossary.json"
    if not path.exists():
        return {}
    glossary = json.loads(path.read_text())["notions"]
    found = printed(sorted({d for notion in glossary.values() for d in notion["lean"]}))
    problems = [f"{name}: a definition has changed since this text was written" for name, notion in glossary.items()
                if fingerprint([found[d] for d in notion["lean"]]) != notion["fingerprint"]]
    problems += [f"{name}: no notion {x!r}" for name, notion in glossary.items()
                 for x in notion["uses"] if x not in glossary]
    if problems:
        sys.exit("docs/glossary.json\n  " + "\n  ".join(problems))
    return glossary


if __name__ == "__main__":
    _, checked, _, _, known = load(json.loads((ROOT / "docs/result-index.json").read_text())["items"])
    print(f"{len(checked)} English statements and {len(known)} notions match the Lean")
