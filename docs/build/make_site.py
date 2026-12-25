#!/usr/bin/env python3
"""Build the web site of the library: result index, guide, and one page per module.

    python3 docs/build/make_site.py [--ref REF] [--out DIR]

Run it after `lake build`, from anywhere in the repository. It needs the Python package `markdown`.
The site is written to DIR (default `docs/build/.lake/site`); nothing is published. REF is the tag or
commit that the source links name (default: `v` and the version in `lakefile.toml`).

The pages of the modules come from doc-gen4, through the program `apipages` of this folder. Links to
Mathlib and to Lean go to the public Mathlib documentation, which follows the latest Mathlib: a name
changed since the version used here leads to the top of the page, or to a missing page.
"""
import argparse
import html
import json
import re
import shutil
import subprocess
import sys
from collections import Counter
from pathlib import Path

import markdown

import statements

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LIBRARY = "Kallenberg"
REPOSITORY = "https://github.com/igor-kortchemski/kallenberg-lean"
MATHLIB = "https://leanprover-community.github.io/mathlib4_docs/"
TITLE = "Foundations of Modern Probability in Lean"
CHAPTERS = {
    "1": "Sets and functions, measures and integration", "2": "Measure extension and decomposition",
    "3": "Kernels, disintegration, and invariance", "4": "Processes, distributions, and independence",
    "5": "Random sequences, series, and averages", "6": "Gaussian and Poisson convergence",
    "7": "Infinite divisibility and general null arrays", "8": "Conditioning and disintegration",
    "9": "Optional times and martingales", "A": "Appendices A1 to A4"}
STATUS = {"full": "In full", "part": "In part", "counterexample": "With a counterexample",
          "open": "Not covered"}
RELATION = {"equivalent": "Same statement", "generalization": "More general",
            "special_case": "Special case", "partial": "In part", "counterexample": "Counterexample",
            "unassessed": "Stated only", "none": "Not covered"}
VARIANT = {"modified": "modified statement", "alternative": "other reading"}


def run(*command, cwd):
    print("+ " + " ".join(command[:4]) + (" …" if len(command) > 4 else ""), flush=True)
    subprocess.run(command, cwd=cwd, check=True)


def page_of(module):
    return module.replace(".", "/") + ".html"


def code(name):
    """A declaration name that may break after its dots."""
    return "<code>" + html.escape(name).replace(".", ".<wbr>").replace("_", "_<wbr>") + "</code>"


def link(name, module):
    base = "./" if module.split(".")[0] == LIBRARY else MATHLIB
    note = "" if base == "./" else ' <span class="origin">Mathlib</span>'
    return f'<a href="{base}{page_of(module)}#{html.escape(name)}">{code(name)}</a>{note}'


class Names:
    """The declarations that have a page here, found by full name or by an unambiguous ending."""

    def __init__(self, site):
        data = json.loads((site / "declarations/declaration-data.bmp").read_text())["declarations"]
        self.link = {n: d["docLink"] for n, d in data.items()}
        self.ending = {}
        for name in self.link:
            parts = name.split(".")
            for i in range(len(parts)):
                self.ending.setdefault(".".join(parts[i:]), set()).add(name)

    def linked(self, text):
        """`text`, HTML with <code> elements, with links on the names of declarations."""
        def one(m):
            name = html.unescape(m[1])
            found = {name} if name in self.link else self.ending.get(name, set())
            if len(found) != 1:
                return m[0]
            return f'<a href="{html.escape(self.link[next(iter(found))])}">{m[0]}</a>'
        return re.sub(r"<code>([^<]*)</code>", one, text)


def remark(text, names):
    return names.linked(re.sub(r"`([^`]*)`", r"<code>\1</code>", html.escape(text)))


def english(text):
    """HTML of an English statement: Markdown, with the formulas kept for MathJax."""
    formulas = []

    def keep(m):
        formulas.append(html.escape(m[0]))
        return f"\ue000{len(formulas) - 1}\ue001"
    body = markdown.markdown(re.sub(r"\$\$.+?\$\$|\$[^$]+?\$", keep, text, flags=re.S))
    body, n = re.subn("\ue000(\\d+)\ue001", lambda m: formulas[int(m[1])], body)
    if n != len(formulas) or "$" in re.sub(r"\$\$.+?\$\$|\$[^$]+?\$", "", body, flags=re.S):
        sys.exit(f"a formula was lost in: {text[:80]}")
    return body


def lean_html(d, record, site):
    """A Lean statement: its header on its page, with the links, or else as Lean prints it."""
    s = record["statement"]
    if s["theorem"] and d["module"].split(".")[0] == LIBRARY:
        page = (site / page_of(d["module"])).read_text()
        start = page.index('<div class="decl_header">', page.index(f'id="{html.escape(d["name"])}"'))
        depth = 0
        for m in re.finditer(r"<(/?)div\b", page[start:]):
            depth += -1 if m[1] else 1
            if depth == 0:
                header = page[start:start + m.start()] + "</div>"
                return re.sub(r'(href=")(?:\.\.?/)+', r"\1./", header)
    return f"<pre><code>{html.escape(s['text'])}</code></pre>"


def group_html(rows, text, records, names, site):
    """The rows of a result that have the same declarations: one text, the Lean, the remarks."""
    relation = RELATION[rows[0]["relationship"]]
    if rows[0]["variant"] in VARIANT:
        relation += f" ({VARIANT[rows[0]['variant']]})"
    parts = ", ".join(html.escape(r["part"]) for r in rows if r["part"])
    decls = rows[0]["declarations"]
    shown = ""
    if text:
        lean = "".join(f"<li>{link(d['name'], d['module'])}{lean_html(d, records[d['name']], site)}</li>"
                       for d in decls)
        shown = (f'<div class="english">{english(text)}</div>'
                 f'<details class="lean"><summary>Lean</summary><ul>{lean}</ul></details>')
    elif decls:
        shown = "<ul>" + "".join(f"<li>{link(d['name'], d['module'])}</li>" for d in decls) + "</ul>"
    remarks = list(dict.fromkeys(r["qualification"] for r in rows if r["qualification"]))
    shown += "".join(f'<p class="remark">{remark(r, names)}</p>' for r in remarks)
    part = f'<span class="part">{parts}</span> ' if parts else ""
    return f"<dt>{part}{relation}</dt><dd>{shown}</dd>"


def results_html(items, names, settings, texts, records, site):
    out, chapter = [], None
    for item in items:
        number = item["item"]
        c = "A" if number.startswith("A") else number.split(".")[0]
        if c != chapter:
            if chapter:
                out.append("</section>")
            chapter = c
            head = CHAPTERS[c] if c == "A" else f"Chapter {c}. {CHAPTERS[c]}"
            out.append(f'<section class="chapter"><h2 id="chapter-{c}">{head}</h2>')
        status = item["status"]
        out.append(f'<article class="result" id="{number}" data-status="{status}"><h3>'
                   f'<a class="self" href="#{number}">{item["kind"].capitalize()} {number}</a> '
                   f'<span class="topic">{html.escape(item["topic"])}</span> '
                   f'<span class="status {status}">{STATUS[status]}</span></h3>')
        if number in settings:
            out.append(f'<div class="english setting">{english(settings[number])}</div>')
        out.append("<dl>")
        for rows in statements.groups(item):
            text = texts.get(statements.label(item, rows))
            out.append(group_html(rows, text, records, names, site))
        out.append("</dl></article>")
    return "\n".join(out + ["</section>"])


def home(items, results, version):
    chapters = "".join(f'<li><a href="#chapter-{c}">{title if c == "A" else f"{c}. {title}"}</a></li>'
                       for c, title in CHAPTERS.items())
    count = Counter(item["status"] for item in items if not item["item"].startswith("A"))
    if count["open"]:
        sys.exit("the sentence on the coverage does not mention results that are not covered")
    options = "".join(f'<option value="{k}">{v}</option>' for k, v in STATUS.items())
    return f"""<main class="site"><a id="top"></a>
<h1>{TITLE}</h1>
<p>A <a href="https://lean-lang.org">Lean</a> library that follows the numbered results of Chapters 1
to 9 of O. Kallenberg, <cite>Foundations of Modern Probability</cite> (third edition, Springer, 2021).
This page lists them in the order of the book, with the Lean declarations and what they cover.</p>
<p>The statements in English were written from the Lean statements by this project. They are not
quotations from the book: the numbers refer to its third edition. Under each of them, <em>Lean</em>
opens the Lean statement. An entry without an English text is not covered: it has no declaration. Some
Lean statements only ask a random element to be almost surely equal to a measurable map: the English
texts do not mention it.</p>
<p>Before reading a Lean statement, see <a href="./guide.html">how the mathematics is written</a>. The
<a href="{REPOSITORY}">repository</a> says how to install the library and how to check it. Version
{version}.</p>
<p class="note">This is an independent project, not affiliated with the author or the publisher of the
book.</p>
<ul class="chapters">{chapters}</ul>
<p id="coverage">Of the {count.total()} numbered results of Chapters 1 to 9, {count["full"]} are covered in full,
{count["part"]} in part, and {count["counterexample"]} have a counterexample; the
<a href="{REPOSITORY}#what-is-covered">README</a> gives the numbers by chapter.</p>
<p><strong>In full</strong>: every part is proved, as stated or more generally. <strong>In part</strong>:
some part is missing, or proved in a special case or a modified form. <strong>With a
counterexample</strong>: some part, in the reading that the entry describes, has a counterexample in
Lean. It concerns that reading only, and is not a claim about what the author meant (see
<a href="./guide.html#two-readings-of-a-statement">two readings of a statement</a>).</p>
<form class="filter" role="search" onsubmit="return false">
<label>Find a result <input type="search" id="filter-text" placeholder="7.5, Skorohod, coupling…"
autocomplete="off"></label>
<label>Coverage <select id="filter-status"><option value="">All</option>{options}</select></label>
<output id="filter-count" aria-live="polite"></output></form>
{results}
<script src="./results.js"></script><script src="./formulas.js"></script></main>"""


def guide(names):
    text = (ROOT / "docs/ENCODINGS.md").read_text()
    body = markdown.markdown(text.replace(" [kallenberg2021]", ""), extensions=["toc", "sane_lists"])
    return f'<main class="site"><a id="top"></a>{names.linked(body)}</main>'


def wrap(template, title, main):
    """A page of the site, in the frame of a page of doc-gen4."""
    title = html.escape(title)
    page = re.sub(r"<title>.*?</title>", lambda _: f"<title>{title}</title>", template, count=1)
    page = re.sub(r'(<h2 class="header_filename break_within">).*?</h2>',
                  lambda m: f"{m[1]}{title}</h2>", page, count=1)
    page = page.replace("</head>", '<link rel="stylesheet" href="./site.css"></link></head>', 1)
    page, n = re.subn(r"<main>.*?</main>", lambda _: main, page, count=1, flags=re.S)
    if n != 1:
        sys.exit("doc-gen4's index page has changed: <main> not found")
    return page if page.startswith("<!DOCTYPE") else "<!DOCTYPE html>\n" + page


def main():
    version = re.search(r'^version = "(.*)"', (ROOT / "lakefile.toml").read_text(), re.M)[1]
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--ref", default=f"v{version}", help="tag or commit of the source links")
    parser.add_argument("--out", type=Path, default=HERE / ".lake/site")
    args = parser.parse_args()
    out, work = args.out.resolve(), HERE / ".lake/pages"
    modules = [LIBRARY] + sorted(".".join(p.relative_to(ROOT).with_suffix("").parts)
                                 for p in (ROOT / LIBRARY).rglob("*.lean"))
    run("lake", "build", "apipages", cwd=HERE)
    shutil.rmtree(work, ignore_errors=True)
    work.mkdir(parents=True)
    run("lake", "env", str(HERE / ".lake/build/bin/apipages"), str(work),
        f"{REPOSITORY}/blob/{args.ref}", *modules, cwd=ROOT)
    site = work / "doc"
    template = (site / "index.html").read_text()
    names = Names(site)

    # links to modules without a page here
    external = re.compile(r'(href=")(?:\.{1,2}/)*((?!Kallenberg)[A-Z]\w*(?:/[^"#]*)?\.html)')
    known = {page_of(m) for m in modules}
    for page in site.rglob("*.html"):
        text = page.read_text()
        page.write_text(external.sub(lambda m: m[0] if m[2] in known else m[1] + MATHLIB + m[2], text))

    index = json.loads((ROOT / "docs/result-index.json").read_text())["items"]
    for item in index:
        for row in item["rows"]:
            for d in row["declarations"]:
                if d["module"].split(".")[0] == LIBRARY and d["name"] not in names.link:
                    sys.exit(f"{item['item']}: {d['name']} has no page")
    settings, texts, records = statements.load(index)
    results = results_html(index, names, settings, texts, records, site)
    (site / "index.html").write_text(wrap(template, TITLE, home(index, results, version)))
    (site / "guide.html").write_text(wrap(template, "Guide to the definitions", guide(names)))
    nav = (site / "navbar.html").read_text()
    pages = (f'<h3>Library {version}</h3><div class="nav_link"><a href="./">results</a></div>'
             f'<div class="nav_link"><a href="./guide.html">guide</a></div>'
             f'<div class="nav_link"><a href="{REPOSITORY}">source code</a></div><h3>Modules</h3>')
    nav, n = re.subn(r"<h3>General documentation</h3>.*?<h3>Library</h3>", lambda _: pages, nav,
                     count=1, flags=re.S)
    if n != 1:
        sys.exit("doc-gen4's navigation has changed")
    (site / "navbar.html").write_text(nav)
    for f in ("site.css", "results.js", "formulas.js"):
        shutil.copy(HERE / f, site / f)
    for f in ("tactics.html", "references.html", "references.bib"):
        (site / f).unlink(missing_ok=True)
    shutil.rmtree(site / "src", ignore_errors=True)
    for f in [*site.glob("declarations/declaration-data-*.bmp"), *site.glob("declarations/backrefs-*")]:
        f.unlink()  # work files of doc-gen4, merged in declaration-data.bmp
    (site / ".nojekyll").touch()
    shutil.rmtree(out, ignore_errors=True)
    shutil.copytree(site, out)
    size = sum(f.stat().st_size for f in out.rglob("*") if f.is_file()) / 1e6
    print(f"{len(index)} results, {len(modules)} modules, {size:.0f} MB in {out}")


if __name__ == "__main__":
    main()
