#!/usr/bin/env python3
"""Build the web site of the library: a page for each chapter, the guide, and one page per module.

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
import unicodedata
import urllib.parse
from collections import Counter
from pathlib import Path

import markdown

import statements

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LIBRARY = "Kallenberg"
REPOSITORY = "https://github.com/igor-kortchemski/kallenberg-lean"
SITE = "https://igor-kortchemski.github.io/kallenberg-lean/"
MATHLIB = "https://leanprover-community.github.io/mathlib4_docs/"
TITLE = "Foundations of Modern Probability in Lean"
CHAPTERS = {
    "1": "Sets and functions, measures and integration", "2": "Measure extension and decomposition",
    "3": "Kernels, disintegration, and invariance", "4": "Processes, distributions, and independence",
    "5": "Random sequences, series, and averages", "6": "Gaussian and Poisson convergence",
    "7": "Infinite divisibility and general null arrays", "8": "Conditioning and disintegration",
    "9": "Optional times and martingales", "10": "Predictability and compensation",
    "11": "Markov properties and discrete-time chains", "12": "Random walks and renewal processes",
    "13": "Jump-type chains and branching processes",
    "14": "Gaussian processes and Brownian motion",
    "15": "Poisson and related processes",
    "16": "Independent-increment and Lévy processes",
    "17": "Feller processes and semi-groups",
    "18": "Itô integration and quadratic variation",
    "19": "Continuous martingales and Brownian motion",
    "20": "Semi-martingales and stochastic integration",
    "21": "Malliavin calculus",
    "22": "Skorohod embedding and functional convergence",
    "23": "Convergence in distribution",
    "24": "Large deviations",
    "25": "Stationary processes and ergodic theory",
    "26": "Ergodic properties of Markov processes",
    "27": "Symmetric distributions and predictable maps",
    "28": "Multi-variate arrays and symmetries",
    "29": "Local time, excursions, and additive functionals",
    "30": "Random measures, smoothing and scattering",
    "31": "Palm and Gibbs kernels, local approximation",
    "32": "Stochastic equations and martingale problems",
    "33": "One-dimensional SDEs and diffusions",
    "34": "PDE connections and potential theory",
    "35": "Stochastic differential geometry",
    "A": "Appendices A1 to A7"}
STATUS = {"full": "In full", "part": "In part", "counterexample": "With a counterexample",
          "open": "Not covered"}
RELATION = {"equivalent": "Same statement", "generalization": "More general",
            "special_case": "Special case", "partial": "In part", "counterexample": "Counterexample",
            "unassessed": "Stated only", "none": "Not covered"}
VARIANT = {"modified": "modified statement", "alternative": "other reading"}
KIND = {"line": "Proof", "idea": "Proof idea", "summary": "Proof summary"}
ROUTE = {"same": "Same argument as in the book", "partly": "Partly the same argument as in the book",
         "different": "Different argument from the book", "mathlib": "Direct application of Mathlib",
         "noproof": "The book gives no proof"}
MATHLIB_ROUTE = {"same": ", which argues as in the book", "partly": ", which argues partly as in the book",
                 "different": ", which argues differently from the book",
                 "noproof": "; the book gives no proof"}
REFERENCE = re.compile(r"\[(\d+\.\d+|A\d\.\d+)\]")
NUMBER = re.compile(r"(?<![\d.])(?:A\d|\d{1,2})\.\d{1,2}(?!\.?\d)")
GREEK = {"α": "alpha", "β": "beta", "γ": "gamma", "δ": "delta", "ε": "epsilon", "λ": "lambda", "μ": "mu",
         "ν": "nu", "ξ": "xi", "π": "pi", "σ": "sigma", "τ": "tau", "φ": "phi", "ω": "omega"}


def run(*command, cwd):
    print("+ " + " ".join(command[:4]) + (" …" if len(command) > 4 else ""), flush=True)
    subprocess.run(command, cwd=cwd, check=True)


def page_of(module):
    return module.replace(".", "/") + ".html"


def chapter_of(number):
    return "A" if number.startswith("A") else number.split(".")[0]


def chapter_page(c):
    return "appendices.html" if c == "A" else f"chapter-{c}.html"


def chapter_name(c):
    return "Appendices" if c == "A" else f"Chapter {c}"


def chapter_title(c):
    return CHAPTERS[c] if c == "A" else f"Chapter {c}. {CHAPTERS[c]}"


def reference(number, here=""):
    """A link to a result from the page of chapter `here`; `results.js` shows the statement on the spot."""
    page = "" if chapter_of(number) == here else "./" + chapter_page(chapter_of(number))
    return f'<a class="ref" href="{page}#{number}">{number}</a>'


def slug(text):
    """`text` as a part of an address: `iii` for `(iii)`."""
    text = re.sub("[α-ω]", lambda m: GREEK.get(m[0], m[0]), unicodedata.normalize("NFKD", text).lower())
    return re.sub(r"[^a-z0-9]+", "-", text).strip("-") or "part"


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


def code_of(name):
    return f"<code>{html.escape(name)}</code>"


def remark(text, names, here, numbers):
    """HTML of a remark: names and numbers of results become links."""
    pieces = re.split(r"(`[^`]*`)", html.escape(text))
    return names.linked("".join(
        f"<code>{x[1:-1]}</code>" if x.startswith("`") and len(x) > 1 else
        NUMBER.sub(lambda m: reference(m[0], here) if m[0] in numbers else m[0], x) for x in pieces))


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


def group_head(rows, number="", taken=None):
    """What the declarations of these rows prove, and the parts of the result that they concern.

    With a list `taken` of the addresses of the page, every part gets one: `26.3-iii`.
    """
    relation = RELATION[rows[0]["relationship"]]
    if variant := VARIANT.get(rows[0]["variant"]):
        name = variant.capitalize()
        relation = {"equivalent": f"{name}, proved",
                    "generalization": f"{name}, proved in a more general form"
                    }.get(rows[0]["relationship"], f"{relation} ({variant})")
    parts = []
    for part in [r["part"] for r in rows if r["part"]]:
        place = f"{number}-{slug(part)}"
        if taken is None:
            parts.append(html.escape(part))
            continue
        while place in taken:
            place += "-2"
        taken.append(place)
        parts.append(f'<a class="self" id="{place}" href="#{place}">{html.escape(part)}</a>')
    return (f'<span class="part">{", ".join(parts)}</span> ' if parts else "") + relation


def remarks(rows, names, here, numbers):
    """What the rows say beyond the statement: how it differs from the book, for instance."""
    return "".join(f'<p class="remark">{remark(text, names, here, numbers)}</p>'
                   for text in dict.fromkeys(r["qualification"] for r in rows if r["qualification"]))


def group_html(rows, text, chapter, names, numbers, number, taken):
    """The rows of a result that have the same declarations: one text, the Lean, the remarks.

    The page only names the declarations: `results.js` adds their Lean statements when a reader opens the list.
    """
    decls = rows[0]["declarations"]
    shown = ""
    if text:
        lean = "".join(f'<li data-name="{html.escape(d["name"])}">{link(d["name"], d["module"])}</li>'
                       for d in decls)
        shown = (f'<div class="english">{english(text)}</div>'
                 f'<details class="lean" data-from="lean/{chapter}.json"><summary>Lean</summary><ul>{lean}</ul></details>')
    elif decls:
        shown = "<ul>" + "".join(f"<li>{link(d['name'], d['module'])}</li>" for d in decls) + "</ul>"
    return f"<dt>{group_head(rows, number, taken)}</dt><dd>{shown}{remarks(rows, names, chapter, numbers)}</dd>"


def load_proofs(index, names):
    """The accounts of the proofs by result, once their results, labels and names are checked."""
    proofs = json.loads((ROOT / "docs/proofs.json").read_text())["proofs"]
    numbers, problems = {item["item"] for item in index}, []
    for number, p in proofs.items():
        if number not in numbers:
            problems.append(f"{number}: no such result")
        if p["kind"] not in KIND or p["route"] not in ROUTE or p.get("mathlib_route", "same") not in MATHLIB_ROUTE:
            problems.append(f"{number}: unknown label")
        for step in p["steps"]:
            problems += [f"{number}: {d['name']} has no page" for d in step["lean"]
                         if d["module"].split(".")[0] == LIBRARY and d["name"] not in names.link]
            problems += [f"{number}: no proof of {n} to refer to"
                         for n in REFERENCE.findall(step["text"]) if n not in numbers]
    if problems:
        sys.exit("docs/proofs.json\n  " + "\n  ".join(problems))
    return proofs


def proof_label(proof):
    return ROUTE[proof["route"]] + MATHLIB_ROUTE.get(proof.get("mathlib_route"), "")


def proof_text(proof, chapter):
    """The account of a proof and the Lean of its steps: two texts, and whether the steps have numbers.

    A proof of four steps or more, all with a title, is an outline: each step opens, and holds its own Lean,
    except in the boxes beside the references, where `chapter` is empty. `formulas.js` sets a step when it opens.
    """
    outline = len(proof["steps"]) > 3 and all(step.get("title") for step in proof["steps"])
    def text_html(text):
        return re.sub(r'<a href="#([A\d.]+)">\1</a>', lambda m: reference(m[1], chapter),
                      english(REFERENCE.sub(r"[\1](#\1)", text)))
    body, lean, block, number = "", "", None, 0
    for step in proof["steps"]:
        if step.get("block") != block:
            block = step.get("block")
            body += f"<h4>{html.escape(block)}</h4>"
        title = step.get("title", "").removesuffix(".") if len(proof["steps"]) > 1 else ""
        number += bool(title)
        if outline:
            head = f"{number}. " + text_html(title).removeprefix("<p>").removesuffix("</p>")
            names = "".join(f"<li>{link(d['name'], d['module'])}</li>" for d in step["lean"]) if chapter else ""
            names = names and f'<details class="lean"><summary>Lean</summary><ul>{names}</ul></details>'
            body += (f'<details class="step"><summary>{head}</summary>'
                     f'<div class="text tex2jax_ignore">{text_html(step["text"])}{names}</div></details>')
            continue
        body += text_html(f"**{number}. {title}.** {step['text']}" if title else step["text"])
        head = f"<li value=\"{number}\"><em>{html.escape(title)}.</em> " if title else '<li class="plain">'
        lean += head + ", ".join(link(d["name"], d["module"]) for d in step["lean"]) + "</li>"
    if comparison := proof.get("comparison"):
        body += f'<div class="comparison">{text_html("**Compared with the book.** " + comparison)}</div>'
    if outline:
        body = '<button type="button" class="all_steps">Open all steps</button>' + body
    return f'<div class="english">{body}</div>', lean, number > 0


def proof_html(proof, number, chapter):
    """The account of a proof, closed: its steps, the comparison with the book, the Lean of each step."""
    body, lean, numbered = proof_text(proof, chapter)
    if lean:
        lean = f'<details class="lean"><summary>Lean{", step by step" if numbered else ""}</summary><ol>{lean}</ol></details>'
    return (f'<dt><a class="self" id="{number}-proof" href="#{number}-proof">{KIND[proof["kind"]]}</a></dt>'
            f'<dd><details class="proof"><summary>{proof_label(proof)}</summary>{body}{lean}</details></dd>')


def citations(proofs, order):
    """For each result, those whose proofs cite it, in the order of the book."""
    found = {}
    for number in sorted(proofs, key=order.index):
        for cited in dict.fromkeys(n for step in proofs[number]["steps"] for n in REFERENCE.findall(step["text"])):
            if cited != number:
                found.setdefault(cited, []).append(number)
    return found


def notation(guide):
    """The section of the guide on the notation of Lean, for the lists of Lean statements."""
    found = re.search(r'<h2 id="reading-a-lean-statement">.*?</h2>(.*?)<h2 ', guide, re.S)
    if not found:
        sys.exit("docs/ENCODINGS.md has no section on the notation of Lean")
    return ('<details class="notation"><summary>Reading this notation</summary>' + found[1].strip()
            + '<p>See also <a href="./guide.html">how the mathematics is written</a>.</p></details>')


def write_lean(items, texts, records, note, site):
    """The Lean statements shown under the English texts, one file for each chapter: `lean/7.json`.

    Its entry `notation`, which is not a name in Lean, is the help shown above them.
    """
    chapters = {}
    for item in items:
        found = chapters.setdefault(chapter_of(item["item"]), {})
        for rows in statements.groups(item):
            if texts.get(statements.label(item, rows)):
                found.update({d["name"]: lean_html(d, records[d["name"]], site)
                              for d in rows[0]["declarations"] if d["name"] not in found})
    (site / "lean").mkdir()
    for c, found in chapters.items():
        found["notation"] = note
        (site / f"lean/{c}.json").write_text(json.dumps(found, ensure_ascii=False, separators=(",", ":")))


def closure(names, glossary):
    """These notions, then those that their definitions use."""
    out = list(names)
    for name in out:
        out += [x for x in glossary[name]["uses"] if x not in out]
    return out


def anchor(notion):
    return re.sub(r"[^a-z0-9]+", "-", unicodedata.normalize("NFKD", notion).lower()).strip("-")


def notions_html(names, glossary):
    """The notions of a result, closed: `results.js` adds their definitions when a reader opens the list."""
    lines = "".join(f'<li data-name="{html.escape(n)}"><a href="./glossary.html#{anchor(n)}">{html.escape(n)}</a></li>'
                    for n in closure(names, glossary))
    return (f'<dt>Notions</dt><dd><details class="notions" data-from="glossary.json"><summary>'
            f'{html.escape(", ".join(names))}</summary><ul>{lines}</ul></details></dd>')


def write_glossary(glossary, names, template, version, site):
    """The page of the glossary, and the file from which `results.js` takes the definitions."""
    order = sorted(glossary, key=lambda n: anchor(n))
    if len({anchor(n) for n in order}) < len(order):
        sys.exit("docs/glossary.json: two notions have the same anchor")
    texts = {n: f'<div class="english">{english(glossary[n]["text"])}</div>' for n in order}
    (site / "glossary.json").write_text(json.dumps(texts, ensure_ascii=False, separators=(",", ":")))
    entries = "".join(
        f'<article class="result notion" id="{anchor(n)}"><h3><a class="self" href="#{anchor(n)}">{html.escape(n)}</a></h3>{texts[n]}'
        f'<p class="remark">In Lean: {", ".join(names.linked(code_of(d)) for d in glossary[n]["lean"])}'
        + (". Uses: " + ", ".join(f'<a href="#{anchor(x)}">{html.escape(x)}</a>' for x in glossary[n]["uses"])
           if glossary[n]["uses"] else "") + "</p></article>" for n in order)
    letters = dict.fromkeys(anchor(n)[0].upper() for n in order)
    first = {x: next(anchor(n) for n in order if anchor(n)[0].upper() == x) for x in letters}
    bar = " ".join(f'<a href="#{first[x]}">{x}</a>' for x in letters)
    main = f"""<main class="site"><a id="top"></a><h1>Glossary</h1>
<p>The notions that the statements of Chapters 14 to 35 use without explaining them. These definitions were
written from the definitions of the library, not from the book. Those of Chapters 1 to 13 are explained in
the statements themselves, and the <a href="./guide.html">guide</a> says how the library is organized.</p>
<p class="letters">{bar}</p>
{entries}</main>"""
    (site / "glossary.html").write_text(wrap(template, "Glossary", main, menu(version)))


def definitions(item, records):
    """The definitions of the library used in the Lean statements of a result, for the search."""
    return sorted({d["name"].split(".")[-1] for row in item["rows"] for x in row["declarations"]
                   for d in records.get(x["name"], {"definitions": []})["definitions"] if not d["internal"]})


def title_html(item, href, css):
    """The line that names a result, with its topic and what is covered."""
    return (f'<h3><a class="{css}" href="{href}">{item["kind"].capitalize()} {item["item"]}</a> '
            f'<span class="topic">{html.escape(item["topic"])}</span> '
            f'<span class="status {item["status"]}">{STATUS[item["status"]]}</span></h3>')


def report(item, version):
    """A link to a report on GitHub, already filled with the place of the result. GitHub sends it only when the reader does."""
    name = f'{item["kind"].capitalize()} {item["item"]}'
    body = f"""**Result:** {name}, version {version}
{SITE}{chapter_page(chapter_of(item["item"]))}#{item["item"]}

**Where is the error?** (the English statement, the account of the proof, the Lean statement, or something else)


**What is wrong, and what should it say?**


*This report is public. Please do not copy passages of the book here.*
"""
    query = urllib.parse.urlencode({"title": f"{name}: error in ", "body": body}, quote_via=urllib.parse.quote)
    return (f'<p class="report"><a href="{html.escape(f"{REPOSITORY}/issues/new?{query}")}" target="_blank" rel="noopener" '
            f'aria-label="Report an error in {name} on GitHub">Report an error on GitHub</a></p>')


def result_html(item, c, names, settings, texts, proofs, used, glossary, numbers, cited, taken, version):
    """The entry of a result on the page of its chapter."""
    number = item["item"]
    out = [f'<article class="result" id="{number}">{title_html(item, "#" + number, "self")}']
    if number in settings:
        out.append(f'<div class="english setting">{english(settings[number])}</div>')
    out.append("<dl>")
    for rows in statements.groups(item):
        out.append(group_html(rows, texts.get(statements.label(item, rows)), c, names, numbers - {number},
                              number, taken))
    if number in used:
        out.append(notions_html(used[number], glossary))
    if number in proofs:
        out.append(proof_html(proofs[number], number, c))
    if number in cited:
        proof = "proof" if len(cited[number]) == 1 else "proofs"
        out.append(f'<dt>Cited in</dt><dd class="cited">the {proof} of {", ".join(reference(n, c) for n in cited[number])}</dd>')
    return "".join(out + ["</dl>", report(item, version), "</article>"])


def preview_html(item, settings, texts, proofs, names, numbers):
    """A result as `results.js` shows it beside a reference: its statements, and its proof on demand."""
    number = item["item"]
    out = [title_html(item, f"./{chapter_page(chapter_of(number))}#{number}", "self")]
    if number in settings:
        out.append(f'<div class="english setting">{english(settings[number])}</div>')
    out.append("<dl>")
    for rows in statements.groups(item):
        text = texts.get(statements.label(item, rows))
        shown = f'<div class="english">{english(text)}</div>' if text else ""
        out.append(f"<dt>{group_head(rows)}</dt><dd>{shown}{remarks(rows, names, '', numbers - {number})}</dd>")
    if number in proofs:
        out.append(f'<dt>{KIND[proofs[number]["kind"]]}</dt><dd><details class="proof" data-name="{number}" '
                   f'data-from="proofs/{chapter_of(number)}.json"><summary>{proof_label(proofs[number])}</summary></details></dd>')
    return "".join(out + ["</dl>"])


def write_previews(items, settings, texts, proofs, names, site):
    """What the boxes beside the references show, one file for each chapter: `previews/7.json`, `proofs/7.json`."""
    numbers = {item["item"] for item in items}
    for folder, draw in (("previews", lambda item: preview_html(item, settings, texts, proofs, names, numbers)),
                         ("proofs", lambda item: proof_text(proofs[item["item"]], "")[0] if item["item"] in proofs else None)):
        chapters = {}
        for item in items:
            if text := draw(item):
                chapters.setdefault(chapter_of(item["item"]), {})[item["item"]] = text
        (site / folder).mkdir()
        for c, found in chapters.items():
            (site / f"{folder}/{c}.json").write_text(json.dumps(found, ensure_ascii=False, separators=(",", ":")))


def plain(text):
    """`text` as the search compares it; `plain` of `search.js` must do the same to what a reader types."""
    text = unicodedata.normalize("NFKD", text).lower()
    text = re.sub("[\u0300-\u036f]", "", text)
    text = re.sub("[α-ω]", lambda m: GREEK.get(m[0], m[0]), text)
    text = re.sub(r"[-\u2010\u2011'’$\\^_]", "", text)
    return re.sub(r"[\s,;:()\[\]{}\u2013\u2014]+", " ", text).strip()


def tex_words(text):
    """A text with formulas, for the search: `L^{p}` and `$L^p$` as `Lp`, no command."""
    text = re.sub(r"([_^])\{(\w+)\}", r"\1\2", re.sub(r"\\[a-zA-Z]+", " ", text))
    return re.sub(r"[\\{}&]", " ", text)


def usual_names(numbers):
    """The usual names of the results that their titles do not give, and the variants of authors' names, for the search."""
    data = json.loads((ROOT / "docs/usual-names.json").read_text())
    if unknown := data["names"].keys() - numbers:
        sys.exit(f"docs/usual-names.json: no such results: {sorted(unknown)}")
    return data["names"], [[plain(x), plain(name)] for name, found in data["spellings"].items() for x in found]


def write_search(items, settings, texts, records, used, glossary, names, site):
    """What `search.js` looks through: results and notions in `search.json`, Lean names by page in `names.json`."""
    results = []
    also, spellings = usual_names({item["item"] for item in items})
    for item in items:
        number, words, lean = item["item"], [settings.get(item["item"], "")], definitions(item, records)
        for rows in statements.groups(item):
            words.append(texts.get(statements.label(item, rows), ""))
            words += [r["qualification"] or "" for r in rows]
            lean += [d["name"] for d in rows[0]["declarations"]]
        words = tex_words(" ".join(words + used.get(number, [])))
        results.append([number, item["kind"].capitalize(), item["topic"], item["status"],
                        chapter_page(chapter_of(number)), plain(item["topic"]), plain(words),
                        plain(" ".join(dict.fromkeys(lean))), ", ".join(also.get(number, []))])
    notions = [[re.sub(r"[$\\]|mathcal|mathbb", "", n), anchor(n), plain(tex_words(n))]
               for n in sorted(glossary, key=anchor)]
    data = {"labels": STATUS, "spellings": spellings, "notions": notions, "results": results}
    (site / "search.json").write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":")))
    pages = {}
    for name, address in names.link.items():
        page, _, place = address.partition("#")
        if place == html.escape(name) or place == name:
            pages.setdefault(page.removeprefix("./"), []).append(name)
    (site / "names.json").write_text(json.dumps(pages, ensure_ascii=False, separators=(",", ":")))


def counts(items):
    """How many of these results are covered, in words."""
    count = Counter(item["status"] for item in items)
    words = {"full": "in full", "part": "in part", "counterexample": "with a counterexample", "open": "not covered"}
    said = [f"{count[k]} {words[k]}" for k in STATUS if count[k]]
    return ", ".join(said[:-1]) + " and " + said[-1] if len(said) > 1 else "all " + words[next(iter(count))]


def chapter_html(c, items, entries):
    """The page of a chapter."""
    order = list(CHAPTERS)
    i = order.index(c)
    before = f'<a rel="prev" href="./{chapter_page(order[i - 1])}">‹ {chapter_name(order[i - 1])}</a>' if i else "<span></span>"
    after = (f'<a rel="next" href="./{chapter_page(order[i + 1])}">{chapter_name(order[i + 1])} ›</a>'
             if i + 1 < len(order) else "<span></span>")
    turn = f'<p class="turn">{before} <a href="./">All chapters</a> {after}</p>'
    return f"""<main class="site"><a id="top"></a>{turn}
<h1 id="chapter-{c}">{chapter_title(c)}</h1>
<p class="aside">{len(items)} numbered results: {counts(items)}
(<a href="./about.html#coverage">what this means</a>).
<button type="button" id="all_proofs" aria-pressed="false">Open all proofs</button></p>
{entries}
{turn}</main>"""


COLOURS = """<div id="settings" hidden="hidden"><h3>Color scheme</h3><form id="color-theme-switcher">""" + "".join(
    f'<label for="color-theme-{x}"><input type="radio" name="color_theme" id="color-theme-{x}" value="{x}" '
    f'autocomplete="off"></input>{x}</label>' for x in ("dark", "system", "light")) + "</form></div>"


def menu(version, c=None, items=()):
    """The menu at the side of a page: the results of its chapter, or else the chapters."""
    if c:
        head = chapter_name(c)
        lines = "".join(f'<li><a href="#{i["item"]}" class="{i["status"]}"><span>{i["item"]}</span> {html.escape(i["topic"])}</a></li>'
                        for i in items)
        first = '<p class="up"><a href="./">All chapters</a></p>'
    else:
        head, first = "Chapters", ""
        lines = "".join(f'<li><a href="./{chapter_page(x)}"><span>{x}</span> {title}</a></li>' for x, title in CHAPTERS.items())
    return f"""<nav class="nav menu" id="menu" aria-label="{head}"><div class="top"><h3>{head}</h3><button type="button" id="menu_hide">‹ Hide</button></div>{first}<ol>{lines}</ol>
<h3>Library {version}</h3><ul><li><a href="./about.html">About these texts</a></li>
<li><a href="./guide.html">How the mathematics is written</a></li><li><a href="./glossary.html">Glossary</a></li>
<li><a href="./{LIBRARY}.html">Lean modules</a></li><li><a href="{REPOSITORY}">Source code</a></li></ul>
{COLOURS}</nav>"""


def about_proofs(proofs):
    """What the site says of the accounts of the proofs, and for which chapters there are some."""
    chapters = [c for c in CHAPTERS if any(n.startswith(c + ".") or n[0] == c for n in proofs)]
    numbers = [int(c) for c in chapters if c != "A"]
    if not chapters:
        return ""
    runs = []
    for n in numbers:
        if runs and n == runs[-1][-1] + 1:
            runs[-1].append(n)
        else:
            runs.append([n])
    parts = [str(n) for run in runs for n in (run if len(run) < 3 else [f"{run[0]} to {run[-1]}"])]
    named = f"Chapter{'s' if len(numbers) > 1 else ''} " + (
        ", ".join(parts[:-1]) + " and " + parts[-1] if len(parts) > 1 else parts[0])
    named += " and of the appendices" if "A" in chapters else ""
    return f"""<p>For the covered results of {named}, the line <em>Proof</em> says how the Lean proof compares with the
proof in the book, and opens an account of the Lean proof in English. A <em>proof idea</em> gives the
argument only; a <em>proof summary</em> gives the steps, without the routine details. A longer account opens
as the list of its steps, each of which opens in turn, with its Lean. When the proof is
a theorem of Mathlib, the account also says how Mathlib proves it, unless a sentence is enough. The models
that wrote these accounts did not have the book; other models checked them against the Lean. Lean verifies
the proofs, not these texts, which may contain errors.</p>
"""


def home(items, version):
    covered = sum(x["status"] != "open" for x in items)
    every = covered == len(items)
    chapters = "".join(
        f'<li><a href="./{chapter_page(c)}">{title if c == "A" else f"{c}. {title}"}</a> <span class="count">'
        f'{"" if every else str(sum(x["status"] != "open" for x in found)) + " of "}{len(found)}</span></li>'
        for c, title in CHAPTERS.items() for found in [[x for x in items if chapter_of(x["item"]) == c]])
    return f"""<main class="site home"><a id="top"></a>
<h1>{TITLE}</h1>
<p>A <a href="https://lean-lang.org">Lean</a> library that follows the numbered results of Chapters 1
to 35 of O. Kallenberg, <cite>Foundations of Modern Probability</cite> (third edition,
Springer, 2021), and of its appendices A1 to A7. Each result that it covers has its statement in English,
an account of the proof, and the Lean. The numbers, their order and the chapter titles are those of the
book, but its text is not reproduced: the English texts were written from the Lean, then compared with the
book.</p>
<form id="search_form" role="search" action="./search.html"><input type="search" name="q" autocomplete="off"
placeholder="7.5, Skorohod, coupling…" aria-label="Find a result, a notion or a Lean name">
<button id="search_button">Search</button></form>
<p class="aside">For {"each" if every else covered} of the {len(items)} numbered results, the library has a proof, a partial
proof or a <a href="./about.html#coverage">counterexample</a>. Beside each chapter: how many {"it has" if every else "of its own"}.</p>
<ul class="chapters">{chapters}</ul>
<p>The English texts are by AI models and may contain errors:
see <a href="./about.html">about these texts</a>. The <a href="./glossary.html">glossary</a> defines the notions that
several statements share. Before reading a Lean statement, see <a href="./guide.html">how the mathematics is
written</a>. The <a href="{REPOSITORY}">repository</a> says how to install the library and how to check it, and every
<a href="./{LIBRARY}.html">Lean module</a> has a page. Version {version}.</p>
<p class="aside">This is an independent project, not affiliated with the author or the publisher of the
book.</p>{COLOURS}</main>"""


# The addresses of the time when the home page held every result: `./#7.5`, `./#chapter-7`.
OLD_ADDRESSES = """<script>(function () {
  function move() {
    var place = window.location.hash.slice(1), page = "";
    var chapter = /^(?:chapter-)?(\\d+)(?:\\.\\d+)?$/.exec(place);
    if (chapter && (place.indexOf(".") > 0 || place.indexOf("chapter-") === 0)) page = "chapter-" + chapter[1] + ".html";
    else if (/^A\\d\\.\\d+$/.test(place) || place === "chapter-A") page = "appendices.html";
    else if (place === "coverage") page = "about.html";
    if (page) window.location.replace("./" + page + "#" + place);
  }
  move();
  window.addEventListener("hashchange", move);
})();</script>"""


def about(items, proofs):
    count = Counter(item["status"] for item in items)
    return f"""<main class="site"><a id="top"></a><h1>About these texts</h1>
<h2>The book and these pages</h2>
<p>The library formalizes results of the book. Their numbers, their order and the chapter titles are those of
its third edition; the short descriptions of the results are those of this project. The text of the book is
not reproduced. AI models wrote the English texts from the Lean: the statements from the Lean statements, the
accounts of the proofs from the Lean proofs. Other AI models then compared them with the book, to find where
their meaning differs, and the texts were corrected. The remarks on the differences from the book, and the
sentences that compare the two proofs, describe the book in the words of this project. These pages are meant
to be read beside the book and do not replace it.</p>
<h2>Statements</h2>
<p>Under each statement in English, <em>Lean</em> opens the Lean statement. From Chapter 14 on,
<em>Notions</em> opens the definitions of the notions used, also collected in a <a href="./glossary.html">glossary</a>. A row without an English text has no declaration: that form of the result is not covered. Some
Lean statements only ask a random element to be almost surely equal to a measurable map: the English
texts usually do not mention it.</p>
<h2>Proofs</h2>
{about_proofs(proofs)}<h2 id="coverage">What is covered</h2>
<p>Of the {count.total()} numbered results of these chapters and of the appendices, {count["full"]} are covered in full,
{count["part"]} in part{f""", {count["counterexample"]} have a counterexample, and {count["open"]} are not covered""" if count["open"] else f""", and {count["counterexample"]} have a counterexample"""}; the
<a href="{REPOSITORY}#what-is-covered">README</a> gives the numbers by chapter, and the <a href="./search.html">search
page</a> lists the results by coverage.</p>
<p><strong>In full</strong>: every part is proved, as stated or more generally. <strong>In part</strong>:
some part is missing, or proved in a special case or a modified form. <strong>With a
counterexample</strong>: some part, in the reading that the entry describes, has a counterexample in
Lean. It concerns that reading only, and is not a claim about what the author meant (see
<a href="./guide.html#two-readings-of-a-statement">two readings of a statement</a>).</p>
<h2 id="errors">Errors</h2>
<p>Reports of errors are welcome. The link under each result opens one on GitHub, with the number of the
result already written; it needs a GitHub account, and everyone can read the reports.</p></main>"""


def search_page(items):
    found = {item["status"] for item in items}
    options = "".join(f'<option value="{k}">{v}</option>' for k, v in STATUS.items() if k in found)
    return f"""<main class="site"><a id="top"></a><h1>Search</h1>
<form id="search_form" role="search" action="./search.html"><input type="search" name="q" autocomplete="off"
placeholder="7.5, Skorohod, coupling…" aria-label="Number, title, words of a statement, or Lean name">
<label>Coverage <select name="coverage"><option value="">All</option>{options}</select></label></form>
<p class="aside">A choice of coverage lists the results only, without the notions and the Lean names.</p>
<p class="aside" id="search_count" aria-live="polite"></p>
<div id="search_results"></div></main>"""


def guide(names):
    text = (ROOT / "docs/ENCODINGS.md").read_text()
    body = markdown.markdown(text.replace(" [kallenberg2021]", ""), extensions=["toc", "sane_lists"])
    return f'<main class="site"><a id="top"></a>{names.linked(body)}</main>'


def wrap(template, title, main, side="", short=None, head="", formulas=True):
    """A page of the site, with the frame of doc-gen4: its colours and, unless it is the home page, a header and a menu."""
    title, short = html.escape(title), html.escape(title if short is None else short)
    page = re.sub(r"<title>.*?</title>", lambda _: f"<title>{title}</title>", template, count=1)
    # not the data of doc-gen4's own search, nor the scripts of the pages of modules
    page = re.sub(r'<link rel="prefetch"[^>]*></link>|<script[^>]*polyfill[^>]*></script>|<script type="module" src="[^"]*'
                  r'(?:jump-src|expand-nav|how-about|instances|importedBy)\.js"></script>', "", page)
    if not formulas:  # formulas.js loads MathJax when a box or a list needs it
        page = re.sub(r'<script[^>]*tex-mml-chtml\.js"></script>', "", page)
    page = page.replace("</head>", f"""{head}<script>(function () {{
  var theme = localStorage.getItem("theme");
  if (theme === "dark" || theme === "light") document.documentElement.setAttribute("data-theme", theme);
  if (localStorage.getItem("kallenberg-menu") === "hidden") document.documentElement.setAttribute("data-menu", "hidden");
}})();</script><script type="module" src="./color-scheme.js"></script><link rel="stylesheet" href="./site.css"></link></head>""", 1)
    search = "" if 'id="search_form"' in main else """<form id="search_form" role="search" action="./search.html"><input type="search"
name="q" autocomplete="off" placeholder="7.5, Skorohod, coupling…" aria-label="Find a result, a notion or a Lean name"></form>"""
    header = f"""<header><div class="where"><button type="button" id="menu_button" aria-expanded="false" aria-controls="menu">≡ Contents</button>
<a href="./">All chapters</a></div><p class="title"><span class="page">{short}</span><span class="here"></span></p>{search}</header>""" if side else ""
    # results.js and formulas.js come before MathJax, which is deferred: formulas.js says which formulas wait
    body = f"""<body{' class="with-menu"' if side else ""}><input id="nav_toggle" type="checkbox" autocomplete="off" tabindex="-1" aria-hidden="true"></input>{header}{main}{side}{'<div id="shade"></div>' if side else ""}<script
src="./results.js"></script><script src="./formulas.js"></script></body>"""
    page, n = re.subn(r"<body>.*</body>", lambda _: body, page, count=1, flags=re.S)
    if n != 1 or "mathjax-config.js" not in page or "search.js" not in page:
        sys.exit("doc-gen4's index page has changed")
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
    names = Names(site)

    # links to modules without a page here
    external = re.compile(r'(href=")(?:\.{1,2}/)*((?!Kallenberg)[A-Z]\w*(?:/[^"#]*)?\.html)')
    known = {page_of(m) for m in modules}
    for page in site.rglob("*.html"):
        text = page.read_text()
        root = re.search(r'SITE_ROOT="([^"]*)"', text)
        text = text.replace("<span>Documentation</span>", f'<span><a href="{root[1] if root else "./"}">All chapters</a></span>')
        page.write_text(external.sub(lambda m: m[0] if m[2] in known else m[1] + MATHLIB + m[2], text))
    template = (site / "index.html").read_text()

    index = json.loads((ROOT / "docs/result-index.json").read_text())["items"]
    for item in index:
        for row in item["rows"]:
            for d in row["declarations"]:
                if d["module"].split(".")[0] == LIBRARY and d["name"] not in names.link:
                    sys.exit(f"{item['item']}: {d['name']} has no page")
    settings, texts, records, used, glossary = statements.load(index)
    proofs = load_proofs(index, names)
    numbers = {item["item"] for item in index}
    if extra := {chapter_of(n) for n in numbers} ^ set(CHAPTERS):
        sys.exit(f"the chapters of the index and those of make_site.py differ: {extra}")
    cited = citations(proofs, [item["item"] for item in index])
    for c in CHAPTERS:
        items, taken = [item for item in index if chapter_of(item["item"]) == c], []
        entries = "\n".join(result_html(item, c, names, settings, texts, proofs, used, glossary, numbers, cited, taken,
                                        version) for item in items)
        (site / chapter_page(c)).write_text(wrap(template, f"{chapter_title(c)} – {TITLE}", chapter_html(c, items, entries),
                                                 menu(version, c, items), short=chapter_name(c)))
    write_lean(index, texts, records, notation(guide(names)), site)
    write_previews(index, settings, texts, proofs, names, site)
    write_search(index, settings, texts, records, used, glossary, names, site)
    write_glossary(glossary, names, template, version, site)
    (site / "index.html").write_text(wrap(template, TITLE, home(index, version), head=OLD_ADDRESSES, formulas=False))
    for file, title, text in (("about", "About these texts", about(index, proofs)), ("search", "Search", search_page(index)),
                              ("guide", "Guide to the definitions", guide(names))):
        (site / f"{file}.html").write_text(wrap(template, title, text, menu(version), formulas=False))
    nav = (site / "navbar.html").read_text()
    pages = (f'<h3>Library {version}</h3><div class="nav_link"><a href="./">chapters</a></div>'
             f'<div class="nav_link"><a href="./guide.html">guide</a></div>'
             f'<div class="nav_link"><a href="./glossary.html">glossary</a></div>'
             f'<div class="nav_link"><a href="{REPOSITORY}">source code</a></div><h3>Modules</h3>')
    nav, n = re.subn(r"<h3>General documentation</h3>.*?<h3>Library</h3>", lambda _: pages, nav,
                     count=1, flags=re.S)
    if n != 1:
        sys.exit("doc-gen4's navigation has changed")
    (site / "navbar.html").write_text(nav)
    for f in ("site.css", "results.js", "formulas.js", "search.js"):
        shutil.copy(HERE / f, site / f)
    with (site / "style.css").open("a") as style:
        style.write((HERE / "search.css").read_text())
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
