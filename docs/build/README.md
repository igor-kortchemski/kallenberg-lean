# The web site

This separate Lake project builds the site of the library: a page for each chapter, with the results of
the [index](../RESULT_INDEX.md) in the order of the book, the [guide](../ENCODINGS.md), and one page for each module, written by
[doc-gen4](https://github.com/leanprover/doc-gen4) (tag `v4.35.0`, matching `lean-toolchain`).

From the root of the repository, after `lake build`, with the Python package `markdown`:

```sh
python3 docs/build/make_site.py
```

The first run downloads and compiles doc-gen4, which takes several minutes. The site is written to
`docs/build/.lake/site`; to read it, serve that folder, for instance with
`python3 -m http.server -d docs/build/.lake/site`. The source links name the tag of the version in
`lakefile.toml`; `--ref` gives another tag or a commit.

The statements in English are in [`statements.json`](../statements.json). Each one was written from the
Lean statements of an entry of the index, and records their fingerprint. The build stops when a Lean
statement, or a definition that it uses, has changed since: the text is then compared with the Lean
again. `python3 docs/build/statements.py` makes this check alone.

The notions that several statements share are explained once, in [`glossary.json`](../glossary.json), with
the definitions of the library behind each of them and their fingerprint, checked in the same way. The
site has a page for them, and each statement gives those that it uses.

The Lean statements are written to `lean/`, one file for each chapter, and a page loads them when a
reader opens one: so the site must be served, not opened as files. The same goes for `previews/` and
`proofs/`, shown beside a reference to a result, and for `search.json` and `names.json`, which the search
box reads.

The usual names of theorems that their titles do not give, and the variants of authors' names, are in
[`usual-names.json`](../usual-names.json). Only the search uses them.

The scripts of the pages are `results.js` (lists, menu, boxes beside the references), `search.js` and
`formulas.js` (MathJax). They are plain JavaScript, without a build step. `search.css` is added to
doc-gen4's `style.css`, for the pages of modules, which do not load `site.css`.

The accounts of the proofs are in [`proofs.json`](../proofs.json). Each one
was written from the Lean proof, says how it compares with the proof in the book, and names the
declarations behind each step. The build checks that these names exist, not that the texts still
describe the proofs: after a change in a proof, its account must be read again.

Only the modules of this library have pages. Links to Mathlib and to Lean go to the
[Mathlib documentation](https://leanprover-community.github.io/mathlib4_docs/), which follows the
latest Mathlib: a few of them may miss a declaration that has been renamed since the version used here.
