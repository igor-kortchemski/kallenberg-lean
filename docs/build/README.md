# The web site

This separate Lake project builds the site of the library: the [result index](../RESULT_INDEX.md) in
the order of the book, the [guide](../ENCODINGS.md), and one page for each module, written by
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

Only the modules of this library have pages. Links to Mathlib and to Lean go to the
[Mathlib documentation](https://leanprover-community.github.io/mathlib4_docs/), which follows the
latest Mathlib: a few of them may miss a declaration that has been renamed since the version used here.
