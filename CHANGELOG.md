# Changelog

## Web site (25 December 2026)

No change in the library.

- The web site gives a statement in English for every entry of the result index that has a
  declaration. These texts were written from the Lean statements, and are not quotations from the
  book ([`docs/statements.json`](docs/statements.json)).

## 0.1.0 (25 December 2026)

First version, for Lean `v4.35.0` and Mathlib `v4.35.0`.

- Chapters 1 to 9 of [kallenberg2021] and Appendices A1 to A4 as far as they need them, with the
  differences recorded in the [result index](docs/RESULT_INDEX.md).
- [Guide to the definitions and conventions](docs/ENCODINGS.md).
- Web site with the result index and the documentation of every module, built by
  `docs/build/make_site.py`.
- `scripts/check.py`: build of every module, examples, audit of axioms, and check of the index.
