# Foundations of Modern Probability in Lean: Chapters 1 to 9

A Lean 4 library, built on [Mathlib](https://github.com/leanprover-community/mathlib4), that follows
the numbered results of O. Kallenberg, *Foundations of Modern Probability* (third edition, Springer,
2021): measure theory and kernels, random series and averages, the central limit theorem and null
arrays, infinitely divisible laws, conditioning, and martingales in discrete and continuous time.

This is an independent project. It is not affiliated with the author or the publisher of the book,
and it does not reproduce the book's text: the book is needed to read the library beside it.

- [Web site](https://igor-kortchemski.github.io/kallenberg-lean/): the results in the order of the
  book, each with a statement in English written from the Lean statement, and linked to the
  documentation of every declaration.
- [Result index](docs/RESULT_INDEX.md): for each numbered result, the Lean theorems, what they cover
  and how they differ from the book.
- [How the mathematics is written in Lean](docs/ENCODINGS.md): the definitions and conventions to
  know before reading a statement.

Every theorem of the library is proved, from Lean's three standard axioms only. Whether a Lean
statement says what the book says is a separate question: see [Verification and
review](#verification-and-review).

## Five results

| Result | Theorem |
| --- | --- |
| Locally finite measures split into a diffuse part and atoms, measurably in the measure (2.19) | [`Kallenberg.exists_measurable_atomicDecomposition`](Kallenberg/Measure/LocallyFinite.lean) |
| Skorohod–Dudley coupling: convergence in distribution becomes almost sure (5.31) | [`Kallenberg.skorohodDudley`](Kallenberg/LimitTheorems/StrongLaws.lean) |
| Infinitely divisible laws on `ℝ^d` are the laws given by a characteristic triple `(a, b, ν)` (7.5) | [`Kallenberg.isInfinitelyDivisible_iff_exists_hasCharacteristics`](Kallenberg/InfinitelyDivisible/LevyKhinchin.lean) |
| Transfer: a random element `η` with a given joint law with `ξ` can be built on an extension of the space (8.17) | [`Kallenberg.exists_extension_transfer`](Kallenberg/Conditioning/Disintegration.lean) |
| Optional sampling for right-continuous submartingales at bounded times, and the uniform integrability that extends it to all times (9.30) | [`Kallenberg.submartingale_stoppedValue_min_le_condExp`](Kallenberg/Martingale/ContinuousTime.lean), [`Kallenberg.submartingale_uniformIntegrable_posPart_tfae`](Kallenberg/Martingale/ContinuousTime.lean) |

## Use the library

Add to the `lakefile.toml` of a project on Lean `v4.35.0` and Mathlib `v4.35.0`:

```toml
[[require]]
name = "kallenberg"
git = "https://github.com/igor-kortchemski/kallenberg-lean"
rev = "v0.1.0"
```

then run `lake update kallenberg` and `lake exe cache get`. For example, a submartingale stopped at
a bounded optional time has a larger mean than at time `0`; the proof is in
[`KallenbergTest/Examples.lean`](KallenbergTest/Examples.lean):

```lean
module

import Kallenberg

open MeasureTheory
open scoped NNReal

example {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {X : ℝ≥0 → Ω → ℝ} (hX : Submartingale X 𝓕 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (hb : IsAEBoundedTime P τ) :
    ∫ ω, X 0 ω ∂P ≤ ∫ ω, stoppedValue X τ ω ∂P := …
```

`import Kallenberg` loads the library except infinitely divisible laws (Chapter 7), which are
imported by name with `import Kallenberg.InfinitelyDivisible`. Smaller imports, one for each theme,
are `Kallenberg.Measure`, `Kallenberg.Kernel`, `Kallenberg.Invariance`, `Kallenberg.Process`,
`Kallenberg.LimitTheorems`, `Kallenberg.Conditioning`, `Kallenberg.Martingale`,
`Kallenberg.Appendix` and `Kallenberg.Counterexamples`; `Kallenberg.All` loads everything.

## What is covered

<!-- coverage -->
| Chapter | Numbered results | In full | In part | With a counterexample | Not covered |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1. Sets and functions, measures and integration | 39 | 36 | 0 | 3 | 0 |
| 2. Measure extension and decomposition | 29 | 26 | 3 | 0 | 0 |
| 3. Kernels, disintegration, and invariance | 19 | 9 | 8 | 2 | 0 |
| 4. Processes, distributions, and independence | 26 | 25 | 0 | 1 | 0 |
| 5. Random sequences, series, and averages | 33 | 29 | 3 | 1 | 0 |
| 6. Gaussian and Poisson convergence | 23 | 20 | 1 | 2 | 0 |
| 7. Infinite divisibility and general null arrays | 16 | 16 | 0 | 0 | 0 |
| 8. Conditioning and disintegration | 25 | 24 | 0 | 1 | 0 |
| 9. Optional times and martingales | 33 | 31 | 2 | 0 | 0 |
| **Chapters 1 to 9** | **243** | **216** | **17** | **10** | **0** |
| Appendices A1 to A4 | 27 | 18 | 6 | 3 | 0 |
<!-- /coverage -->

- **In full**: every part has a proof, of the same statement or of a more general one.
- **In part**: some part is missing, or proved only in a special case or a modified form.
- **With a counterexample**: some part, in the reading described in the index, has a counterexample in
  Lean; for most of these results a modified statement is proved. A reading that a convention of the
  book excludes is not counted here, only mentioned in a remark.

The counts follow the result index, where each remark says what is missing or different. Appendices
A1 to A4 are covered as far as the chapters need them, and A5 to A7 are not part of this version.
The exercises of the book are not formalized, and most of its unnumbered remarks are not either.
Chapters 10 to 35 are not part of this version.

A counterexample shows that one precise Lean proposition fails. It is not a claim that the book is
wrong: a standing convention or the context may exclude that reading. The
[guide](docs/ENCODINGS.md#two-readings-of-a-statement) explains how such results are presented.

## Verification and review

**The proofs.** After cloning the repository, with [Lean
installed](https://leanprover-community.github.io/get_started.html):

```sh
lake exe cache get
python3 scripts/check.py
```

This scans the sources for unfinished proofs, added axioms and native evaluation, builds every
module with warnings treated as errors, compiles the examples, checks that every declaration depends
only on `propext`, `Classical.choice` and `Quot.sound`, and checks that the declarations named in
the result index exist.

**The statements.** The library was developed under the mathematical direction of Igor Kortchemski.
AI agents wrote most of the Lean code and of the documentation, and other AI agents checked the
statements against the book. That check is not a guarantee, and reports of a statement that does not
say what it should are the most useful contribution. The proofs are checked by Lean's kernel; no one
has reviewed them line by line.

## Stability

Version 0.x: names and statements may change between versions, and each change is listed in the
[changelog](CHANGELOG.md). Modules under `Kallenberg/Internal` hold auxiliary results and carry no
promise at all: use the theorems of the other modules. Each version is tested with the versions of
Lean and Mathlib given in `lean-toolchain` and `lakefile.toml`.

Results of general use are meant to go to Mathlib when they fit; those already there are used from
Mathlib, and the index names them.

## Citation and license

Cite the book for the mathematics and this repository, with its version, for the formalization
([`CITATION.cff`](CITATION.cff)).

```bibtex
@book{kallenberg2021,
  author    = {Kallenberg, Olav},
  title     = {Foundations of Modern Probability},
  edition   = {Third},
  series    = {Probability Theory and Stochastic Modelling},
  volume    = {99},
  publisher = {Springer},
  year      = {2021}
}
```

The code and the texts of this repository are under the [Apache License 2.0](LICENSE). The license does
not cover the book.
