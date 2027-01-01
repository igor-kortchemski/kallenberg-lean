# Foundations of Modern Probability in Lean

A Lean 4 library, built on [Mathlib](https://github.com/leanprover-community/mathlib4), that follows
the numbered results of O. Kallenberg, *Foundations of Modern Probability* (third edition, Springer,
2021), Chapters 1 to 35. It goes from measure theory, limit theorems, conditioning and martingales to
Markov, Lévy and Feller processes, stochastic calculus with and without jumps, Malliavin calculus,
functional limit theorems, large deviations, ergodic theory, exchangeability, local time, random
measures and Palm measures, stochastic differential equations, potential theory and stochastic
differential geometry.

This is an independent project. It is not affiliated with the author or the publisher of the book. The
numbers of the results, their order and the chapter titles are those of the book, but its text is not
reproduced: the English texts were written from the Lean, then compared with the book. The book is
needed to read the library beside it.

- [Web site](https://igor-kortchemski.github.io/kallenberg-lean/): a page for each chapter, with its
  results in the order of the book, and a search by number, name or words. Each result that is covered
  has a statement in English, written from the Lean statement, an account of its proof, and a link to
  the documentation of every declaration.
- [Result index](docs/RESULT_INDEX.md): for each numbered result, the Lean theorems, what they cover
  and how they differ from the book.
- [How the mathematics is written in Lean](docs/ENCODINGS.md): the definitions and conventions to
  know before reading a statement.

Every theorem of the library is proved, from Lean's three standard axioms only. Whether a Lean
statement says what the book says is a separate question: see [Verification and
review](#verification-and-review).

## Use the library

Add to the `lakefile.toml` of a project on Lean `v4.35.0` and Mathlib `v4.35.0`:

```toml
[[require]]
name = "kallenberg"
git = "https://github.com/igor-kortchemski/kallenberg-lean"
rev = "v1.1.0"
```

then run `lake update kallenberg` and `lake exe cache get`. For example, the mean
of a right-continuous submartingale at a bounded optional time is at least its mean at time `0`; the proof is in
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

`import Kallenberg` loads the whole library. Smaller imports, one for each theme, are, in the order of
the book:

| Chapters | Imports |
| --- | --- |
| 1 to 9 | `Kallenberg.Measure`, `Kallenberg.Kernel`, `Kallenberg.Invariance`, `Kallenberg.Process`, `Kallenberg.LimitTheorems`, `Kallenberg.InfinitelyDivisible`, `Kallenberg.Conditioning`, `Kallenberg.Martingale` |
| 10 to 13 | `Kallenberg.Compensator`, `Kallenberg.Markov`, `Kallenberg.RandomWalk`, `Kallenberg.JumpProcess` |
| 14 to 17 | `Kallenberg.Brownian`, `Kallenberg.WienerChaos`, `Kallenberg.PointProcesses`, `Kallenberg.LevyProcesses`, `Kallenberg.Feller` |
| 18 to 21 | `Kallenberg.StochasticCalculus`, `Kallenberg.BrownianCalculus`, `Kallenberg.Semimartingales`, `Kallenberg.StochasticIntegrators`, `Kallenberg.MalliavinCalculus` |
| 22 to 24 | `Kallenberg.FunctionalConvergence`, `Kallenberg.VagueConvergence`, `Kallenberg.RandomSets`, `Kallenberg.LargeDeviations` |
| 25 to 28 | `Kallenberg.ErgodicTheory`, `Kallenberg.Exchangeability` |
| 29 to 31 | `Kallenberg.LocalTime`, `Kallenberg.ErgodicTheory`, `Kallenberg.ParticleSystems`, `Kallenberg.PalmMeasures` |
| 32 to 35 | `Kallenberg.StochasticEquations`, `Kallenberg.OneDimensionalDiffusions`, `Kallenberg.PotentialTheory`, `Kallenberg.StochasticGeometry` |

A few results are in the folder of another chapter, where their proof belongs: the result index gives the
module of each one. `Kallenberg.Appendix` has results of Appendices A1 to A6; the other results of A5
to A7 are in the modules of the chapters that use them. `Kallenberg.Counterexamples` has many
of the counterexamples; the others are beside the theorems that they accompany.

## What is covered

<!-- coverage -->
| Chapter | Numbered results | In full | In part | With a counterexample | Not covered |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1. Sets and functions, measures and integration | 39 | 36 | 0 | 3 | 0 |
| 2. Measure extension and decomposition | 29 | 28 | 0 | 1 | 0 |
| 3. Kernels, disintegration, and invariance | 19 | 9 | 4 | 6 | 0 |
| 4. Processes, distributions, and independence | 26 | 25 | 0 | 1 | 0 |
| 5. Random sequences, series, and averages | 33 | 29 | 1 | 3 | 0 |
| 6. Gaussian and Poisson convergence | 23 | 19 | 1 | 3 | 0 |
| 7. Infinite divisibility and general null arrays | 16 | 15 | 0 | 1 | 0 |
| 8. Conditioning and disintegration | 25 | 24 | 0 | 1 | 0 |
| 9. Optional times and martingales | 33 | 31 | 2 | 0 | 0 |
| 10. Predictability and compensation | 27 | 23 | 0 | 4 | 0 |
| 11. Markov properties and discrete-time chains | 26 | 25 | 0 | 1 | 0 |
| 12. Random walks and renewal processes | 24 | 20 | 0 | 4 | 0 |
| 13. Jump-type chains and branching processes | 20 | 16 | 1 | 3 | 0 |
| 14. Gaussian processes and Brownian motion | 29 | 22 | 5 | 2 | 0 |
| 15. Poisson and related processes | 24 | 14 | 1 | 9 | 0 |
| 16. Independent-increment and Lévy processes | 24 | 14 | 1 | 9 | 0 |
| 17. Feller processes and semi-groups | 29 | 25 | 2 | 2 | 0 |
| 18. Itô integration and quadratic variation | 26 | 23 | 3 | 0 | 0 |
| 19. Continuous martingales and Brownian motion | 26 | 17 | 5 | 4 | 0 |
| 20. Semi-martingales and stochastic integration | 25 | 23 | 0 | 2 | 0 |
| 21. Malliavin calculus | 32 | 28 | 0 | 4 | 0 |
| 22. Skorohod embedding and functional convergence | 20 | 16 | 1 | 3 | 0 |
| 23. Convergence in distribution | 25 | 17 | 2 | 6 | 0 |
| 24. Large deviations | 18 | 17 | 0 | 1 | 0 |
| 25. Stationary processes and ergodic theory | 30 | 27 | 0 | 3 | 0 |
| 26. Ergodic properties of Markov processes | 21 | 19 | 0 | 2 | 0 |
| 27. Symmetric distributions and predictable maps | 16 | 12 | 1 | 3 | 0 |
| 28. Multi-variate arrays and symmetries | 25 | 17 | 3 | 5 | 0 |
| 29. Local time, excursions, and additive functionals | 25 | 23 | 0 | 2 | 0 |
| 30. Random measures, smoothing and scattering | 25 | 21 | 2 | 2 | 0 |
| 31. Palm and Gibbs kernels, local approximation | 20 | 11 | 2 | 7 | 0 |
| 32. Stochastic equations and martingale problems | 16 | 15 | 1 | 0 | 0 |
| 33. One-dimensional SDEs and diffusions | 19 | 17 | 0 | 2 | 0 |
| 34. PDE connections and potential theory | 32 | 28 | 0 | 4 | 0 |
| 35. Stochastic differential geometry | 25 | 18 | 0 | 7 | 0 |
| **All chapters** | **872** | **724** | **38** | **110** | **0** |
| Appendices A1 to A7 | 45 | 36 | 3 | 6 | 0 |
<!-- /coverage -->

- **In full**: every part has a proof, of the same statement or of a more general one.
- **In part**: some part is missing, or proved only in a special case or a modified form.
- **With a counterexample**: some part, in the reading described in the index, has a counterexample in
  Lean; for most of these results a modified statement is proved. A reading that a convention of the
  book excludes is not counted here, only mentioned in a remark.

The counts follow the result index, where each remark says what is missing or different. The
exercises of the book are not formalized, and most of its unnumbered remarks are not either.

A counterexample shows that one precise Lean proposition fails. It is not a claim that the book is
wrong: a standing convention or the context may exclude that reading. The
[guide](docs/ENCODINGS.md#two-readings-of-a-statement) explains how such results are presented.

A separate list, [Suggested corrections](docs/SUGGESTED_CORRECTIONS.md)
([PDF](docs/SUGGESTED_CORRECTIONS.pdf)), collects changes that we suggest to the text of the book, in its
statements, proofs, exercises and references. It says which of them were checked in Lean; the others
have not been checked formally.

## Verification and review

**The proofs.** After cloning the repository, with [Lean
installed](https://leanprover-community.github.io/get_started.html):

```sh
lake exe cache get
python3 scripts/check.py
```

This scans the sources for unfinished proofs, added axioms and native evaluation, builds every
module with warnings treated as errors, compiles the examples, checks that every declaration of the
library depends only on `propext`, `Classical.choice` and `Quot.sound`, and checks that the declarations
listed in the result index exist. It does not check what the texts in English say.

**The statements.** The library was developed under the mathematical direction of Igor Kortchemski.
AI agents wrote most of the Lean code and of the documentation, and other AI agents checked the
statements against the book. That check is not a guarantee, and reports of a statement that does not
say what it should are the most useful contribution. The proofs are checked by Lean's kernel; no one
has reviewed them line by line.

## Stability

From version 1.0.0 on, the names of the public declarations are stable. A public declaration that is
renamed or removed keeps its old name, marked as deprecated, for at least one minor release, and the
[changelog](CHANGELOG.md) gives the new one. A statement or a definition that turns out not to say what
it should can still be corrected in any version, and the changelog says so. Modules under
`Kallenberg/Internal` hold auxiliary results and carry no promise at all: use the theorems of the other
modules. Each version is tested with the versions of Lean and Mathlib given in `lean-toolchain` and
`lakefile.toml`.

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
