# Changelog

## 1.0.0 (30 December 2026)

For Lean `v4.35.0` and Mathlib `v4.35.0`, as version 0.1.0.

The library now follows the numbered results of all the chapters of [kallenberg2021], 1 to 35, and of
Appendices A1 to A7. From this version on, the names of the public declarations are stable: see
[Stability](README.md#stability).

- Chapters 10 to 35, with the differences from the book in the [result index](docs/RESULT_INDEX.md):
  predictability and compensators (`Kallenberg.Compensator`), Markov processes and chains
  (`Kallenberg.Markov`), random walks and renewal theory (`Kallenberg.RandomWalk`), jump-type and
  branching processes (`Kallenberg.JumpProcess`), Gaussian processes and Brownian motion
  (`Kallenberg.Brownian`), Poisson and related processes (`Kallenberg.PointProcesses`), Lévy processes
  (`Kallenberg.LevyProcesses`), Feller processes (`Kallenberg.Feller`), stochastic calculus
  (`Kallenberg.StochasticCalculus`, `Kallenberg.BrownianCalculus`, `Kallenberg.Semimartingales`,
  `Kallenberg.StochasticIntegrators`), convergence of processes and of random measures
  (`Kallenberg.FunctionalConvergence`, `Kallenberg.VagueConvergence`), large deviations
  (`Kallenberg.LargeDeviations`), ergodic theory and random measures (`Kallenberg.ErgodicTheory`,
  `Kallenberg.PalmMeasures`), particle systems (`Kallenberg.ParticleSystems`), exchangeability
  (`Kallenberg.Exchangeability`), local time and excursions (`Kallenberg.LocalTime`), stochastic
  equations (`Kallenberg.StochasticEquations`), one-dimensional diffusions
  (`Kallenberg.OneDimensionalDiffusions`), potential theory (`Kallenberg.PotentialTheory`) and random
  closed sets (`Kallenberg.RandomSets`), spectral representations and multiple Wiener–Itô integrals
  (`Kallenberg.WienerChaos`), Malliavin calculus (`Kallenberg.MalliavinCalculus`) and stochastic
  differential geometry (`Kallenberg.StochasticGeometry`).
- The Skorohod topology on the spaces of càdlàg paths (`CadlagMap.skorohodTopology`), with criteria for
  tightness and for convergence in distribution.
- Appendices A5 to A7, on spaces of functions and measures, random sets and convex sets, and differential
  geometry: Polish spaces of continuous functions and the Arzelà–Ascoli theorem
  (`Kallenberg.isCompact_closure_continuousMap_iff`), the inner radius of a convex set
  (`Metric.innerRadius`), vector fields as operators on smooth functions
  (`Kallenberg.smoothOperator_tfae_vectorField`) and Lie derivatives of forms
  (`Manifold.IsLieDerivativeOneForm`).
- Results of version 0.1.0 in a more complete form.
  - 1.14 for maps on a set without a σ-field (`Kallenberg.comap_le_comap_iff_exists_eq_measurable_comp`),
    and the limit of a decreasing sequence of measures one of which is finite in 1.17
    (`MeasureTheory.exists_measure_eq_iInf_of_antitone`).
  - 2.20 with the converse: with the prescribed values at orders `0` and `1`, the recursion
    characterizes the factorial measures of all bounded point measures together
    (`Kallenberg.eq_factorialMeasure_tfae`).
  - 2.28 and 2.29 in full: version 0.1.0 covered them only for the outer measures that Mathlib constructs
    from contents.
  - 3.12 (iv) for every mixing measure (`Kallenberg.isErgodicOnInvariantSets_mix_iff`,
    `Kallenberg.isExtremeInvariantRay_mix_iff`), and 3.13 and 3.15 for products of a measure and a kernel
    that need not be s-finite (`MeasureTheory.Measure.IsSectionProduct`). Counterexamples show which
    hypotheses cannot be omitted in 3.6, 3.12 and 3.13.
  - A1.2 for every standard Borel space, empty or not, the separation theorems of A3.2, and all the
    conditions of A3.5, A3.8, A4.4, A4.5 and A4.8.
- Corrections for Chapters 1 to 9 after a second review of the statements. The public declarations of
  version 0.1.0 keep their names and their statements, except the two definitions of 5.32 and 5.33.
  - 5.32 and 5.33: the definitions `Kallenberg.RepresentationOfLimitsForArbitraryTarget` and
    `Kallenberg.StrickerYorForArbitraryTarget`, which state the literal readings without proving them, now
    have the hypotheses that were missing: a complete target with its Borel σ-field, measurable maps and,
    for 5.33, a probability measure. The measurability of the maps is a new explicit argument.
  - 3.15 (iv): the text in English said that a mixture of a non-measurable family is zero; it is an
    unspecified measure.
  - 9.33: the remark asked for right-continuity at each fixed time, where the theorem asks for
    right-continuity of almost every path.
  - 8.13: the implication that holds for the reading displayed there has its own row.
  - Other remarks of the index, descriptions of theorems in the modules and sentences of the
    [guide](docs/ENCODINGS.md) now give all the hypotheses. Several results are listed as more general
    than the book's.
- A list of [suggested corrections](docs/SUGGESTED_CORRECTIONS.md) to the text of the book, also as a
  [PDF](docs/SUGGESTED_CORRECTIONS.pdf), that came up during the formalization. It says which of them were
  checked in Lean.
- On the web site, a statement in English for each new entry that has a declaration and, for every
  result with a proof, an account in English of the Lean proof, with a comparison with the proof in the
  book ([`docs/proofs.json`](docs/proofs.json)). The notions that several statements share are explained
  once, in a [glossary](docs/glossary.json), written from the definitions in Lean; each statement lists
  those it uses.
- The web site has a page for each chapter instead of one page for all; the addresses of version 0.1.0
  still lead to their result. One search box finds results by number, title, usual name or words of the
  statement, notions of the glossary and Lean names. A result cited in a proof is shown beside the
  reference, with its own proof, and each result says which proofs cite it. The parts of a result and its
  proof have addresses of their own. A long proof opens as the list of its steps. The contents of a
  chapter, at the side of the text, can be hidden. A link under each result opens a report of an error on
  GitHub.
- The guide begins with a section on the notation of Lean, which the site also shows above the Lean
  statements.
- `import Kallenberg` now loads the whole library, the results on infinitely divisible laws included.
  `Kallenberg.All` is the same.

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
