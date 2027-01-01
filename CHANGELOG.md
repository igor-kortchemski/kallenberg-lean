# Changelog

## 1.1.0 (1 January 2027)

For Lean `v4.35.0` and Mathlib `v4.35.0`, as version 1.0.0. No declaration was renamed or removed, and
no statement of version 1.0.0 changed.

There are 63 new theorems and 3 new definitions.

- Theorems on results of the book.
  - 1.30 (ii): for an s-finite invariant measure, the two convolution integrals are equal at every point
    (`MeasureTheory.lintegral_sub_mul_eq_lintegral_mul_sub`).
  - 3.15 (iv): an equivariant kernel that is jointly σ-finite is s-finite
    (`ProbabilityTheory.Kernel.IsJointlySigmaFinite.isSFiniteKernel_of_isEquivariant`), so that this
    need not be assumed.
  - 13.9: if the diagonal of the state space is measurable, every rate kernel is a rate kernel with an
    optional first jump (`Kallenberg.hasOptionalRateKernel_of_hasRateKernel_of_measurableEq`). Version
    1.0.0 had this for standard Borel spaces.
  - 13.9: on every measurable space the semigroup of a pure jump process is continuously
    differentiable in time at bounded measurable functions, and a finite measure gives the derivative
    (`Kallenberg.existsUnique_isFiniteMeasure_hasDerivWithinAt_semigroup`, in the new module
    `Kallenberg.JumpProcess.SemigroupDifferentiability`). Equation (6), and the measurability of this
    measure in the initial state, are not claimed.
  - 21.16: when `L²(μ)` has dimension at most one, the divergence domain and the Sobolev domain of
    processes are equal
    (`Kallenberg.exists_memMalliavinSobolevProcess_of_hasDivergence_of_forall_disjoint`).
  - 25.25: two theorems give almost sure couplings of the shifted processes when the shifts need not be
    jointly measurable, in the new module `Kallenberg.ErgodicTheory.PathwiseShiftCoupling`. The
    processes agree from times that may be later, by the same random delay, than the given ones.
- Counterexamples. Each one concerns the reading described in its comment and in the result index, and
  the comment names the theorem that holds.
  - 15.10: without independence between the fixed sites and the Poisson part, an extended Poisson
    process need not have independent increments
    (`Kallenberg.not_forall_hasIndepMarkedMasses_of_isExtendedPoissonProcessWithoutIndepOfComplement`).
  - `Kallenberg.Counterexamples.ReferenceMeasures`: 1.30, 2.20, 3.2, 4.25, 5.32 and 5.33. The
    propositions `Kallenberg.RepresentationOfLimitsForArbitraryTarget` (5.32) and
    `Kallenberg.StrickerYorForArbitraryTarget` (5.33), which version 1.0.0 only stated, fail for some
    complete metric spaces that are not separable.
  - `Kallenberg.Counterexamples.DegenerateCases`: 3.4, 3.14, 9.1, 15.13, 16.13, 28.3, 31.2 and 31.5.
  - `Kallenberg.Counterexamples.IncrementArrays`: 6.13, 7.7, 16.8, 16.17 and 30.14.
  - `Kallenberg.Counterexamples.JumpSemigroups`: 10.24, 10.25, 13.3, 13.8, 17.25 and 17.28.
  - `Kallenberg.Counterexamples.RenewalShifts`: 12.19, 12.20 and 12.21, most of them for the
    shifts to the right.
  - `Kallenberg.Counterexamples.PathFunctionals`: 19.9, 19.10, 21.31, 22.12, 24.14, 33.9 and 34.1.
  - `Kallenberg.Counterexamples.AveragesAndRotations`: 25.8 and 27.15.
- The three definitions are used by these counterexamples:
  `ProbabilityTheory.IsRightShiftStationaryOnHalfLine`, `Kallenberg.IsTailDiscountedCompensator` and
  `ProbabilityTheory.IsConditionalBrownianBridge`.
- The [result index](docs/RESULT_INDEX.md), after a review of the modified statements and with the new
  theorems.
  - 3.4, 5.32, 5.33, 6.13, 7.7, 12.19, 12.20, 12.21, 15.13, 16.13, 28.3, 31.2 and 31.5 now have a
    counterexample for the reading displayed there. So do other parts of 33.9 and of some results that
    already had one. Theorems for modified statements are listed beside them.
  - 4.6, 13.10, 15.1, 16.20, 17.21, 18.13 and 30.8 are now listed as more general than the book's
    statement, in the parts concerned.
  - 15.12 (iv) has the same statement as the book: the zero process is the case of rate zero.
  - 25.26, 27.3, 30.1, 30.8 and 32.16 (i) have no counterexample any more. The examples are mentioned in
    the remarks: the one for 30.1 has infinite row sums, and the others have a probability space without
    the extra randomness that the book assumes from Theorem 8.17 on.
  - 35.25 has a counterexample for the reading in which the increments are independent of the past of the
    process itself and the local rates are taken in a larger filtration. The theorem, with one
    filtration for both, is now listed as a modified statement, and so are the uniqueness and the converse
    in 16.3 (ii) and the decomposition in A4.5 (i).
- The descriptions of some theorems in the modules are more precise, for 3.11, 3.15, 5.32, 5.33, 13.8,
  15.12, 15.13, 21.31, 23.14, 26.10, 28.8, 31.9 and 35.24.
- The list of [suggested corrections](docs/SUGGESTED_CORRECTIONS.md) was reviewed. It has 520 entries.
  - In version 1.0.0, the entry on Lemma 35.3 (ii) and Corollary 35.17 (ii) described the drift of the
    projected process wrongly: a projection onto the tangent space was missing. The entry now gives the
    formula. The Lean theorems and the web site were right.
  - In version 1.0.0, the entries on 3.19, 13.9, 15.17, 23.11, 25.8, 30.2, 30.3 and 34.2 claimed too
    much. They are now more precise.
  - The entry on Corollary 30.8 was removed. Just before Theorem 8.17 the book assumes that the probability
    space carries any extra randomness that is needed, and this covers the corollary.
  - Entries that overlapped are merged, and others are more precise.
- On the web site, the statements in English, the remarks and the accounts of the proofs follow these
  changes.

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
