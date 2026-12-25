# How the mathematics is written in Lean

This guide lists the choices a probabilist should know before reading a statement of this library:
which definition stands for a notion of the book [kallenberg2021], and where the two differ. "The
book" always means O. Kallenberg, *Foundations of Modern Probability*, third edition, Springer,
2021. Where no choice is described here, the library uses Mathlib's definition when there is one.

## General conventions

- **Borel spaces** are Mathlib's `StandardBorelSpace`.
- **Random elements** are measurable maps from a probability space. Hypotheses are often weakened to
  almost everywhere measurability, where the book assumes measurability.
- **Expectations.** Mathlib's integral of a function that is not integrable is `0`. Statements in
  which an expectation may be infinite therefore use integrals with values in `[0, ∞]`, or treat the
  integrable and the non-integrable cases separately (for instance Jensen's inequality, 4.5).
- **Indices.** Sequences start at `0`. A sum of the first `n` terms is a sum over `Finset.range n`.
- **`ℝ^d`** is `EuclideanSpace ℝ (Fin d)` where the inner product or the Euclidean norm matters
  (Chapters 5 to 7), and `Fin d → ℝ`, with the sup metric, for distribution functions and for the
  continuity criterion of Chapter 4.

## Two readings of a statement

Some printed statements can be read in more than one way, and a few do not hold under the most
literal reading. The library then contains up to three declarations:

1. the reading, written as a definition of type `Prop`. Such a definition asserts nothing;
2. a theorem proving its negation, called a *counterexample to the displayed reading*;
3. a modified statement, which is proved.

A counterexample concerns exactly the Lean proposition displayed before it, with its hypotheses. It
does not show what the author intended. For example, for Theorem 6.17 with `1 < p < 2` the
counterexample is a nonzero constant variable, and the modified statement assumes mean zero.

When a convention of the book excludes the reading, the theorem counts as the book's statement and
the index only mentions the counterexample, which shows that the hypothesis is needed. For example,
the rows of the triangular arrays in Theorem 6.13 are independent: `Kallenberg.lindeberg_feller`
assumes it, and `Kallenberg.not_lindebergFellerWithoutIndependence` concerns arrays without independence.

The definition is named after the claim it makes, often with `Without` and the missing hypothesis, and
the name of its counterexample usually starts with `not_`.

## Measures and kernels (Chapters 1 to 3)

- **Localized spaces.** A space with a class of bounded sets is a Mathlib `Bornology` with the class
  `LocalizedSpace` (a countable family of measurable bounded sets that is cofinal). A *locally
  finite* measure of the book is one that is finite on bounded sets, `Measure.IsBoundedlyFinite`.
  This is not Mathlib's `IsLocallyFiniteMeasure`, which concerns neighbourhoods.
- **Signed measures** that are finite only on bounded sets have their own structure,
  `BoundedlyFiniteSignedMeasure`, with value `0` outside the bounded measurable sets.
- **Point measures** take integer values on bounded measurable sets and may have infinite total
  mass.
- **Kernels** are Mathlib's `ProbabilityTheory.Kernel`. A finite kernel in the book has finite mass
  at every point (`IsPointwiseFinite`); Mathlib's `IsFiniteKernel` asks for a uniform bound. A
  σ-finite kernel in the book has a jointly measurable positive density making every row finite
  (`IsJointlySigmaFinite`). An s-finite kernel is a countable sum of finite kernels
  (`IsSFiniteKernel`). The two are separate hypotheses, and products of kernels need the second:
  Mathlib's product is `0` by definition when a factor is not s-finite.
- **Uniformly σ-finite kernels** (3.2) use one countable measurable partition of the target for all
  points. The book does not define the term; this is the property that its proof uses.
- **Factorial measures** (2.20) count an atom with its multiplicity: they are built from tuples of
  distinct indices, not of distinct points, and the sum in (iii) runs over sets of indices.
- **Inner contents** (`IsInnerContent`, 2.27) are functions of the open sets, as in the book;
  Mathlib's `Content` is a function of the compact sets.
- **Completion.** The completion of a sub-σ-field adds the null sets of the ambient σ-field, not
  only those of the sub-σ-field (`completionWithin`).
- **Group actions** are given by Mathlib's measurable classes, with the invariant measure as an
  explicit argument, and need no topology unless a statement assumes one. An action is *proper* when
  a normalizing function exists (`Measure.HasNormalizing`).

## Distribution functions and processes (Chapter 4)

- **Box increments.** `MeasureTheory.boxIncrement` gives the sign `(-1)^k` to a vertex with `k`
  coordinates at the *lower* corner. The increment of the distribution function of `μ` over `(x, y]`
  is then `μ (x, y]` in every dimension.
- **Binary digits** are Mathlib's `Real.digits`. They differ from non-terminating expansions only on
  a null set, which is proved.
- **The continuity criterion** (4.23) assumes that the distances between two values of the process
  are measurable. This is automatic in a separable space.

## Limit theorems (Chapters 5 and 6)

- **Convergence** in probability is `TendstoInMeasure`, and convergence in distribution is
  `TendstoInDistribution`, which allows every variable its own probability space.
- **Uniform integrability** is Mathlib's; the equivalence with the uniform smallness of tail
  expectations is proved.
- **Null arrays** (`IsNullArray`) have independent terms within each row, by definition; nothing is
  assumed between different rows. The theorems concern finite rows, and countable rows when the
  terms are nonnegative.
- **Slow variation** (`MonotoneSlowlyVaryingAtTop`) also requires a nondecreasing, nonnegative and
  eventually positive function, as in the results that use it. It is narrower than the usual notion.
- **Non-lattice laws** (`IsNonLattice`, 6.11) are not carried by a coset of a proper *closed*
  subgroup of `ℝ^d`. The book does not say "closed"; with it, the hypothesis is weaker and the
  theorem more general.
- **Vague convergence** (`TendstoVaguelyEuclidean`) is defined on `ℝ^d` with continuous nonnegative test
  functions of compact support.

## Infinitely divisible laws (Chapter 7)

- **Characteristics.** `HasCharacteristics μ T` says that `μ` is the law of the sum of a drift, a
  Gaussian vector and compensated Poisson integrals (the Lévy–Itô representation). The formula for
  the characteristic function is a consequence, not the definition.
- **Compensation.** Jumps of Euclidean norm at most `1` are compensated; the compensated integral is
  a limit in `L²`.
- **Truncations** at level `h` use the Euclidean norm. In Theorem 7.7 (iii) the cutoff can also be
  read coordinate by coordinate; for that reading there is a counterexample in dimension `2`.
- **Vague convergence away from `0`** (`TendstoPunctured`) uses test functions that vanish near `0`
  and have a limit at infinity, so mass cannot escape to infinity.
- **Countable rows** of nonnegative terms have sums in `[0, ∞]`, coordinate by coordinate, which are
  not assumed finite; the limits in distribution are laws on `ℝ^d`. Recentered sums (7.11) are
  limits in probability of finite sums (`IsExtSumInProbability`).
- **Extremes** (7.15). The convergences of the row maximum and of the row minimum are separate
  statements; joint convergence is not asserted.

## Conditioning (Chapter 8)

- **Conditional independence** is `CondIndepField`, defined by conditional probabilities of events
  on an arbitrary probability space. It agrees with Mathlib's `CondIndep` when the latter applies.
- **Conditional distributions** are kernels on the space of values, with Mathlib's `HasCondDistrib`.
  Iterated conditioning (8.15) is also expressed on the spaces of values, by
  `IsIteratedCondDistrib`. The identities for events then hold almost surely for each event, with a
  null set that may depend on it.
- **Extensions** of a probability space are surjective measure-preserving maps onto it. The original
  variables are composed with this map.
- **Randomization variables.** The book assumes, before Theorem 8.17, that the probability space
  carries the independent uniform variables it needs. The library writes such a variable as a
  hypothesis, or builds it on an extension of the space.

## Martingales (Chapter 9)

- **The σ-field at an optional time**, `IsStoppingTime.ambientSpace`, contains events of the ambient
  σ-field. Mathlib's `IsStoppingTime.measurableSpace` can be smaller when the time takes the value
  `∞`; the relation between the two is proved.
- **Optional times** take values in the index set with a point `⊤` added. *Weakly optional* means
  `{τ < t} ∈ 𝓕 t` for every `t > 0`.
- **Filtrations.** Raw, right-continuous and completed filtrations are kept apart, and a theorem
  states which one it needs.
- **Paths.** Regularity for every outcome and almost sure regularity are different hypotheses. A
  *version* agrees with the process almost surely at each fixed time.
- **Values at infinity.** In optional sampling with unbounded times (9.30) the value at `⊤` is an
  explicit integrable random variable.

## Appendices

- **Adjoints** (A4.2, A4.3). `ContinuousLinearMap.dualAdjoint` maps a bounded linear form `f` to
  `f ∘ A`, between dual spaces. Mathlib's `ContinuousLinearMap.adjoint` is the adjoint on Hilbert
  spaces.
