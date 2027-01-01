# How the mathematics is written in Lean

This guide lists the choices a probabilist should know before reading a statement of this library:
which definition stands for a notion of the book [kallenberg2021], and where the two differ. "The
book" always means O. Kallenberg, *Foundations of Modern Probability*, third edition, Springer,
2021. Where no choice is described here, the library uses Mathlib's definition when there is one.

## Reading a Lean statement

The objects and the assumptions come first, in brackets; the conclusion follows the last colon outside
brackets. In the statements of this library, the name of a definition is a link to it.

- `(n : ℕ)`: `n` is a natural number. `(h : 0 < n)`: the assumption `0 < n`, under the name `h`.
- `{n : ℕ}`: the same, for what Lean finds from the rest. `{x : S | …}`: the set of the `x` in `S` with
  the property after the bar.
- `[MeasurableSpace S]`: a structure or a property that Lean finds by itself, here a σ-field on `S`.
- `Type u_1`: a type, which plays the role of a set; `u_1` can be ignored.
- `S → T`: the maps from `S` to `T`. Between two statements, `→` is "implies": `A → B → C` says that `A` and
  `B` together imply `C`.
- `f x`: the value of `f` at `x`. `fun (x : S) => f x`: the map that sends `x` to `f x`.
- `∀`, `∃`, `∃!`: for all, there is, there is exactly one. `∧`, `∨`, `¬`, `↔`: and, or, not, if and only if.
- `∀ᵐ (ω : Ω) ∂P, …`: for `P`-almost every `ω`. `f =ᵐ[μ] g`: `f = g` almost everywhere for `μ`.
- `∫ (x : S), f x ∂μ`: the integral of `f` for the measure `μ`, which is `0` when `f` is not integrable.
  `∫⁻`: the integral of a function with values in `[0, ∞]`.
- `P[ξ | m]`: the conditional expectation of `ξ` given the σ-field `m`.
- `Filter.Tendsto f Filter.atTop (nhds a)`: `f n` tends to `a` as `n` tends to infinity.
- `NNReal`, `ENNReal`: `[0, ∞)` and `[0, ∞]`. `⊤`: the greatest element, such as `∞` in `[0, ∞]`.
- `↑x`: `x` seen in another type, for instance a natural number as a real number. `⇑f`: `f` seen as a function.
- `f ⁻¹' B`, `f '' A`: the inverse image of `B` and the image of `A`.

## General conventions

- **Borel spaces** are Mathlib's `StandardBorelSpace`.
- **Random elements** are measurable maps from a probability space. Hypotheses are often weakened to
  almost everywhere measurability, where the book assumes measurability.
- **Expectations.** Mathlib's integral of a function that is not integrable is `0`, and the conversion
  of `∞` to a real number is `0`: the real `variance` can then be `0` where `evariance` is `∞`.
  Statements in which an expectation may be infinite therefore use integrals with values in `[0, ∞]`,
  or treat the integrable and the non-integrable cases separately (for instance Jensen's inequality,
  4.5).
- **Indices.** Sequences start at `0`. A sum of the first `n` terms is a sum over `Finset.range n`.
- **`ℝ^d`** is `EuclideanSpace ℝ (Fin d)` where the inner product or the Euclidean norm matters, and
  `Fin d → ℝ`, with the sup metric, for distribution functions, for the continuity criterion of
  Chapter 4 and for the coordinates of a semimartingale.

## Two readings of a statement

Some printed statements can be read in more than one way, and a few do not hold under the most literal
reading. The library then contains up to three kinds of declarations:

1. the reading, usually written as a definition of type `Prop`. Such a definition asserts nothing;
2. a theorem proving its negation, called a *counterexample to the displayed reading*. When there is
   no definition, the reading is written out in this theorem;
3. one or more modified statements, which are proved.

A counterexample concerns exactly the Lean proposition that it negates, with its hypotheses. It does
not show what the author intended. For example, for Theorem 6.17 with `1 < p < 2` the counterexample
is a nonzero constant variable, and the modified statement assumes mean zero.

When a convention of the book excludes the reading, the theorem counts as the book's statement and the
index only mentions the counterexample, which shows what happens without the convention. For example,
independence within each row is part of the definition of a null array, in Lemma 6.6 (i):
`Kallenberg.isNullArray_iff_tendsto_iSup_norm_one_sub_charFun` assumes it, and
`Kallenberg.not_isNullArrayIffCharFunTendstoWithoutIndependence` concerns arrays without it.

The definition is named after the claim it makes, often with `Without` and the missing hypothesis, and
the name of its counterexample usually starts with `not_`. Other counterexamples state directly that an
example exists, and their names usually start with `exists_`.

## Measures and kernels (Chapters 1 to 3)

- **Localized spaces.** A space with a class of bounded sets is a Mathlib `Bornology` with the class
  `LocalizedSpace` (a countable family of measurable bounded sets that is cofinal). A *locally
  finite* measure of the book is one that is finite on bounded sets, `Measure.IsBoundedlyFinite`.
  This is not Mathlib's `IsLocallyFiniteMeasure`, which concerns neighbourhoods.
- **Signed measures** that are finite only on bounded sets have their own structure,
  `BoundedlyFiniteSignedMeasure`, with value `0` outside the bounded measurable sets.
- **Point measures** in a space with a class of bounded sets (`Measure.IsPointMeasure`) take finite
  integer values on bounded measurable sets and may have infinite total mass.
- **Point measures in 2.20** are countable sums of unit masses, with repetitions allowed.
  `Measure.IsFinitePointMeasure` asks for a finite sum, possibly empty. On a standard Borel space
  this is equivalent to taking finite integer values on all measurable sets
  (`Measure.IsFiniteIntegerValued`).
- **Kernels** are Mathlib's `ProbabilityTheory.Kernel`. A finite kernel in the book has finite mass
  at every point (`IsPointwiseFinite`); Mathlib's `IsFiniteKernel` asks for a uniform bound. A
  σ-finite kernel in the book has a jointly measurable positive density making every row finite
  (`IsJointlySigmaFinite`). An s-finite kernel is a countable sum of finite kernels
  (`IsSFiniteKernel`). The two are separate hypotheses. Mathlib's product of kernels `⊗ₖ` is `0` by
  definition when a factor is not s-finite.
- **Uniformly σ-finite kernels** (3.2) use one countable measurable partition of the target for all
  points, each of whose sets has finite mass at every point. The book does not define the term; this
  is the property that its proof uses.
- **Products given by sections.** `Measure.IsSectionProduct m κ P` says that for every measurable
  `C ⊆ S × T`, the function `s ↦ κ s {t | (s, t) ∈ C}` is almost everywhere measurable for `m` and
  its integral is `P C`. Neither factor need be s-finite. Such a product need not exist, but is
  unique if it exists. For s-finite factors it is `m ⊗ₘ κ`.
- **Disintegration of kernels** (3.6). For `ρ` from `S` to `T × U` and `ν` from `S` to `T`, the
  kernel sought is from `S × T` to `U`. The product formula integrates the sections of a set in
  `T × U` against `ν s`, for every `s`. Joint σ-finiteness of both kernels need not suffice for this
  formula, even when one of them is a finite kernel.
- **Factorial measures.** `μ.factorialMeasure n` is a measure on `Fin n → S`. For `μ = ∑ i, δ_{σ i}`
  it is `Measure.factorialOfAtoms σ n`, the sum of the unit masses at the ordered tuples of points
  with distinct indices, for any enumeration `σ`. The sum in 2.20 (iii) runs over sets of indices.
  For a measure without such an enumeration `μ.factorialMeasure n` is `0`.
- **The recursion** (2.20). `Fin.append s t` puts the `m` coordinates of `s` before the `n`
  coordinates of `t`. The measure for `t` is the factorial measure of `μ - ∑ k, δ_{s k}`. The outer
  integral is a lower Lebesgue integral. With the unit mass at the empty tuple at order `0` and `μ`
  at order `1`, the recursion characterizes the factorial measures of all finite point measures
  together (`eq_factorialMeasure_tfae`).
- **Inner contents** (`IsInnerContent`, 2.27) are functions of the open sets, as in the book;
  Mathlib's `Content` is a function of the compact sets.
- **Completion.** The completion of a sub-σ-field consists of the sets equal almost everywhere to one
  of its sets, for the ambient measure: it adds the null sets of the ambient σ-field, not only those
  of the sub-σ-field (`completionWithin`).
- **Group actions** are given by Mathlib's measurable classes, with the invariant measure as an
  explicit argument, and need no topology unless a statement assumes one. An action is *proper* when a
  normalizing function exists (`Measure.HasNormalizing`): a measurable, strictly positive function `g`
  such that the integral of `r ↦ g (r • s)` is finite for every `s`.
- **Joint invariance** (3.13). For an invariant `ν` and a product `P` of `ν` and `κ` given by
  sections, the condition on the rows is `κ (r • s) = (κ s).map (r • ·)` for `ν`-almost every `s`,
  for each `r`. The null set may depend on `r`. This implies joint invariance of `P`. The converse
  holds for a σ-finite `P` and a countably generated σ-field on the target, even when `κ` is not
  s-finite.
- **The generating product** (3.15). The measure `ρ` lives on `(G × S) × T`, with intermediate
  product `β` on `G × S`. The product of the generating measure `m` and kernel `k` lives on `S × T`.
  For a measurable `B ⊆ G` of finite positive mass, it is the image of `ρ` restricted to `r ∈ B`
  under `((r, s), t) ↦ (r⁻¹ • s, r⁻¹ • t)`, divided by `lam B`.

## Distribution functions and processes (Chapter 4)

- **Box increments.** `MeasureTheory.boxIncrement` gives the sign `(-1)^k` to a vertex with `k`
  coordinates at the *lower* corner. The increment of the distribution function of `μ` over `(x, y]`
  is then `μ (x, y]` in every dimension, for `x ≤ y`. Giving the sign to the *upper* corner multiplies
  the increment by `(-1)^d` (4.25, 4.26).
- **Binary digits** are Mathlib's `Real.digits`. They differ from non-terminating expansions only at
  the dyadic numbers, a null set, which is proved.
- **The continuity criterion** (4.23) assumes that the distances between two values of the process
  are measurable. This is automatic in a separable space.

## Limit theorems (Chapters 5 and 6)

- **Convergence** in probability is `TendstoInMeasure`, and convergence in distribution is
  `TendstoInDistribution`, which allows every variable its own probability space.
- **Uniform integrability** is Mathlib's; the equivalence with the uniform smallness of tail
  expectations is proved.
- **Null arrays** (`IsNullArray`) have measurable terms, independent within each row, and
  `sup_j E (|ξ_nj| ∧ 1) → 0`, the supremum over an empty row being `0`. Nothing is assumed between
  different rows. The theorems concern finite rows, and countable rows when the terms are nonnegative.
- **Slow variation** (`MonotoneSlowlyVaryingAtTop`) also requires a nondecreasing, nonnegative and
  eventually positive function, as in the results that use it. It is narrower than the usual notion.
- **Non-lattice laws** (`IsNonLattice`, 6.11) are not carried by a coset of a proper *closed*
  subgroup of `ℝ^d`. The book does not say "closed"; with it, the hypothesis is weaker and the
  theorem more general.
- **Vague convergence** (`TendstoVaguelyEuclidean`) is defined on `ℝ^d` with continuous nonnegative test
  functions of compact support.

## Infinitely divisible laws (Chapter 7)

- **Characteristics.** `HasCharacteristics μ (a, b, ν)` says that `μ` is the law of
  `b + ζ + ∫_{|x| ≤ 1} x (η - ν)(dx) + ∫_{|x| > 1} x η(dx)`, where `ζ` is a centred Gaussian vector
  of covariance `a` and `η` an independent Poisson process of intensity `ν` (the Lévy–Itô
  representation). Here `a` is positive semidefinite, `ν {0} = 0` and `∫ (|x|² ∧ 1) ν(dx) < ∞`. The
  formula for the characteristic function is a consequence, not the definition.
- **Compensation.** Only jumps of Euclidean norm at most `1` are compensated: the first integral is
  the limit in `L²` of the integrals over `ε < |x| ≤ 1` as `ε → 0`.
- **Truncations** at level `h` use the Euclidean norm. In Theorem 7.7 (iii) the cutoff can also be
  read coordinate by coordinate; for that reading there is a counterexample in dimension `2`.
- **Vague convergence away from `0`** (`TendstoPunctured`) uses continuous nonnegative test functions
  that vanish near `0` and have a finite limit at infinity, so mass cannot escape to infinity.
- **Countable rows** of nonnegative terms have sums in `[0, ∞]`, coordinate by coordinate, which are
  not assumed finite; the limits in distribution are laws on `ℝ^d`. Recentred sums (7.11) are
  limits in probability of finite sums (`IsExtSumInProbability`).
- **Extremes** (7.15). The convergences of the row maximum and of the row minimum are separate
  statements; joint convergence is not asserted. The extremes are `sup_j ξ_nj` and `sup_j (-ξ_nj)`,
  equal to `0` for an empty row.

## Conditioning (Chapter 8)

- **Conditional independence** is `CondIndepField`, defined by conditional probabilities of events
  on an arbitrary probability space. It agrees with Mathlib's `CondIndep` when the latter applies.
- **Conditional distributions** are kernels on the space of values, with Mathlib's `HasCondDistrib`:
  `HasCondDistrib Y X κ P` means that `(X, Y)` has law `(P.map X) ⊗ₘ κ`. Iterated conditioning (8.15)
  is also expressed on the spaces of values, by `IsIteratedCondDistrib`. The identities for events
  then hold almost surely for each event, with a null set that may depend on it.
- **Extensions** of a probability space are surjective measure-preserving maps onto it. The original
  variables are composed with this map.
- **Randomization variables.** The book assumes, before Theorem 8.17, that the probability space
  carries the independent uniform variables it needs. The library writes such a variable as a
  hypothesis, or builds what is needed on an extension of the space: the variable itself in 8.20, and
  a copy of the given random element in the second theorem for A1.3. Two results of later chapters
  have both forms: 16.13 and 25.2.

## Martingales (Chapter 9)

- **The σ-field at an optional time**, `IsStoppingTime.ambientSpace`, consists of the events `A` of
  the ambient σ-field with `A ∩ {τ ≤ t} ∈ 𝓕 t` for every `t`. Mathlib's
  `IsStoppingTime.measurableSpace` can be smaller when the time takes the value `∞`; the relation
  between the two is proved.
- **Optional times** take values in the index set with a point `⊤` added, and satisfy `{τ ≤ t} ∈ 𝓕 t`
  for every `t`. *Weakly optional* means `{τ < t} ∈ 𝓕 t` for every `t > 0`.
- **Filtrations.** Raw, right-continuous and completed filtrations are kept apart, and a theorem
  states which one it needs.
- **Paths.** Regularity for every outcome and almost sure regularity are different hypotheses. A
  *version* agrees with the process almost surely at each fixed time.
- **Values at infinity.** In optional sampling with unbounded times (9.30) the value at `⊤` is an
  explicit integrable random variable (`stoppedValueWithTop`). In 9.9 it is the supremum of the path
  (`valueOrSup`). Mathlib's `stoppedValue` has an arbitrary value there, and is used for finite times.
- **Hitting times.** `hittingPos` is the infimum over `t > 0` and `debut` the infimum over `t ≥ 0`;
  both are `⊤` when the set is empty.

## Predictability and compensators (Chapter 10)

- **Predictable times** (`IsPredictableTime`) are the random times `τ` that some sequence of optional
  times announces: almost surely, the sequence increases to `τ`, and all its terms are strictly less than
  `τ` when `τ > 0`. Predictable times are optional when the filtration is complete.
- **Predictable processes** are measurable for Mathlib's predictable σ-field. It is generated by the
  adapted processes with continuous paths, as in the book, and this is proved.
- **The strict past** `𝓕_{τ-}` is `Filtration.strictPast`. It is generated by `𝓕 0` and the sets
  `A ∩ {t < τ}` with `A ∈ 𝓕 t`.
- **Increasing processes** (`IsIncreasingProcess`) are adapted, start from `0`, and are nondecreasing
  and right-continuous for every outcome, not only almost surely.
- **Local martingales** (`IsLocalMartingale`) are defined by the processes `X^τ - X_0` for a
  localizing sequence of times `τ`. The variable `X_0` need not be integrable. The regularity of the
  paths is a separate hypothesis.
- **Compensators.** `IsCompensator 𝓕 P X A` is a relation between two processes: `A` is a predictable,
  locally integrable increasing process, `X - A` is a local martingale, and the paths of `X` are almost
  surely right-continuous. In particular `A_0 = 0`.
- **Random measures** on `(0, ∞)` (`IsTimeRandomMeasure`) and on `(0, ∞) × S` (`IsMarkedRandomMeasure`)
  are measurable maps to the measures on `ℝ≥0` and on `ℝ≥0 × S`. For every outcome, they have no mass at
  time `0` and are finite on the bounded sets. The sets `(0, t] × B` with `B` bounded are bounded, those
  near time `0` included. A random measure `ξ` on `(0, ∞) × S` is adapted, predictable or locally
  integrable when the processes `ξ ((0, t] × B)` are, for every bounded measurable `B`; the localizing
  sequence may depend on `B`.
- **Discounted compensators** (`IsDiscountedCompensator`, 10.24). The compensator is
  `ζ (dr × dx) / Z_{r-}` with `Z_{r-} = 1 - ζ ((0, r) × S)`. When `ζ` has total mass less than `1`, this
  is not the denominator `ζ ([r, ∞) × S)`, for which there is a counterexample.

## Markov processes and chains (Chapter 11)

- **Three notions.** `IsMarkovProcess` is the Markov property, written with conditional independence.
  `HasTransitionKernels` says that given probability kernels are the conditional laws, almost surely;
  no relation between the kernels is assumed. `IsTransitionSystem` asks for the Chapman–Kolmogorov
  relation at every starting point.
- **Equal times.** In a transition system the kernel from a time to itself is the identity. The
  existence theorem (11.4) needs this: there is a counterexample when only the Chapman–Kolmogorov
  relation is assumed.
- **Products.** The product `μν` of two kernels, first `μ` and then `ν`, is `ν ∘ₖ μ` in Mathlib's
  notation.
- **Spaces of paths** carry the product σ-field, or its trace. The results of Chapter 11 use no
  topology on them.
- **The strong Markov property** (`HasStrongMarkovAt`) is a statement on the event where the time is
  finite.
- **Chains** in discrete time are given by their one-step kernel `κ`; `κ.pathKernel x` is the law of the
  sequence started from `x`.
- **Visits** are counted from time `1`: a hitting time is at least `1`, and an irreducible chain can go
  from each state to each state, itself included, in at least one step (`IsIrreducibleChain`). This is
  not Mathlib's `Kernel.IsIrreducible`; the relation is proved. A state that is never visited again has
  period `∞`.
- **Total variation** is Mathlib's `etvDist`, which is `2 sup |P(A) - Q(A)|` for probability measures.

## Random walks and renewal theory (Chapter 12)

- **Random walks** (`IsRandomWalk`) start from `0` almost surely and have independent steps with the same
  law. `IsRandomWalkFor` adds a filtration: the walk is adapted, and each step is independent of the past
  before it. `IsRandomWalkFrom` adds an initial law: the initial variable is independent of the steps.
- **Recurrence and transience** are `liminf |X n| = 0` and `|X n| → ∞`, almost surely. The occupation
  measure counts the time `0`.
- **Fourier criteria** (12.4, 12.7) use integrals with values in `[0, ∞]`. In 12.4 the integrand is the
  real part of `1 / (1 - r φ)`, for `0 < r < 1`, where `φ` is the characteristic function of the steps. In
  12.7, and in the criterion for symmetric steps after 12.4, `r = 1` and the integrand is `∞` where
  `φ = 1`.
- **Ladder times** take the value `⊤` when the walk has no further record, and the laws of the pairs
  (time, height) only count finite times. Their total mass can therefore be less than `1`.
- **Wiener–Hopf factorization** (12.16) is stated twice: as an identity between sums of measures, and
  with signed measures and their convolution, `SignedMeasure.conv`.
- **Non-arithmetic laws** (`Measure.IsNonArithmetic`) have a support that generates a dense subgroup of
  `ℝ`. This is weaker than the *non-lattice* laws of Chapter 6: a non-arithmetic law may be carried by a
  shifted lattice.
- **Means** that may be infinite are elements of `[-∞, ∞]` (`Measure.extMean`), and the statements assume
  that one of the two parts is finite.
- **The half-line.** Renewal processes and occupation measures are measures on `ℝ`;
  `Measure.futureFrom` gives what is seen after time `t`, as a measure on `[0, ∞)`. Stationarity on the
  half-line (12.19) and the limits of the renewal theorem (12.21) are stated for it.

## Jump-type processes and branching (Chapter 13)

- **Paths of pure jump type** (`IsPureJumpPath`) are constant just after and just before each time, so
  that only finitely many jumps occur before a finite time: explosion is excluded.
- **A measurable diagonal** (`MeasurableEq S`) means that `{(x, y) | x = y}` belongs to the product
  σ-field on `S × S`. Every standard Borel space has this property, as does every subset of one with
  the trace σ-field. It suffices for the first jump and embedded chain theorems (13.2, 13.3).
- **Rate kernels.** `HasRateKernel μ α` says that pure jump-type Markov processes with transition
  semigroup `μ` exist from every state, and that `α` is their rate kernel. The rates are then finite, and
  an absorbing state has rate `0`.
- **Rate kernels on an arbitrary measurable space.** `HasRateKernel` assumes a measurable diagonal.
  Without this hypothesis the first jump need not be an optional time. `HasOptionalRateKernel` asks
  for a process from each state, which may live on its own probability space, with an optional time
  that is almost surely its first jump. The general forms of 13.9, 13.10 and 17.2 use this notion.
  In 13.10 it follows from the representation of the process by its embedded chain.
- **The first jump.** `jumpTime x 1` is the first time the path differs from its initial value, with
  value `⊤` if it never does. `holdingRate` and `HasRateKernel` use the laws on `PureJumpPath S`
  with the trace of the product σ-field. When the σ-field of `S` does not separate points, the first
  jump can be optional on a realization and still have a non-exponential law, depend on the state
  reached and admit no representation by an embedded chain with independent exponential clocks.
- **Embedded chains** (13.3) live on an extension of the probability space, since a process with an
  absorbing state does not carry enough holding times.
- **Synthesis** (13.4) treats a kernel `α` on a space whose one-point sets are measurable, finite at each
  state `x` and with `α x {x} = 0`. It is the rate kernel of a pure-jump Markov process exactly when, for
  every initial distribution, the sum of the holding times is almost surely infinite. The rates are
  computed from the exit time from the initial state.
- **Poisson processes** on the half-line appear as random measures and as counting processes
  (`IsPoissonCounting`); the relation between the two is proved.
- **Compound Poisson processes** (13.8). `IsCompoundPoisson X Y N q c P` requires `X t = Y (N t)`
  almost surely at all times together, for a random walk `Y` of step law `q` and an independent
  Poisson process `N` of positive rate `c`. The initial value of `Y` is arbitrary. On a measurable
  Abelian group with the trivial σ-field, even a deterministic jump at time `1` can have stationary
  independent increments without such a representation on any extension.
- **Bienaymé processes** (`IsBienaymeProcess`), also called Bienaymé–Galton–Watson processes, are Markov
  chains on `ℕ` started from `1`. From `m` individuals, the next generation has the law of the sum of `m`
  independent variables with the offspring law. The construction from an array of numbers of children is
  proved to give one.
- **Binary splitting** (13.16). Individuals are finite words in two letters, and the ancestors at time
  `s` of the population at time `t` are read on this tree.

## Gaussian processes and Brownian motion (Chapter 14)

- **Gaussian processes.** For real processes, Mathlib's `IsGaussianProcess` is equivalent to
  requiring every finite linear combination of values to be Gaussian. Equality of means and
  covariances gives equality in law on the product σ-field when the variables are measurable.
- **Stationary increments** (`HasStationaryIncrements`) mean that the law of `X (s + h) - X s`
  depends only on `h`. Independence of increments (`HasIndepIncrements`) then gives the joint
  laws.
- **Gaussian increment laws** (14.4). `IsGaussianWithIncrementLaws` requires a Gaussian process
  with increment laws `N(b t - b s, a t - a s)`, with continuous `b` and `a` and positive
  semidefinite increments of `a`. In dimension at least `2`, even Brownian increment laws do
  not imply independence. For a process with `X 0 = 0` and continuous paths, both almost surely,
  independent increments are equivalent to these laws with `Cov(X s, X t) = a s - a 0` for `s ≤ t`.
- **Brownian motion.** Mathlib's `IsPreBrownianReal` specifies the finite-dimensional laws.
  `IsBrownianReal` adds almost sure continuity. The starting value is `0` almost surely, and
  one null set suffices for Hölder continuity of every order in `(0, 1/2)` on every bounded set.
  In `IsBrownianVec` the coordinates are real Brownian motions independent as processes.
- **Brownian bridges.** `IsPreBrownianBridgeReal` specifies a centred Gaussian process on
  `[0, 1]` with covariance `min s t - s t`, equivalently the finite-dimensional laws of
  `W t - t W 1` for a Brownian motion `W`. `IsBrownianBridgeReal` adds almost sure continuity.
  The two time changes from Brownian motion in 14.6 give the bridge value `0` at both endpoints.
- **Gaussian Markov processes** (14.7). The covariance criterion for the Markov property uses
  the natural filtration and the convention `0 / 0 = 0`. In the stationary case the covariance
  `a exp(-b |s - t|)` includes `b = ∞`, meaning covariance `0` at distinct times.
- **Brownian motion for a filtration** requires `HasIndepFutureIncrements B 𝓕 P` in addition.
  This means adaptation and independence of the whole process `t ↦ B (s + t) - B s` from `𝓕 s`
  for each `s`. For an adapted process it suffices to check each increment separately.
- **The strong Markov property** (14.11) uses weakly optional times and the σ-field
  `IsWeaklyOptional.rightSpace`, the intersection of the `𝓕_{τ+h}` over `h > 0`. The kernel
  `translateKernel B P` gives at `x` the law of `x + B`. For finite `τ`, `B τ` need only agree
  almost surely with a variable measurable for this σ-field.
- **Maxima and reflection.** `maxProcess X t` is the real supremum on `[0, t]`, with value `0`
  for a path unbounded above there. `reflectedProcess X τ` agrees with `X` up to `τ` and is
  `2 X τ - X t` afterwards. It leaves the path unchanged where `τ = ⊤`.
- **The arcsine law** (`arcsineLaw`, 14.16) is the law of `sin² α` for `α` uniform on `(0, 2π)`.
  Its distribution function on `[0, 1]` is proved to be `(2/π) arcsin √t`.

### Spectral representations (14.19 and 14.20)

- **Mean square continuity.** `IsL2Continuous X P` requires each `X t` to belong to `L²(P)` and
  the map `t ↦ X t` to be continuous in that space. It imposes no condition on the paths. For a
  centred Gaussian process it is equivalent to continuity in probability.
- **Spectral measures.** `HasSpectralMeasure X μ P` requires `P` and `μ` finite, each `X t` in
  `L²(P)` and `cov(X s, X (s + t)) = ∫ exp(itx) μ(dx)` for all real `s` and `t`. Symmetry and
  uniqueness of `μ` follow. For finite `P`, stationarity and mean square continuity suffice for
  existence, even for a process with nonzero mean.
- **Complex white noise.** In `IsComplexIsonormal ζ P` the real and imaginary parts of `ζ` are
  independent as processes and each is isonormal on the same real inner product space. Thus
  `E[ζ h · ζ k] = 0` and `E[ζ h · conj(ζ k)] = 2 ⟨h, k⟩`.
- **Wiener integrals.** `wienerIntegral ζ f` applies `ζ` to the class of `f` in real `L²(μ)`.
  For complex `f`, `complexWienerIntegral ζ f` is `ζ (Re f) + i ζ (Im f)` on the two real classes.
  Both functions give the zero random variable if `f` fails `MemLp f 2 μ`. Linearity of the
  noise holds almost surely for each fixed linear combination.
- **Spectral representation** (14.19). For a centred Gaussian process with spectral measure `μ`,
  the complex noise on `L²(μ)` lives on an extension with projection `π` onto the given space.
  For each `t`, `X t ∘ π = Re ∫ exp(itx) dζ_x` almost surely, with a null set that may depend on
  `t`. Conversely, given the noise and a finite symmetric `μ`, the integral gives the process on
  the space of the noise.
- **Moving averages** (14.20). If `μ` has Lebesgue density `g`, the real kernel `f` in `L²(ℝ)`
  can be chosen before extending the probability space. Mathlib's Plancherel transform `𝓕` uses
  `exp(-2πixs)`, so `f(s) = (2π)⁻¹ᐟ² 𝓕(√g)(-s/(2π))` almost everywhere. The real white noise
  lives on an extension and `X t ∘ π = ∫ f(t - s) dζ_s` almost surely for each fixed `t`.

### Multiple integrals and chaos expansions (14.21 to 14.29)

- **Isonormal processes.** `IsIsonormal ζ P` is a centred Gaussian family `ζ h`, indexed by the
  vectors of a real inner product space `H`, with covariance `⟨h, k⟩`. The space need not be
  complete or separable, and it can have finite dimension.
- **Tensor powers.** `HilbertTensorPower H n` is the completed `n`-fold tensor power of `H`, and
  `pureTensor h` the product of `n` vectors. For `H = L²(μ)` with `μ` σ-finite, it is identified
  with the square-integrable functions of `n` variables. A kernel is an element of this space.
- **The multiple integral** `IsIsonormal.multipleWienerItoIntegral` is the continuous linear map
  into `L²(P)` whose value on a product of vectors is their Wick product (`wickProduct`), a sum over
  the partial pairings of the vectors. For pairwise orthogonal vectors it is the product of the
  coordinates `ζ h`. In infinite dimension this last property determines the map.
- **Symmetric kernels.** `symmetrization` is the orthogonal projection onto the symmetric
  tensors (`IsSymmetricTensor`). On a product of vectors it is the mean over all permutations.
- **Contraction.** `tensorContract n g` is the adjoint of the tensor product with `g` on the right.
  In `L²(μ)` it is the integral against `g` in the last variable.
- **Hermite polynomials.** `Polynomial.hermiteReal n` is monic and orthogonal for the standard normal
  law.
- **Chaos spaces.** `isonormalPolynomialChaos ζ P n` is the closed span in `L²` of the polynomials of
  degree at most `n` in the coordinates, and `isonormalHomogeneousChaos` the one of the multiple
  integrals of order `n`. Both are subspaces of the space `IsonormalL2 ζ P` of the variables that
  are functions of the process `ζ`, up to null sets.
- **Conditioning a chaos expansion** (14.28). The σ-field `supportedGaussianMeasurableSpace μ ζ A`
  is generated by `ζ h` for the `h` that vanish `μ`-almost everywhere off `A`. This is the raw
  σ-field. In `hasSum_kernelIntegral_indicator_condExp`, conditioning multiplies each kernel
  of order `n` by `1_{Aⁿ}`. The series gives the conditional expectation in `L²(P)`.
- **Adapted chaos expansions** (14.29). In `HasProcessChaosExpansion` the last variable `t`
  is time. A process in `L²(λ ⊗ P)` has a progressive representative for the raw Brownian
  filtration exactly when its kernels can be chosen to vanish off `[0, t]ⁿ` for every `t`.
  For a given expansion the support test is almost everywhere for `λⁿ⁺¹`. The representative
  agrees with the original process `λ ⊗ P`-almost everywhere.

## Poisson processes and random measures (Chapter 15)

- **Random measures** (`IsRandomMeasure`) are measurable maps `ξ` into `Measure S`. Finiteness on
  bounded sets is required only almost surely. The intensity is `P.bind ξ`. For a point process
  (`IsPointProcess`), almost surely all bounded measurable sets have integer mass.
- **Poisson processes** (`IsPoissonProcess`) have σ-finite intensity. The definition tests the
  Poisson laws and independence of counts on disjoint measurable sets of finite intensity.
  On a localized space with intensity finite on bounded sets, it suffices to test bounded
  measurable sets. If the space is also standard Borel, `IsPointProcess` follows.
- **Cox processes.** In `IsCoxProcess ξ η P`, the conditional law of `ξ` given the random
  measure `η` is the Poisson law with intensity `η`. The kernel `poissonKernel S` gives `δ₀`
  at measures infinite on some bounded set. In `IsMixedPoissonProcess` the directing measure
  is `α μ` with `α` a finite nonnegative random variable and `μ` finite on bounded sets.
- **Mixed binomial processes** (`IsMixedBinomialProcess`) are also defined by a conditional law.
  Given the count `κ`, the law is that of the sum of `κ` unit masses at independent points of
  law `μ`. On a standard Borel space the sequence of points, independent of `κ`, can be realized
  on an extension.
- **Transforms.** In `IsKernelTransform ζ ξ ν P`, given `ξ`, each point `s` is replaced
  independently by a point of law `ν s`. The result `ζ` must itself be a point process.
  For a probability kernel `ν` between localized standard Borel spaces, a transform exists on
  an extension exactly when `(ξ ω).bind ν` is almost surely finite on bounded sets (15.5).
- **Marking and thinning.** `IsRandomization` uses the transform with kernel `s ↦ δ_s ⊗ ρ_s`.
  `IsThinning` keeps a point `s` if its independent uniform mark on `[0, 1]` is less than `p s`.
  The retention probability may be a measurable function of the point.
- **Dissecting rings** (`IsDissectingRing`, 15.8, 15.9) consist of bounded measurable sets,
  generate the σ-field and contain a superset of every bounded measurable set. The ring need
  not be countable. In Rényi's criterion `HasPoissonLaw` allows mean `0` and excludes mean `∞`.
- **Marked point processes** (`IsMarkedPointProcess`) on `S × T` have marks in `T`. Almost surely
  there is at most one point over each `s`, simultaneously for all `s`. The projection on `S`
  may have infinite mass on bounded sets. `HasIndepMarkedMasses` asks for independence of the
  random measures `ξ (B × ·)` for disjoint bounded measurable sets `B` in `S`.
- **Extended Poisson processes** (`IsExtendedPoissonProcess`) are marked point processes.
  The fixed sites are the `s` with `E ξ ({s} × T) > 0` (`Measure.fixedSites` applied to the
  intensity). The restriction off the fixed sites is Poisson. This restriction and the
  contributions of the individual fixed sites are all mutually independent.
- **Independent increments** of a random measure (`HasIndepMasses`) mean independence of its
  masses on disjoint bounded measurable sets. In the representation by an extended Poisson
  process (15.11) the marks are the sizes of atoms. A set of sizes in `JumpSize` is bounded
  exactly when it stays away from `0`.
- **Time changes** (15.15, 15.16) use a right-continuous, complete filtration. For a
  quasi-left-continuous simple point process with compensator `η` of almost surely infinite
  total mass, the points are mapped by `Measure.clock`, the function `t ↦ η (0, t]`.
  The counting process is evaluated at `Measure.inverseClock`, given by
  `inf {s > 0 | η (0, s] > t}`. The inverse has value `0` when the set is empty.
- **Poisson integrals** (15.20). `HasIntegralInProbability ξ ζ f Z P` requires convergence in
  probability of the elementary integrals `(ξ - ζ) g` to the same real variable `Z` for every
  sequence approximating the measurable function `f` pointwise. The `g` are bounded measurable
  functions with bounded support and `|g| ≤ |f|`. Taking `ζ` to be zero, an independent copy of
  `ξ` or its intensity gives the ordinary, symmetrized or compensated integral, respectively.

## Lévy processes (Chapter 16)

- **Lévy processes** (`IsLevyProcess`) start from `0` almost surely, have stationary independent
  increments and are continuous in probability. No path regularity is assumed. A Lévy process
  for `𝓕` must also satisfy `HasIndepFutureIncrements`, as for Brownian motion.
- **Right continuity and left limits in probability** (`IsCadlagInProbability`) concern limits
  in probability at each fixed time. The limit from the right must be `X t`. No left limit is
  required at `0`. For processes in `ℝ^d` with independent increments this is equivalent to the
  existence of a version with every path càdlàg (16.6).
- **Jump measures.** `jumpMeasure X ω` puts a unit mass at each `(t, ΔX_t)` with `t > 0` and
  `ΔX_t ≠ 0`. In `JumpVector E`, sets bounded away from `0` are exactly the bounded sets.
  For an almost surely càdlàg process in `ℝ^d`, `jumpMeasure X` agrees almost surely with a
  measurable marked point process.
- **Jump intensities** (`Measure.IsJumpIntensity`, 16.3) have no mass at time `0`. On each
  `(0, t]`, the integral of `|x|² ∧ 1` off the fixed sites and the sum of `Measure.siteSpread`
  over the fixed sites must both be finite. For a jump `ξ` at a fixed time, the summand is
  the trace of the covariance of `ξ 1{|ξ| ≤ 1}` plus `P(|ξ| > 1)`.
- **Compensation.** `IsCompensatedJumpIntegral` includes all jumps of norm greater than `1`
  without centering. For the compensated part one takes all jumps of norm at most `1` at
  finitely many fixed sites and those with `r < |x| ≤ 1` off the fixed sites. As the finite set
  increases to cover all fixed sites and `r ↓ 0`, the sums must converge in probability at each
  time to a process with almost surely càdlàg paths.
- **The Lévy–Itô representation** (`IsLevyItoRepresentation`, 16.2) writes `X t` as `t b + σ B t`
  plus the jump integral of a Poisson process of intensity `λ ⊗ ν` independent of the Brownian
  motion `B`. One null set serves all times. The law of `X 1` determines `(σ σᵀ, b, ν)`, the
  characteristic triple of Chapter 7.
- **Independent increments without stationarity** (16.3). `IsAdditiveDecomposition` uses a
  deterministic càdlàg drift, a continuous centred Gaussian process with independent increments
  and the jump integral of an independent extended Poisson process `η`. By definition `η` agrees
  almost surely with `jumpMeasure X`.
- **Nondecreasing processes** (`IsMonotoneRepresentation`, 16.3) have a coordinatewise
  nondecreasing drift and an uncompensated sum of jumps. The point process in this representation
  is the jump measure almost surely exactly when the drift is continuous. Uniqueness assumes
  that it is the jump measure, as in the first part of the theorem.
- **Subordinators** (`IsSubordinator`) are real Lévy processes nonnegative almost surely at each
  fixed time. In `IsKilledSubordinator` the underlying process has almost surely nondecreasing
  right-continuous paths. The killed process equals `∞` from an independent exponential time
  onwards, with killing time `∞` almost surely at rate `0`.
- **Extended subordinators** (`IsExtendedSubordinator`) require the subordinator and killing
  time on the given space. The characterization by conditional increment laws (16.13) tests these
  laws only where the process is still finite. It assumes a uniform variable independent of the
  process, or allows an extension of the space.
- **Stability** is expressed by equality in law of processes. For every `r > 0`,
  `IsStrictlyStable` requires `X (r t)` to have the law of `r^(1/p) X t` as a process in `t`.
  `IsWeaklyStable` allows an added drift `b t` depending on `r`. The Lévy property and `p > 0`
  are separate hypotheses.
- **Compound Poisson processes** (`IsCompoundPoissonProcess`, 16.15) are Lévy processes with
  almost surely càdlàg paths and a prescribed compound Poisson law at time `1`. For a process
  `X` of Chapter 13 with rate `c` and jump law `q`, this applies to `X - X 0` with characteristic
  measure `c q`.

### Couplings and tangential processes (16.14 to 16.24)

- **Uniform coupling** (16.14, 16.16, 16.17). The almost surely càdlàg copies `W n` live on
  an extension of the space of the limit `X`. `IdentDistrib` compares whole paths with the
  product σ-field, and `runningSup` tests uniform convergence in probability to the pulled-back
  `X` on each `[0, t]`. In 16.17 the copied process is `t ↦ Sⁿ(Nⁿ(k_n t))`, with the walk
  started at `0` and an independent Poisson clock of rate `1`.
- **Local characteristics.** `IsLocalCharacteristics 𝓕 P X ν C A` relates a semimartingale
  in `ℝ^d` to a triple for `𝓕`. The random measure `ν` compensates a marked random measure
  agreeing almost surely with `jumpMeasure X`. The entries of `C` are the covariations of
  the coordinates of the continuous local martingale part. The predictable part of locally
  integrable variation in the canonical decomposition of `X_t - X_0 - largeJumpSum X t`
  is `A_t`.
- **Fixed jumps.** `largeJumpSum X t` sums the jumps of Euclidean norm strictly greater
  than `1` on `(0, t]`. Under the usual conditions, almost surely for every `t`,
  `ΔA_t = (ν ω).siteMean t = ∫_{|x| ≤ 1} x ν(ω,{t} × dx)`. Thus the drift may jump.
  For a quasi-left-continuous process the compensator almost surely has no time atoms
  and the drift is almost surely continuous.
- **Tangency.** `IsTangential` requires a common triple for both processes with the same
  filtration. `IsWeaklyTangential` allows two filtered probability spaces and requires
  equality in law of the triples. `characteristicTriple` packages the measure and the two
  paths as one random element, with the product σ-fields on the paths. Neither relation
  compares initial values.
- **Conditionally independent increments.** `HasCondIndepIncrements` tests successive
  increments along every finite nondecreasing list of times given a single σ-field.
  In 16.20 the tangential process `Y` starts at `0` almost surely on a standard extension
  with filtration `𝓖`. Given the pulled-back triple, `Y` has conditionally independent
  increments and is conditionally independent of the original space. The triple still
  serves for `Y` in a larger filtration `𝓗` in which it is known at time `0`.
- **The Cox and Brownian construction** (16.21). In `IsCoxBrownianConstruction`, `M` is
  a continuous local `𝓕`-martingale with quadratic variation `V`. The `𝓕`-compensator `η`
  of the random measure `ξ` almost surely has no time atoms. Given `η`, the Cox process
  `ζ` directed by `η` is conditionally independent of `𝓕_∞`. The Brownian motion `B` is
  independent of `(ζ, 𝓕_∞)`.
- **The enlarged filtration.** `jointPast` adds to `𝓕 t` the restriction of `ζ` through `t`
  (`timePast`) and the values of `clockedProcess B V` through `t`. The filtration `𝓖` lies
  between this filtration and its right-continuous version. For `𝓖`, both `ξ` and `ζ` have
  compensator `η` and, if `𝓕` is complete, `B ∘ V` is a continuous local martingale with
  quadratic variation `V`. The existence theorem supplies the construction on a standard
  extension.
- **Local symmetry** (`IsLocallySymmetric`) requires zero drift and almost sure invariance
  of `ν` under `(t, x) ↦ (t, -x)`. Under the usual conditions this is tangency of `X` and
  `-X`. The comparison theorems use locally symmetric processes in `ℝ^d` or nondecreasing
  real processes, written with one coordinate for tangency.
- **Moderate growth.** `NNReal.HasModerateGrowth φ c` requires `c > 0` and a continuous
  nondecreasing `φ` on `[0, ∞)` with `φ 0 = 0` and `φ (2 x) ≤ c φ x`.
  `NNReal.monotoneExtension` gives `φ` at `∞` its supremum over finite arguments.
  The constants comparing the expectations of `φ(X*)` and `φ(Y*)` depend only on `c`.
- **Maxima.** `totalSup X` is `sup_t ‖X_t‖` in `[0, ∞]`. In 16.22 the initial values must
  agree almost surely, and in 16.24 equality of their laws suffices. The tail comparison
  in 16.23 (ii) assumes both processes start at `0` almost surely. Part (i) compares the
  largest jumps of arbitrary tangential processes.

## Feller processes (Chapter 17)

- **Feller semigroups** (`IsFellerSemigroup`) act by positive contractions on real `C₀(S)`.
  The state space `S` is locally compact, second countable and Hausdorff. At time `0` the
  definition asks only for pointwise convergence. Strong continuity is proved in 17.6.
- **Killing.** The semigroup may lose mass. The probability kernels of `HasFellerKernels` put
  the lost mass at the absorbing point `∞` of `OnePoint S`, where functions in `C₀(S)` are
  extended by `0`. The point is isolated if `S` is compact.
- **Conservativeness** (`IsConservativeSemigroup`) means that for each `t` and `x` the supremum
  of `T_t f(x)` over `f ≤ 1` in `C₀(S)` is `1`. On a compact space this says `T_t 1 = 1`.
- **Generators** (`semigroupGenerator`) are Mathlib's `LinearPMap`, linear maps with a domain.
  The domain consists of the `f` for which `(T_h f - f) / h` has a norm limit as `h ↓ 0`.
  For Feller semigroups this agrees with the book's definition by resolvents (17.4).
- **Smooth test functions.** In `ZeroAtInftyContinuousMap.smoothSubmodule` the function and all
  its derivatives vanish at infinity. The smaller class `smoothCompactSupport` requires compact
  support. In 17.24 the inclusion of this class in the domain is a separate hypothesis from
  locality (`LinearPMap.IsLocalOnSmooth`).
- **Feller processes** (`IsFellerProcess`) are specified by their transition kernels relative
  to a filtration. The initial law may charge `∞`. There is no assumption on the paths.
- **Canonical paths** (`FellerPath S`) are càdlàg in `OnePoint S`. If either `X_t` or `X_{t-}`
  is `∞`, the path stays at `∞` from `t` on, with `X_{0-} = X_0`. The first such time is
  `terminalTime`, equal to `⊤` if there is none.
- **Canonical laws.** In `IsFellerFamily T Q`, `Q` is the kernel `x ↦ P_x` on the space of
  paths with the trace of the product σ-field. The law for initial distribution `ν` is
  `ν.bind Q`. The filtration `fellerFiltration` is right-continuous and uncompleted (17.17).
  Predictable times in 17.29 use `completedFellerFiltration` for this law.
- **Exit times** (`escapeTime h`, 17.22) use the closed ball of radius `h > 0` about the
  starting point in `S`. Killing counts as an exit. The value is `⊤` if there is no exit.

### Limits of Feller processes and of Markov chains (13.20, 17.25 and 17.28)

- **Feller paths** in 17.25 and 17.28 are elements of `CadlagMap ℝ≥0 (OnePoint S)` with
  the Skorohod topology. The added point `∞` is the absorbing cemetery, isolated if `S`
  is compact. The path type supplies the càdlàg hypothesis, which `IsFellerProcess` alone
  does not impose.
- **Convergence for all initial laws** (17.25). `FellerPathsTendstoFrom A Tn T` quantifies
  over all càdlàg Feller processes `X n` and `Z` with semigroups `Tn n` and `T`, on arbitrary
  filtered probability spaces which may differ. All must start in `A` almost surely.
  Whenever the initial laws converge to that of `Z 0` on `OnePoint S`, the path laws must
  converge to that of `Z`. For measurable `A` it suffices to test the canonical laws.
- **Markov chains** (17.28). `MarkovChainPathsTendstoFrom A κ h T` asks for the same
  implication for all chains `Y n` in `S` with one-step kernels `κ n` and all càdlàg Feller
  limits with semigroup `T` started in `A` almost surely. For each `n`, almost surely at
  all times together, `X n ω t = (Y n ⌊t / h n⌋₊ ω : OnePoint S)`. The limit theorems
  take positive steps `h n → 0`. The restriction to `A` concerns only the limit.
- **Starting points.** With `A = Set.univ` the limiting initial law may charge `∞` in
  both theorems, even for chains which stay in `S`. With `A = Set.range ((↑) : S → OnePoint S)`
  the limiting initial law is carried by `S`. For compact `S` the two tests are equivalent
  in both theorems.
- **Generators.** In 17.25 `LinearPMap.ApproximatedOn` requires for each `f` in a core of
  the limiting generator `A` functions `f_n` in the domains of `A_n` with `f_n → f` and
  `A_n f_n → A f` in norm. In `tfae_tendsto_markovChain` the transition operators `U n`
  preserve `C₀(S)` and `A_n = (U n - I) / h n` there. For arbitrary probability kernels,
  `tfae_tendsto_markovChain_of_kernel` uses bounded measurable `f_n` and uniform convergence
  on all of `S`.
- **Bienaymé processes** (13.20). `tendstoInDistribution_bienayme_div` uses
  `HasTransitionKernels` with powers of `bienaymeKernel ν` and a separate initial condition
  `X n 0 = n` almost surely. The common offspring law has mean and variance `1`.
  The rescaled path is `Y n ω t = (X n ⌊n * t⌋₊ ω : ℝ) / n`, almost surely for all `t`,
  with value zero for `n = 0`.
- **The diffusion limit** is the sole coordinate of any weak solution of `dZ = √Z dB`
  started at `1`, viewed as a real càdlàg path. In `IsSDESolution` the coefficient is
  `scalarDiffusion Real.sqrt` and the drift is zero. The solution stays nonnegative
  almost surely, and `4 Z` solves `dR = 2 √R dB` with initial value `4`.

## Continuous stochastic calculus (Chapter 18)

- **The usual conditions** in the integration theorems are `𝓕.IsRightContinuous` and
  `𝓕.IsCompleteFor P`. The latter includes completeness of the probability space and puts
  all its null sets in `𝓕 0`.
- **Continuous local martingales** (`IsContinuousLocalMartingale`) have continuous paths
  almost surely. As in Chapter 10, the initial value need not be integrable.
  The class `IsL2BoundedContinuousMartingale` of 18.4 requires `M_0 = 0` almost surely.
- **Continuous semimartingales** (`IsContinuousSemimartingale`) are adapted and have a
  decomposition `X = M + A` into a continuous local martingale and an adapted process of
  locally finite variation, almost surely continuous with `A_0 = 0`. Equality and uniqueness
  are up to indistinguishability (`Indistinguishable`), with one null set for all times.
- **Covariation.** For continuous local martingales, `IsCovariation 𝓕 P M N C` says that
  `M N - C` is a local martingale and that almost surely `C` is continuous, starts at `0` and
  has locally finite variation. The choice `covariation 𝓕 P M N` has these path properties
  for every outcome. `IsSemimartingaleCovariation` uses the local martingale parts.
- **Step processes** (`StepProcess`) have finitely many steps on intervals `(τ_k, τ_{k+1}]`.
  The optional times may be infinite and the coefficients, measurable at `τ_k`, unbounded.
  `StepProcess.IsElementary` requires fixed times and a uniformly bounded process.
- **Integrands.** For `X = M + A`, `IsSemimartingaleIntegrand` is the class `L(X)` of
  progressive processes `V` for which `∫ V² d[M]` and `∫ |V| |dA|` are almost surely finite
  on every `(0, t]`. The Stieltjes integral `finiteVariationIntegral V A` is computed path
  by path on this interval, so the value of `V` at `0` plays no role.
- **Stochastic integrals** are relations with the integrator first. In
  `IsStochasticIntegral 𝓕 P M V I`, the integral `I = V · M` is a continuous local martingale
  starting at `0`, characterized by `[I, N] = V · [M, N]` for every continuous local martingale
  `N`. For `V ∈ L(X)`, `IsSemimartingaleIntegral 𝓕 P X V Y` gives `Y = V · M + V · A`.
- **Extended integrands** (`IsExtendedSemimartingaleIntegrand`) are jointly measurable
  processes that agree with a member of `L(X)`, almost surely, almost everywhere for
  `d[M] + |dA|` (`integratorMeasure`). The same integral relation uses this representative.
- **Local calculus** (18.19). `IsContinuousSemimartingaleBefore` on `[0, ζ)` uses processes
  stopped at optional times announcing `ζ`. For exit from an open set `D`, `approachTime`
  takes the minimum of `n` and the first time the distance to `Dᶜ` is at most `1/n`,
  with `n = 1, 2, …`.
- **Complex covariation** (`IsComplexCovariation`) is bilinear over `ℂ`, without conjugation.
  In particular `[X + iY] = [X] - [Y] + 2i[X, Y]`.
- **The Fisk–Stratonovich integral** `IsStratonovichIntegral 𝓕 P Y X Z` means that
  `Z = X · Y + [X, Y] / 2`, up to indistinguishability.
- **Time changes** (`IsFiniteTimeChange`) are families of finite optional times, nondecreasing
  and right-continuous for every outcome. `IsTimeChangeContinuous` requires almost surely
  that `X` be continuous and constant on each `[τ_{s-}, τ_s]`, including `[0, τ_0]`.

## Brownian calculus (Chapter 19)

- **Brownian motion for a filtration** (`IsFiltrationBrownianReal`, `IsFiltrationBrownianVec`)
  is adapted. For each `s`, the whole process of increments `B_{s+t} - B_s` is independent of
  `𝓕 s`. The vector version uses `EuclideanSpace`.
- **The complete induced filtration** (`IsCompleteInducedFiltration`) on a complete space
  adds all ambient null sets to the σ-field generated by the process up to each time.
  For Brownian motion, right-continuity follows. The representation in 19.11 assumes almost
  surely right-continuous paths of the local martingale.
- **Standard extensions.** In `IsStandardExtension 𝓕 𝓖 P`, `𝓖 t` contains `𝓕 t` and is
  conditionally independent of `𝓕_∞` given `𝓕 t`. On a new space, `IsStandardExtensionBy`
  applies this to the filtration pulled back by a surjective measure-preserving map.
  The larger filtration is right-continuous and complete.
- **Isotropy** (`IsIsotropicWithRate`) means that the coordinates of a continuous local
  martingale have zero mutual covariations and the same quadratic variation `C`.
  The rate is `C` itself. The inverse clock `inverseRate C s` is `inf {t ≥ 0 | C_t > s}`,
  with value `⊤` if the level is never exceeded.
- **Brownian bridges** (`IsFiltrationBrownianBridge`) are adapted and almost surely start
  at `0` and vanish from time `1` on. For each `t < 1` the centred and rescaled future
  `bridgeFuture` is a standard bridge independent of `𝓕 t`.
- **Integrals at an endpoint.** `IsTerminalIntegral` takes the almost sure limit at infinity
  of a finite sum of stochastic integrals. `IsImproperIntegral` takes a limit in probability
  as `t ↑ T` for finite `T > 0`. For the bridge in 19.10 the integral need only exist on
  `[0, 1)`.
- **Conditional laws** (19.14, 19.15). `IsConditionallyPoisson` uses the conditional Laplace
  functional and `IsConditionallyCenteredGaussian` the conditional characteristic functions
  of finite subfamilies. `HasConditionalLaw` uses conditional probabilities, with a null set
  that may depend on the event. For a probability kernel it agrees with `HasCondDistrib`.
- **Local densities.** `IsLocalDensity 𝓕 P Q Z` means that `Z` is adapted and, for each
  finite `t`, `Z_t ≥ 0` almost surely for `P` and `Q = Z_t · P` on `𝓕 t`. It imposes no path
  regularity. For probability measures, completeness of `𝓕` for `P` then implies `Q ≪ P` on
  the whole σ-field.
- **The Girsanov transform** (`girsanovTransform M Z C`, 19.20) is `M - Z⁻¹ · C`, with
  `C = [M, Z]` computed under `P`. The integral is pathwise and `0⁻¹ = 0`. The version
  without completeness assumes continuity of `M`, `Z` and `C` and locally finite variation
  of `C` for every outcome.
- **Cameron–Martin shifts** (19.23). `IsCameronMartinDensity f h` means that
  `h_t = ∫_0^t f_s ds` with `f` measurable and locally square-integrable. Equivalence of laws
  is tested at each finite time in the raw filtration `Filtration.pathInduced`. The stochastic
  integral in the density uses its completion.
- **Iterated Itô integrals** (19.16). `orderedKernel f` is `n!` times the symmetrization of
  `f` on `x₀ < ⋯ < xₙ₋₁`, and zero elsewhere. `IsIteratedItoIntegral` relates a random
  integrand to a terminal value, integrating the first variable over the half-line first.
  At each step the progressive representative agrees `P`-almost surely for almost every
  tuple of times, and the section integral is required for almost every remaining tuple.
  At order zero the relation is equality `P`-almost surely, with no integration.
- **The integrand of a chaos series** (19.17). In `IsTerminalIntegral` the value of the
  terminal integral is the sum of the positive-order chaoses. The progressive integrand
  is the sum in `L²(λ ⊗ P)` of `IsKernelIntegralProcess` versions formed by fixing the last
  variable of each `orderedKernel`. The section series gives the integrand in `L²(P)` for
  Lebesgue-almost every time.

## Semimartingales and stochastic integration (Chapter 20)

- **Semimartingales** (`IsSemimartingale`) are adapted, with `X = M + A` up to
  indistinguishability. The local martingale `M` and the adapted process `A` of locally
  finite variation have càdlàg paths almost surely, with `A_0 = 0` almost surely.
  The decomposition need not be unique.
- **Special semimartingales** (`IsSpecialSemimartingale`) admit such a decomposition with
  `A` predictable and of locally integrable variation. This decomposition is unique up to
  indistinguishability under the usual conditions.
- **Predictability** (`IsPredictableProcess`) means indistinguishability from a process
  measurable for the predictable σ-field. In `IsLocallyBoundedPredictable`, for each time
  `τ_n` of a localizing sequence, a constant bounds the process almost surely on `(0, τ_n]`.
  No bound is required at `0`.
- **Local square integrability.** `IsLocalL2Martingale` requires the stopped processes
  themselves to be martingales bounded in `L²`, with almost surely càdlàg paths. In particular
  `M_0` must be square-integrable, though it may be nonzero.
- **Covariations.** `IsOptionalCovariation` defines `[X, Y]` by integration by parts with
  left limits (`leftLimProcess`), with `X_{0-} = X_0`. `IsPredictableCovariation` defines
  `⟨M, N⟩` as the signed compensator of `M N`. For a compensated Poisson process
  `M_t = N_t - c t` with increments independent of the past, `[M] = N` and `⟨M⟩_t = c t`.
- **Martingale integrands** are predictable. For local `L²`-martingales,
  `IsPredictableL2Integrand` requires `V² · ⟨M⟩` to be finite at all finite times almost
  surely. For càdlàg local martingales, `IsPredictableMartingaleIntegrand` requires
  `√(V² · [M])` to be locally integrable.
- **The semimartingale integral** `IsPredictableIntegral 𝓕 P X V Y` uses a locally bounded
  predictable `V`. It gives `Y = V · (M - M_0) + V · A` for a decomposition in which
  `M - M_0` is a local `L²`-martingale. Under the usual conditions the choice has no effect,
  and for continuous `X` this agrees with the integral of Chapter 18.
- **The Doléans exponential** (`doleansExponential X Q`, 20.8) uses the continuous part of
  `Q = [X]` in the exponent. The product over jumps vanishes from the first jump of size
  `-1` on. The equation `Z = 1 + Z_- · X` is proved for `X_0 = 0` almost surely.
- **Change of measure.** `IsDensityProcess` adds almost surely càdlàg paths under `P` to
  `IsLocalDensity`. In 20.9 the drift uses `1 / Z_-` and `⟨M, Z⟩`. The weaker completeness
  condition `Filtration.IsCompleteOnFiniteHorizons` puts in `𝓕 0` all subsets of countable
  unions of null events from finite times.
- **Pure discontinuity** (`IsPurelyDiscontinuousSemimartingale`) concerns only the local
  martingale part. Even an adapted continuous process of locally finite variation qualifies.
  `IsContinuousMartingalePart` gives a continuous local martingale starting at `0`, whereas
  `finiteVariationContinuousPart` subtracts the jumps of a path and keeps its initial value.
- **Quasimartingales** (`IsQuasimartingale`) are adapted, integrable at each time and almost
  surely right-continuous. Their `quasiVariation` must be finite over the whole half-line.
  Each sum ends with `E |X_{t_n}|`, as if `X_∞ = 0`. `IsLocalQuasimartingale` tests the
  stopped processes after subtracting `X_0`.
- **Stochastic integrators** (20.22) are tested on the elementary processes of Chapter 18.
  The norm is the essential supremum of `totalSup` over outcomes, where `totalSup` takes
  the supremum of the absolute value over all times. The integrals are tested at each
  fixed positive time.

## Malliavin calculus (Chapter 21)

- **The Gaussian space.** `ζ` is an isonormal process on a real Hilbert space `H`, as in Chapter 14.
  `MemGaussianLp ζ ξ p P` says that `ξ`, real or with values in a normed space, is in `Lᵖ` and is
  almost surely equal to a function that is measurable for the σ-field generated by `ζ`.
- **Smooth variables** (`IsSmoothCylinder`) are the functions `f (ζ h₁, …, ζ hₙ)` with `f`
  continuously differentiable and bounded first partial derivatives. The function `f` need not be
  bounded, and `n = 0` gives the constants.
- **The derivative as a relation.** `HasMalliavinDerivative ζ P p ξ U` says that `U` is the
  derivative of `ξ` in `Lᵖ`: the pair `(ξ, U)` is a limit in `Lᵖ` of pairs formed by a smooth
  variable and its derivative. So `ξ` is in the domain if there is such a `U`, which is then unique
  up to a null set.
- **The rules that characterize the derivative** (`SatisfiesMalliavinAxioms`, 21.1) are: a closed
  linear relation, a unique value up to null sets, the value `h` for `ζ h`, and the chain rule for
  differentiable functions with bounded first partial derivatives. The derivative is the smallest
  relation with these properties.
- **Derivatives with values in a Hilbert space** `K` (`HasMalliavinDerivativeHilbertValued`) are
  random elements of the completed tensor product of `H` and `K`.
- **The divergence** (`HasDivergence ζ P Y γ`) is defined by duality: `E ⟨Dξ, Y⟩ = E (ξ γ)` for
  every `ξ` in the domain of the derivative in `L²`. Both `Y` and `γ` belong to the Gaussian `L²`
  spaces, and `γ` is unique up to a `P`-null set.
- **Processes.** For `H = L²(μ)`, `IsLpProcessVersion` relates a random element of `L²(μ)` to a
  process in `L²(μ ⊗ P)`, jointly measurable up to a null set for the time σ-field and the σ-field
  of `ζ`. `HasMalliavinDerivativeProcess ζ P ξ U` says that the process `U` represents the
  derivative of `ξ`. In `MemMalliavinSobolevProcess ζ P X Y W`, for `μ`-almost every `s` the process
  `t ↦ W t s` represents the derivative of `X s`.
- **Part of the noise.** `supportedGaussianMeasurableSpace μ ζ A` is the σ-field generated by the
  `ζ h` for the `h` that vanish outside `A`. The one for the complement of `A` is
  `complementaryGaussianMeasurableSpace`.
- **Local derivatives.** `HasLocalMalliavinDerivative` asks for measurable sets that increase to a
  set of probability one, and on each of them for a pair of the `L¹` relation equal to `(ξ, U)`
  almost surely.
- **Weak convergence** (`TendstoWeaklyInGaussianLp`, 21.6) tests against all the elements of the dual
  exponent that are functions of `ζ`. That the sequence and its limit are in `Lᵖ` is part of the
  definition, and `1 ≤ p < ∞`.
- **Kernel symmetry.** `IsSymmetricKernel` asks for invariance almost everywhere for `μⁿ`
  under each permutation. `IsInitSymmetricKernel` uses `μⁿ⁺¹` and tests only permutations
  that fix the last variable. `symmetrizedKernel` is the pointwise average over all
  permutations, with weight `1/n!` for a kernel of order `n`.
- **Multiple integrals of kernels.** For σ-finite `μ`, `tensorOfKernel` sends the `L²(μⁿ)` class
  of a kernel to the completed tensor power of `L²(μ)`. `IsIsonormal.kernelIntegral` takes this
  tensor to an element of `L²(P)`. Both functions return the junk value `0` when the kernel
  fails `MemLp` for `μⁿ`. For a square-integrable kernel, the integral depends only on its
  symmetrization, and its squared norm is `n!` times the squared norm of that symmetrization.
- **Processes of multiple integrals.** `IsKernelIntegralProcess` relates a kernel to a process
  `Z` in `L²(μ ⊗ P)`, jointly measurable up to a null set for the time σ-field and the σ-field
  of `ζ`. For `μ`-almost every `t`, `Z t` agrees `P`-almost surely with the integral of the
  section obtained by fixing the last variable at `t`. Versions agree `μ ⊗ P`-almost everywhere.
- **Derivatives of multiple integrals** (21.7). For a symmetric kernel `f` of order `n + 1`, the
  formula `D_t ζⁿ⁺¹ f = (n + 1) ζⁿ f(·, t)` holds in `L²(μ ⊗ P)`. A section of the given kernel at
  an exceptional `t` need not be square integrable. One can choose an almost everywhere equal,
  measurable, everywhere symmetric kernel with every section square integrable and a jointly
  measurable derivative version for which the formula holds `P`-almost surely for each `t`.
- **Process chaos expansions.** `HasProcessChaosExpansion` relates a process to its family of
  kernels. The sum of the section integrals converges in `L²(μ ⊗ P)`, and each kernel of order
  `n + 1` is unique up to a `μⁿ⁺¹`-null set. Its contribution to the squared norm of the
  process is `n!` times its squared `L²(μⁿ⁺¹)` norm.
- **Divergence of a chaos term** (21.15). The divergence of an order `n` process of integrals
  uses the multiple integral of order `n + 1`, symmetrized in all variables including time.
  The domain condition is summability of `(n + 1)!` times the squared norms of these fully
  symmetrized kernels. The divergence series sums in `L²(P)`.
- **Commutation with the divergence** (21.20). Write `W t s` for `D_t X_s` and `G t` for the
  divergence of `s ↦ W t s`, assumed to exist for `μ`-almost every `t`, with `G` in `L²(μ ⊗ P)`.
  Then `X + G` represents `D(D* X)` in that space. One can change `W t`, `G t` and `X t` on a
  `μ`-null set of times so that the divergence exists for every `t` and the sum gives a derivative
  version square integrable at every `t`.
- **Chaos projections.** `chaosProjection` acts on all of `L²(P)`, and
  `isonormalChaosProjection` acts on `IsonormalL2 ζ P`, the space `L²(ζ)`. They agree in
  `L²(P)` on inputs from `L²(ζ)`. In that subspace the sum of the projections is the input,
  and the projection of order zero is the constant expectation.
- **Ornstein–Uhlenbeck fields.** `IsOrnsteinUhlenbeckField` describes a centred real Gaussian
  family indexed by `(t, h)` with `t ≥ 0` and covariance `exp(-|t - s|) ⟨h, k⟩`.
  The field has real coordinates indexed by `H`, and the predicate imposes no path regularity.
- **The semigroup and its transitions.** `ornsteinUhlenbeckSemigroup` is defined on `L²(ζ)`
  by the sum of `exp(-n t) Jₙ ξ`, which converges in `L²(ζ)` for each input `ξ`.
  `IsOrnsteinUhlenbeckTransition` tests the conditional expectation of `f(X_t)` given `ζ`
  for each measurable `f` on the product space `ℝ^H` representing the input at `ζ`.
  The tested equality is `P`-almost sure for each time and each test. The identification with
  the semigroup uses measurable coordinates of `ζ` and `X 0 h = ζ h` almost surely for each `h`.
- **The generator.** `ornsteinUhlenbeckGenerator` is a linear map on the domain where
  `(T_t ξ - ξ)/t` converges in `L²(ζ)` as `t` decreases to `0`. It acts by `-n` on chaos
  of order `n`, and for complete `H` it is `-D*D` with its domain. In orthonormal cylinder
  coordinates the formula in 21.26 has second-order term `Δf` and drift term `-x · ∇f`.
  `HasOrnsteinUhlenbeckGenerator` relates two random variables whose `P`-almost sure classes
  form a pair in the graph.
- **Second derivatives.** `HasSecondMalliavinDerivative` relates `ξ`, its first derivative `U`
  and the derivative of `U`, all at the same exponent `p`. The last differentiation is in the
  first factor of the completed `H ⊗ H`. The second derivative uses the `Lᵖ(P)` norm of a
  tensor-valued random element.
- **Derivatives of Itô integrals** (21.29). On `[0, 1]`, the stochastic integral uses the
  completed Brownian filtration and the completed measure. The progressive integrand version
  agrees with the given integrand almost everywhere for time times probability. The formula
  for `D_s J_t` is stated for each fixed `t`, for almost every `s` and almost surely.

## Brownian embeddings and approximation (Chapter 22)

- **Brownian motion with optional times** (`IsBrownianWithOptionalTimes`) uses one filtration for
  the Brownian motion and all the times. It may be larger than the natural filtration. The times
  are finite and satisfy `0 = τ 0 ≤ τ 1 ≤ ⋯` for every outcome.
- **Two-point laws.** For `a ≤ 0 ≤ b`, `Measure.centeredTwoPoint a b` is the unique law on `{a, b}`
  with mean `0`. Its value is `δ_0` whenever `a < 0 < b` fails.
- **Hitting two random levels** (22.5). `pairHittingTime` takes the infimum over `t ≥ 0` at which
  either level is hit, with value `⊤` for the empty set. The filtration is generated by the levels
  at time `0` and the process up to time `t`. Optionality holds in this filtration if every
  path is continuous. For almost surely continuous paths it holds in the completed filtration.
- **Càdlàg paths** (`CadlagMap T E`) carry the σ-field generated by the evaluations. For real paths
  on `[0, 1]` it contains every open ball for the uniform norm and is strictly smaller than the
  Borel σ-field of that norm. `CadlagMap.locallyUniformTopology` gives uniform convergence on
  compact sets.
- **Convergence in distribution for the locally uniform topology**
  (`TendstoLocallyUniformlyInDistribution`) tests expectations of bounded real functionals
  continuous for this topology and measurable for the evaluations. In 22.9 a measurable functional
  may be unbounded. It need only be continuous at almost every Brownian path for the uniform norm.
- **Path functionals on `[0, 1]`** (22.12). `CadlagMap.firstMaximumTime` counts a maximum reached
  by a left limit, with `x(0-) = x(0)`. `CadlagMap.lastOppositeTime` takes the supremum over `t`
  with `x(t) x(1) ≤ 0` or `x(t-) x(1) ≤ 0`, and is `0` for the empty set. Including left limits
  gives a measurable functional that agrees with the book's on continuous paths.
- **Renewals.** `renewalCountingProcess X t` counts the indices `n ≥ 0` with `X n ≤ t`, including
  the first renewal and counting coincident renewals separately. An infinite count gives `0`.
  In 22.14 the normalization by `σ √r` assumes a positive spacing variance `σ²`. With `√r` alone
  the limit is `σ B`, also for `σ = 0`.
- **Empirical distribution functions** (`empiricalCDF`, 22.15) use the first `n` observations.
  The Brownian bridges for different `n` live on one extension. Their joint law is unspecified,
  and the common distribution function of the observations need not be continuous.
- **Martingale embeddings** (`IsSkorohodEmbedding`, 22.16) require `M n = B (τ n)` almost surely
  for all `n` together. The conditional moments of `Δτ` are taken given the past of `(M, τ)`.
  Those of `ΔM` are taken given the past of `M` alone. Both may be infinite.
- **Discrete variations.** `discreteQuadraticVariation` sums the squares of the increments from
  step `1` on. `discretePredictableVariation` sums their conditional expectations given the past
  in the specified filtration, in `[0, ∞]`. Neither includes the initial value.
- **Time changes.** `clockTimeChange C M t` sums `ΔM_k` with `C_k ≤ t` in index order.
  At and beyond a finite limit of the clock this gives `lim_k M_k - M_0` when the limit exists.
  The approximation in 22.17 only uses increments and allows an arbitrary initial value.

## Convergence of processes and random measures (Chapter 23)

- **Continuous paths** form Mathlib's `C(T, S)` with the compact-open topology, which gives uniform
  convergence on compact sets. For continuous paths on `ℝ≥0` with values in a separable metric
  space, convergence in distribution here agrees with `TendstoLocallyUniformlyInDistribution`
  after passage to càdlàg paths.
- **Relative compactness in distribution** (`IsRelativelyCompactInDistribution`) means that every
  sequence in the family has a subsequence converging in distribution. The limit with law `ν` is
  the identity on `(S, ν)`. Tightness is `IsTightMeasureSet` applied to the set of laws.
- **Finite-dimensional convergence** (`TendstoInFiniteDimDistribution`) takes a set `A` of times.
  In 23.5 it suffices to take `A` dense, together with the condition on the modulus of continuity.
  `modulusOfContinuityOn K x h` uses pairs of points of `K` at distance at most `h`.
- **The moment criterion** (23.7) for continuous processes on `ℝ^d` with values in a separable
  complete metric space assumes tightness at each point of a dense set. Tightness at the origin
  alone suffices under the same moment bound if the state space has compact closed balls.
- **The vague topology** on `BoundedlyFiniteMeasure S` uses bounded continuous nonnegative functions
  with bounded support (`IsVagueTestFunction`). In the metric setting boundedness is for the metric,
  and the support need not be relatively compact. When the bounded sets are the relatively compact
  ones, as in 23.23, convergence agrees with `Measure.TendstoVaguely`.
- **Random measures** (`IsRandomMeasure`) are measurable maps into `Measure S`, almost surely finite
  on bounded sets. `Measure.boundedlyFiniteVersion` replaces a measure failing this condition by
  `0`. For a *bounded* random measure the total mass is almost surely finite, and
  `Measure.finiteVersion` replaces a measure of infinite mass by `0`.
- **Convergence in law** of random measures is weak convergence of their laws on
  `BoundedlyFiniteMeasure S` with the vague topology (`TendstoInLawVague`), or on `FiniteMeasure S`
  with the weak topology (`TendstoInLawWeak`). The corresponding tightness conditions are
  `IsVaguelyTight` and `IsWeaklyTight`.
- **Tests for convergence in law.** `TendstoInLaw` uses expectations of bounded continuous real
  functions. For almost everywhere measurable random elements it agrees with Mathlib's
  `TendstoInDistribution` when open sets are measurable. The older `TendstoVaguelyInDistribution`
  of Chapter 12 tests one integral at a time with continuous nonnegative functions of compact
  support.
- **Continuity sets** (`boundedContinuitySets ζ P`) are bounded measurable sets `B` with
  `ζ(∂B) = 0` almost surely for each `B`. In 23.17 the set of discontinuities of the test function
  must be almost surely `ζ`-null. Both the function and its support must be bounded.
- **Dissecting classes** (`IsTopologicallyDissecting`) consist of bounded measurable sets.
  Every open set is a countable union of members and every bounded measurable set has a finite
  cover by members. This is stronger than the measurable condition of Chapter 15. In 23.25 it
  applies to both the ring and the semiring.
- **Local total variation** (23.22) concerns restrictions to each bounded measurable set.
  `TendstoInLawLocalTotalVariation` compares the laws of the restrictions.
  `TendstoInMeasureLocalTotalVariation` asks that the total variation distance between the
  restrictions on a common probability space tend to `0` in probability.

### The Skorohod topology (23.8 to 23.14 and 23.23)

- **The space of paths.** `CadlagMap T S` carries the Skorohod topology `J₁` by default
  (`CadlagMap.skorohodTopology`). It is defined for any topological time set with a preorder
  and any topological space `S`. For `T = ℝ≥0` or `T = unitInterval` and `S` separable and
  metrizable with its Borel σ-field, the evaluations generate the Borel σ-field of `J₁`.
  For either time set the path space is Polish if `S` is Polish.
- **Time changes** are increasing bijections `T ≃o T` of the whole time set. They fix `0` on
  the half-line and both endpoints on `[0, 1]`. On either time set, for a uniform space `S`
  with a countable base of entourages, `x_n → x` in `J₁` exactly when there are such `φ_n`
  with `φ_n → id` and `x_n ∘ φ_n → x`, both uniformly on compact sets.
- **Càdlàg processes** on the half-line are random elements `X : Ω → CadlagMap ℝ≥0 S`,
  usually with `AEMeasurable X P`. Suppose `S` is pseudometrizable with its Borel σ-field,
  each `Y t` is almost everywhere measurable and almost every path of `Y` is càdlàg.
  Then `exists_measurable_cadlagMap_of_ae_isCadlag` gives a measurable `X` with
  `X ω t = Y t ω` outside one null set for all `t`.
- **Convergence in distribution** for `J₁` is `TendstoInDistribution`. For the finer topology
  `CadlagMap.locallyUniformTopology` it is `TendstoLocallyUniformlyInDistribution`.
  On the half-line the two agree for an almost surely continuous limit in a separable metric
  space (23.9). For the `J₁` criterion the dense set `A` of times satisfies
  `∀ t ∈ A, ∀ᵐ ω ∂P', ContinuousAt (Z ω) t`, so the null set may depend on `t`.
- **Moduli of continuity** take values in `[0, ∞]`. For `t, h > 0`,
  `modulusOfContinuityOn (Set.Iic t) x h` is the supremum of the distances between values
  at times in `[0, t]` at most `h` apart. `modifiedModulus x t h` is the infimum of the
  largest oscillation over finite partitions of `[0, t)` into intervals `[a, b)`.
  Each interval has length at least `h` except possibly the last.
- **Tightness** (23.8) is `IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i))` on path
  space. The processes may live on different probability spaces. For a complete separable
  metric space `S` it is equivalent to tightness at each time of a dense set and
  `sup_i E (modifiedModulus (X i) t h ∧ 1) → 0` as `h ↓ 0` for every `t > 0`.
- **Aldous's condition** (`AldousCondition X P 𝓣`, 23.11) tests the distance between the
  values at `τ n` and `τ n + h n` for every choice of times `τ n ∈ 𝓣 n` bounded by one
  constant for all `n` and all outcomes. The distance must tend to zero in probability for
  every deterministic sequence `h n > 0` tending to zero. The theorem takes measurable
  `X n` and optional times with finite range for `CadlagMap.inducedFiltration (X n) (hX n)`,
  the filtration generated by `X n` without completion or passage to right limits.
- **Pairs of times** (23.12). `IsEquicontinuousAtTimes X P 𝓣` asks for
  `limsup_n sup_{σ,τ} E (ρ(Xⁿ_σ, Xⁿ_τ) ∧ 1) → 0` as `h ↓ 0` for each `t > 0`.
  The supremum is over times in `𝓣 n` with `σ ≤ τ ≤ σ + h` and `τ ≤ t` for every outcome.
  For measurable processes in a separable metric space the two conditions are equivalent
  whether one takes optional times with finite range, all finite optional times or all
  finite weakly optional times, for the same induced filtrations.
- **Distances in a space that need not be separable** (23.12). For the equivalence of
  `AldousCondition` and `IsEquicontinuousAtTimes` it suffices that each
  `ω ↦ edist (X n ω s) (X n ω t)` be measurable on the sample space for deterministic `s` and `t`.
  The same hypothesis gives measurability of `modifiedModulus` for each process, even without a
  σ-field on the state space.
- **Distances in Aldous's criterion** (23.11). To deduce the bound on the modified modulus, for
  `s ≤ t` the distance above is assumed measurable for the σ-field at `t` of
  `CadlagMap.inducedFiltration (X n) (hX n)`. It suffices that the distance on `S` be measurable for
  the product σ-field on `S × S`. This holds for a separable metric space with its Borel σ-field and
  also, for instance, for `ℓ^∞` with its Borel σ-field.
- **Random walks** (23.14). For each `n`, almost surely for all `t`,
  `X n ω t = Y n ⌊r n * t⌋₊ ω`. The rates `r n` are nonnegative real numbers tending to
  infinity. For walks started at `0` and a càdlàg Lévy limit in `ℝ^d`, convergence in
  distribution at time `1` is equivalent to convergence in distribution of the paths for `J₁`.
  For walks with an arbitrary start this fails:
  `Kallenberg.exists_isRandomWalkFrom_tendstoInDistribution_eval_one_not_tendstoInDistribution`.
- **Measure-valued paths** (23.23) belong to `CadlagMap ℝ≥0 (BoundedlyFiniteMeasure S)`,
  with the vague topology on the measures. Here `S` is locally compact, second countable
  and Hausdorff, and its bounded sets are the relatively compact ones. For continuous
  `f ≥ 0` of compact support, `x.postcomp (BoundedlyFiniteMeasure.testIntegral hf)` is
  the path `t ↦ ∫ f d(x t)` in `[0, ∞)`. Tightness is equivalent to tightness of these
  scalar paths for each such `f` separately, and one fixed countable family of tests suffices.

## Large deviations (Chapter 24)

- **The large deviation principle** (`HasLargeDeviationPrinciple`) is stated for measures along a
  filter. The speed `ε` tends to `0` from above and multiplies the logarithm, with `log 0 = -∞`.
  The lower bound is for open sets and the upper bound for closed sets. The weak principle
  (`HasWeakLargeDeviationPrinciple`) asks for the upper bound only on compact sets.
- **Rates** take values in `[0, ∞]` and need not be lower semicontinuous. A good rate
  (`IsGoodRateFunction`) has compact sublevel sets at every finite level. In a Hausdorff space
  this implies lower semicontinuity.
- **Exponential tightness.** `IsExponentiallyTight` asks that for each real `r` some compact `K`
  satisfy `limsup ε log μ(Kᶜ) < -r`. `IsSequentiallyExponentiallyTight` asks for this along each
  sequence of indices tending to the given filter. For sequences of laws the two notions agree.
- **Exponential equivalence** (`AreExponentiallyEquivalent`) puts each pair on a common probability
  space, which may depend on the index. The condition `ε log P {dist(ξ, η) > h} → -∞` for every
  `h > 0` uses outer probability if the distance is not measurable.
- **Cumulants.** `cumulantFunction μ u` is the logarithm of the exponential moment in direction `u`,
  with value `∞` when the moment is infinite. For real variables it agrees with Mathlib's `cgf`
  wherever the moment is finite. `cumulantTransform` is its Legendre–Fenchel transform.
  The upper tail result (24.3) needs no exponential moment, while 24.5 assumes all are finite.
- **Exponential decrease** (`DecreasesExponentially`, 24.4) means `n⁻¹ log p_n → -c` for a finite
  `c > 0`. A sequence that is eventually zero does not qualify.
- **Sample sizes.** `sampleMean ξ n` uses the first `n` observations and is `0` at `n = 0`.
  `empiricalDistribution x n` uses the first `n + 1`, so it is always a probability measure.
  The speed in Sanov's theorem is `1 / (n + 1)`.
- **Relative entropy** of `ν` with respect to `μ` is Mathlib's `klDiv ν μ`. For probability measures
  it is `∞` unless `ν ≪ μ`, and for `ν = p μ` it is `∫ p log p dμ`, possibly infinite.
- **Path energy** (`pathEnergy`, 24.6) is half the integral of `‖ẋ‖²` on the half-line, with value
  `∞` outside the Cameron–Martin space. A path on `[0, T]` is extended by its value at `T`.
- **Action with drift.** `pathAction b x` uses `IsCameronMartinDensity f x`, which requires
  `x(t) = ∫₀ᵗ f(s) ds` with `f` locally square integrable. Without such an `f`, in particular if
  `x(0) ≠ 0`, the action is `∞`. Otherwise it is `½ ∫₀^∞ ‖f(s) - b(x(s))‖² ds`.
  In 24.14 the drift is Lipschitz but need not be bounded, and `f` need not be in `L²(ℝ₊)`.
- **Strassen's set** (`strassenSet d`, 24.18) consists of the paths of energy at most `1/2`.
  `iteratedLogScaling x t` is the path `s ↦ x(st) / √(2 t log log t)`, used for `t ≥ 3`.

## Stationarity and ergodic theory (Chapter 25)

- **Flows** (`IsMeasurableFlow`) are jointly measurable in the point and the time and satisfy
  `T (s + t) = T s ∘ T t`. The map `T 0` need not be the identity. Preservation of a measure is a
  separate hypothesis.
- **Invariant σ-fields.** `MeasurableSpace.jointInvariants` consists of the measurable sets fixed
  under inverse image by every map of the family. `MeasurableSpace.jointAEInvariants` allows sets
  in the completion and equality up to a null set that may depend on the map. For one map the
  latter σ-field is `MeasurableSpace.aeInvariants`.
- **Ergodicity** (`ErgodicFamily`) asks that each map preserve the measure and that every exactly
  invariant measurable set be null or have null complement. For one map this agrees with Mathlib's
  `Ergodic`.
- **The invariant σ-field of a process** (`processInvariants`, 25.18, 27.1) consists of the events
  `{X ∈ B}` for measurable sets of paths `B` invariant almost surely under each shift. On the space
  of all paths on `[0, ∞)` with the product σ-field, the exactly invariant σ-field is trivial.
- **Path spaces** (`IsMeasurablePathSpace`, 25.25, 26.11) are stable under shifts and carry the
  trace of the product σ-field. Evaluation must be jointly measurable in the path and the time.
  This makes the shifts a measurable flow.
- **The tail σ-field** is `MeasurableSpace.jointTail` in 25.25 and `MeasurableSpace.shiftTail`
  in 26.10. Both are the intersection of the σ-fields generated by the individual shifts.
- **Averages of varying functions** (25.8). For convergence in `L^p`, `1 ≤ p < ∞`, as `m` and
  `n` tend independently to infinity, the theorem assumes `sup_m ‖f_{m,k}‖_p < ∞` for each
  fixed `k`. There is a counterexample to the reading without this bound for `p = 2`.
- **Several transformations** (25.12). `Function.orderedIterate` applies the power of the last map
  first. The maps need not commute. In the limit, `iteratedCondExp` takes the σ-fields in a
  reversed list, so it conditions first on the invariant σ-field of the first map.
- **Convex averages** (25.14). `IsConvexAveragingSequence` asks for increasing bounded convex
  measurable sets that eventually contain a ball of any given radius. The centre may vary and
  the first sets may have volume zero.
- **Stationary subadditive arrays** (`IsStationarySubadditiveArray`, 25.20). The rows
  `(ξ_{j,j+n})_{n ≥ 1}` have the same law, and for each `k ≥ 1` the sequence `(ξ_{jk,(j+1)k})_j`
  is stationary. Subadditivity is required only for `ξ_{0,n} ≤ ξ_{0,m} + ξ_{m,n}`, almost surely
  for `0 < m < n`. The limit of `ξ_{0,n} / n` and its mean (`extIntegral`) may be `-∞`.
- **Shifts of measures.** On an additive group, `Measure.translate` gives `(θ_s μ) B = μ (B - s)`.
  On the half-line, `Measure.halfLineShift` gives `(θ_t μ) B = μ (B + t)`, discarding the mass of
  `[0, t)`. In the ballot theorem (25.27), `halfLineSampleIntensity` is the conditional mean of
  `ξ [0, 1]` given the exactly invariant σ-field pulled back by `ξ`. It may be infinite.
- **Information** (`information`, `condInformation`, 25.29) uses the negative natural logarithm of
  the probability or conditional probability of the observed value, with `-log 0 = ∞`. The
  expectations `entropy` and `condEntropy` also take values in `[0, ∞]`.

## Ergodic theorems for operators and Markov processes (Chapter 26)

- **Positive contractions.** `IsPositiveL1LinftyContraction` gives a positive contraction on each
  real `L^p`, `1 ≤ p ≤ ∞`. The operators agree almost everywhere on common domains.
  `IsPositiveL1LinftyContractionOnL1` asks only for a positive contraction on `L¹` that also
  contracts the essential sup norm on `L¹ ∩ L^∞`. An extension to `L^∞` exists for σ-finite
  measures and may fail to exist for general measures.
- **Transition operators.** `κ.transitionLp ν p` acts on `L^p(ν)` by integration against `κ`,
  almost everywhere, when `κ` is a probability kernel and `ν` is invariant. The measure `ν` need
  not be σ-finite. The definition gives the zero operator if no continuous linear operator
  satisfies the integral formula.
- **Partial sums.** `birkhoffSum T id n f` is the sum of `T^k f` over `k < n` in `L¹`. For `T`
  positive and `g ≥ 0`, `orbitSum T g` is the infinite sum in `[0, ∞]`. The ratio theorem (26.4)
  applies where this sum is positive, even if it is finite.
- **Maxima.** `maximalAverage` is the supremum of the averages over `n ≥ 1`, without absolute
  values. `maximalPartialSum` is the maximum of the first `n` partial sums, equal to `-∞` for
  `n = 0`. Both take values in `[-∞, ∞]`.
- **Mixing** (`IsShiftMixing`) compares the laws after a shift by `t` under `P` and under
  `P(· | B)`, for every event `B` of positive probability. Their total variation distance must
  tend to zero. Strong ergodicity (`IsStronglyErgodic`) makes the comparison for every pair
  of initial distributions.
- **Weak mixing and weak ergodicity** (`IsWeaklyShiftMixing`, `IsWeaklyErgodic`, 26.11) average
  the shifted laws before taking the total variation distance. `Measure.timeAveragedMap` uses
  the shift by `s t` for `s` uniform on `[0, 1]`. In discrete time the shift is by `⌊s t⌋`.
- **Space-time invariant functions** (`IsSpaceTimeInvariant`) are bounded and jointly measurable.
  The identity `f(x, s) = E_x f(X_t, s + t)` holds for all `x, s, t`. In continuous time, the
  criterion for strong ergodicity on the full path space (26.10) assumes joint measurability
  of the transition kernels in time and state.
- **Potentials.** `ratePotential X P h f` integrates `f(X_t)` over the half-line with the factor
  `exp(-A_t)`, where `A_t` is the integral of `h(X_s)` from `0` to `t`, and takes the mean under
  each `P_x`. The functions take values in `[0, ∞]`, with `exp(-∞) = 0`.
- **Conservative Feller processes** (`IsConservativeFellerFamily`) have laws on `CadlagPath S`.
  Both the values and the left limits lie in `S`. There is no added point at infinity.
- **Regularity** means that the conservative Feller process has a supporting measure
  (`HasContinuousPositiveDensity`). This measure is locally finite in Mathlib's sense. The
  transition densities are strictly positive and jointly continuous in `(x, y, t)` for `t > 0`.
- **Harris recurrence** (`IsHarrisRecurrent`) includes regularity. From every starting point,
  each measurable set of positive supporting measure has infinite occupation time almost surely.
  `IsPositiveRecurrent` requires in addition a finite invariant measure equivalent to the
  supporting measure. The other Harris recurrent processes are `IsNullRecurrent`.
- **Transience** in 26.20 and 26.21 means `IsUniformlyTransient`. For each compact set the
  expected occupation time is bounded uniformly in the starting point.
  `TendstoInfinityInProbability` means that `P(X_t ∈ K) → 0` for every compact `K`.

## Exchangeable sequences and processes (Chapter 27)

- **Sampling** (27.1). `sampleLaw X P μ` is the law of `(X_{t_i}(ω))_i` under `P ⊗ μ`.
  On a given space it suffices that the times be independent of a σ-field for which `X` is
  jointly measurable. Independence of the σ-field generated by the individual `X_t` need
  not suffice.
- **Exchangeability** (`IsExchangeable`) uses all permutations of the index set. For random
  elements it suffices to use permutations moving finitely many indices. `IsContractable`
  compares the laws of increasing subsequences of each fixed finite length. For finite
  sequences this is weaker than exchangeability.
- **Mixtures** (27.2). `IsMixedIID` says that the law of the family is a mixture of product
  measures `μ^∞`, with mixing law on `ProbabilityMeasure S`. `IsConditionallyIID` specifies a
  random measure `η` on the given space, measurable for the conditioning σ-field and almost
  surely a probability measure. The conditional law of the whole family is `η^∞`.
  `IsIIDDirectedBy` takes the conditioning σ-field to be `σ(η)`.
- **The invariant σ-field of a sequence** (`shiftInvariantField`) is the inverse image of the
  exactly invariant σ-field of the shift by `1`. For an exchangeable sequence in a standard
  Borel space the directing measure can be chosen measurable for this σ-field.
- **Changes of coding variables** (27.4, 28.3). `IsFiberwiseMeasurePreserving f ν ρ` requires
  joint measurability and asks that `b ↦ f (a, b)` send `ν` to `ρ` for every `a`. The last
  argument can be a pair of independent uniforms.
- **Conditional exchangeability** (`IsExchangeableGiven`) means exchangeability under
  `P.restrict A` for every event `A` of the conditioning σ-field. No regular conditional law
  is needed.
- **Exchangeability relative to a filtration** (`IsFiltrationExchangeable`, 27.6) requires
  `ξ k` to be measurable for `𝓕 (k + 1)`. Given `𝓕 n`, the sequence beginning with `ξ n` must be
  exchangeable. In predictable sampling (27.7) the index is the book's predictable time minus
  one, hence an optional time.
- **Strong stationarity** (`IsStronglyStationary`) uses the same convention for adaptation and
  asks that shifts at finite optional times preserve the law. For a finite sequence,
  `foldedShift` moves the omitted terms to the end in reverse order.
- **Prediction** (`IsPredictionSequence`) gives at time `n` the conditional law of the whole
  future starting with `ξ n`, given `𝓕 n`. `IsMeasureMartingale` requires adapted random measures
  that are almost surely probability measures at each time. Evaluation on each measurable set
  must give a real martingale.
- **Exchangeable processes** (`IsExchangeableProcess`) start at zero almost surely and are
  continuous in probability. Exchangeability concerns increments over finite families of disjoint
  intervals `(s, t]` of equal length. For `IsContractableProcess` the intervals are taken in time
  order and the increments must be contractable.
- **Mixed Lévy processes** (`IsMixedLevyProcess`, 27.9) have path law `Q.bind κ` for a probability
  measure `Q` on a parameter space. Every `κ a` is a Lévy law on the space of all paths with
  the product σ-field. In `ℝ^d` for `d ≥ 1` the set of Lévy laws itself is not measurable.
- **The bridge representation** (`IsBridgeJumpRepresentation`, 27.10) holds for a version on
  an extension. The jump series has terms `β_j (1{τ_j ≤ t} - t)` and converges uniformly in `t`
  almost surely. The Brownian bridge, the sequence of i.i.d. uniform times and the collection
  of coefficients are independent. In `IsBridgeJumpRepresentationVec` the coefficient of the
  bridge is a random matrix.

### Limits of exchangeable processes (27.12 and 27.14)

- **Paths** in 27.12 and 27.14 are random elements of `CadlagMap unitInterval ℝ` with
  the Skorohod topology. Each process and the limit may have its own probability space.
- **The directing pair.** In `IsExchangeableProcessDirectedBy X α ν P`, the pair is
  defined on the space of `X` and is unique up to a null set. The drift `α` is `X 1`
  almost surely. On an extension a version of `X` has the bridge representation of 27.10,
  with the pair pulled back to the extension. There `ν` is almost surely
  `bridgeJumpMeasure σ β = σ² δ_0 + ∑_j β_j² δ_{β_j}`, with `∑_j β_j² < ∞`.
- **Convergence of the pairs** (`TendstoInLawProdWeak`) is joint convergence in
  distribution in `ℝ × FiniteMeasure ℝ`, with the weak topology on the finite measures.
  `Measure.finiteVersion` leaves the directing measure unchanged almost surely.
  In 27.12 convergence to the pair of a given exchangeable process is equivalent to
  convergence in distribution of the paths. If only the limiting pair is given, the
  limiting process can be realized on an extension of the space of the pair.
- **Sampling** (27.14). For a row `x` of length `m`, `gridPartialSum x t` sums the terms
  with `j + 1 ≤ m t`, so the last term enters at time `1`. The variables within each row
  are exchangeable and the row lengths tend to infinity. The pair compared with the
  directing pair of the limit is the row sum together with
  `squareWeightedAtoms x = ∑_j (x j)² δ_{x j}`.

## Exchangeable arrays and random partitions (Chapter 28)

- **Indices.** `TupleIndex T d` consists of ordered tuples of at most `d` distinct elements of
  `T`, and `SetIndex T d` of subsets of at most `d` elements. Both include the empty index.
  For `d = ⊤` the indices are still finite. `SetIndex.toTupleIndex` lists the elements in
  increasing order.
- **Joint exchangeability** (`IsJointlyExchangeable`) uses one permutation of `T` for all
  positions in all tuples. `IsSeparatelyExchangeable` allows a different permutation for each
  coordinate of an index in `ι → T`. Here coordinates may coincide.
- **Contractability on sets** (`IsContractableOnSets`) compares restrictions to the subsets of
  each increasing list of a given length, subject to the size bound `d`. On `ℕ` this amounts
  to invariance in law under all strictly increasing maps. It can be weaker than
  `IsExchangeableOnSets` even for `d = 2`.
- **Coding functions** (`CodingFamily`) have one function for each tuple length `m`. Its
  arguments `arrayHat x k` are indexed by the subsets of the `m` positions in `k`. Thus
  `(i, j)` and `(j, i)` share the variable for `{i, j}`. `CodingFamily.IsSymmetric` requires
  invariance under the permutations of the arguments induced by permutations of the positions.
- **Representability** (`HasUniformCoding`, `HasUniformCodingOnSets`) is equality in law with
  an array coded from independent uniforms on `[0, 1]`. For countable `T` and values in a
  standard Borel space the equality can be realized almost surely on an extension.
- **Absent coordinates** are `none` in `Option ℕ`, leaving `some 0` for the first index.
  `separateHat` keeps the coordinates in a given subset and replaces the rest by `none`.
  In `IsSeparateCoding`, row `i` and column `i` thus have distinct independent uniform variables.
- **The shell σ-field** (`shellField`) is the intersection over `n` of the σ-fields generated
  by the entries with at least one coordinate at least `n`. It is not completed.
  `IsShellMeasurable` allows each event `{X_{ij} ∈ B}` to agree with a shell event up to a
  null set.
- **Dissociation** (`IsDissociated`) means that for every `m, n` the subarray with `i < m` and
  `j < n` is independent of the subarray with `i ≥ m` and `j ≥ n`.
- **Negative indices.** In `negativeQuadrantField` both indices are strictly negative.
  The book's last index in `ℤ₋` corresponds to `-1`. Likewise `NegativeSet` consists of the
  nonempty finite sets of strictly negative integers.
- **Rotatable arrays.** As for `IsRotatable` in Chapter 27, orthogonal matrices act on the
  indices. `IsSeparatelyRotatable` tests finite rectangles with separate matrices for rows
  and columns. `IsJointlyRotatable` tests finite principal submatrices with the same matrix
  acting on both indices.
- **Gaussian series** (28.19). In `IsSeparateGaussianSystem` and `IsJointGaussianSystem` the
  coefficients are independent of the Gaussian arrays, but may depend on one another.
  The series are almost sure limits of partial sums. `jointGaussianSum` sums over squares
  `h, k < n` and centres `ξ_{hi} ξ_{kj}` by subtracting `δ_{ij} δ_{hk}`.
- **Marked partitions** (`IsMarkedPartition`) are random equivalence relations with a mark
  constant on each class. The entry of `markedPartitionArray` at `(i, j)` is the pair
  `(i ∼ j, κ_i)`. This retains classes marked zero and works even when the mark space has
  no zero.

## Local time and additive functionals (Chapter 29)

- **Local time at a level.** `IsSemimartingaleLocalTime 𝓕 P X a L` says that `L` is the remainder
  in Tanaka's formula for `|X - a|`, almost surely at all times together. The integral uses
  `Real.leftSign`, the left derivative of the absolute value, equal to `-1` at `0`. The integral
  already requires `X` to be a continuous semimartingale.
- **The local time field** (`IsSemimartingaleLocalTimeField`, 29.4) takes the level first in
  `L a t ω`. Almost surely it is right-continuous with left limits in the level, uniformly on
  bounded time intervals. With a right-continuous, complete filtration, it follows that, almost
  surely for all levels together, the paths in time are continuous, nondecreasing and start at `0`.
- **Occupation measures.** `clockOccupationMeasure X Q t ω` is the image of `dQ` on `(0, t]` by
  the path of `X`. It is `0` if `Q` ever decreases on that path. In 29.5 and 29.6 the clock
  is the quadratic variation `[X]`. Averages over `[a, a + h)` as `h ↓ 0` give `L_t^a`, while
  symmetric averages give the mean of `L_t^a` and its left limit in the level.
- **Second derivatives.** For convex `f`, `ConvexOn.secondDerivMeasure` gives `[x, y)` mass
  `f'(y-) - f'(x-)` for `x ≤ y`. For a difference of two convex functions the Itô–Tanaka
  formula uses the difference of the two integrals against these measures.
- **Regeneration.** For an adapted càdlàg process, `IsRegenerativeAt` prescribes the conditional
  law of the future given the past at each optional time `τ` on `{τ < ∞, X_τ = a}`. The initial
  state is free. In `IsRegenerativeSet` the set is progressive and almost surely contains `0`
  and its limits from the right. Its law is given by the process `entryTime C r`, the first time
  in `C` at or after `r`, with value `⊤` if there is none.
- **Markov families.** `IsMarkovFamily` asks for the Markov property at fixed times. Under each
  `P_x` the process starts at `x` almost surely, and the conditional law of the shift `θ_t`
  given `𝓕 t` is `P_{X_t}`. The lifetime `ζ` is given separately by `IsTerminalTime`.
- **Continuous additive functionals** (`IsContinuousAdditiveFunctional`) are adapted and, almost
  surely under each `P_x`, continuous, nondecreasing, zero at time `0` and constant from `ζ` on.
  For `s < ζ`, the null set in `A_{s+t} = A_s + A_t ∘ θ_s` may depend on `x` and `s`, but is
  common to all `t`. For `IsPerfectAdditiveFunctional` it is common to all `s` and `t`.
- **Filtrations.** `IsFellerAdditiveFunctional` and `IsContinuousPathAdditiveFunctional` use the
  right-continuous canonical filtrations without completion. The latter takes `ζ = ⊤`. In 29.25
  the characterization by mixtures of Brownian local times assumes progressiveness for the
  process itself. Up to indistinguishability under each `P_x`, it needs no measurability.
- **Revuz measures.** `revuzMeasure μ P X A` integrates the image of `dA` on `[0, 1]` by `X`
  first under each `P_x`, then against `μ(dx)`. For Brownian motion `μ` is Lebesgue measure.
  The Revuz measure is σ-finite and its potentials may be infinite.
- **Uniformly excessive functions** (`IsUniformlyExcessive`, 29.23) are bounded and measurable.
  With `T_t f(x) = E_x(f(X_t) 1{t < ζ})`, they satisfy `0 ≤ exp(-αt) T_t f ≤ f` and
  `T_t f → f` uniformly as `t ↓ 0`. For a Feller process this forces `f(∞) = 0`.
- **Local time at a point** (`IsAdditiveLocalTime`, 29.24) is a perfect continuous additive
  functional, nonzero with positive probability for some starting point. The support of `dL`
  must lie almost surely in the closure of the visit times to the point. No normalization is
  imposed. In `IsRegularForItself` the infimum of the strictly positive visit times is `0`
  almost surely when starting at the point.
- **Brownian local time** on `ℝ` (29.25) uses one field for all starting points.
  `IsOccupationDensityField` says that under each starting law the field is almost surely
  nonnegative, jointly continuous in level and time, and a density of the occupation measure
  for the clock `Q_t = t`.

### Excursions (29.9 to 29.18)

- **The regenerative process** is a random right-continuous path with left limits,
  `X : Ω → CadlagPath S`, and `(X ω).timesAt a` is the set `Ξ` of its times at the state `a`.
- **Excursion intervals.** The gaps of a set of times are the components of the complement of its
  closure, except an initial one `[0, τ)`, which exists if `0` is not in the closure. A gap is named by
  its left end, in `gapStarts`, and `gapEnd` gives the right end, in `[0, ∞]`.
- **Excursions.** `excursionPaths a` is the set of paths of positive length that stay at `a` after
  this length. An excursion need not start at `a`, since `X` can leave `a` by a jump.
  `longExcursions a h` is the set of those longer than `h`.
- **Counting.** `excursionCount a x t A` is the number of excursions of the path `x` that are in `A`
  and completed by the time `t`. An infinite one is completed only at `∞`. `nthLongExcursion`
  numbers the excursions longer than `h` from `0`.
- **The recurrence time** `returnTime a` is the first return to `a` after the first exit from `a`, with
  the value `∞` if there is none.
- **The excursion law** (`IsExcursionLaw a X ν P`) is a measure `ν` on paths carried by the
  excursions. For every `h > 0` below the critical length, the excursions longer than `h` have a
  finite positive mass, and `ν` conditioned on them is the law of the first one. There are no
  excursions longer than the critical length. If `a` is absorbing, `ν = 0`.
- **The excursion local time** (`IsExcursionLocalTime`) is adapted. Almost surely it is continuous and
  nondecreasing from `0`, its Stieltjes measure has the closure of `Ξ` as support, and the time spent
  at `a` is a constant multiple of it. On an extension of the probability space, the excursions placed at their local times
  are the points of a Poisson process with intensity Lebesgue measure times `ν`
  (`IsExcursionPointProcess`), up to the final value of the local time, this value included.
- **Extensions** of the probability space are surjective, measure preserving maps `π : Ω' → Ω`.
- **The inverse local time** `inverseRate L s` is the infimum of the times `t` with `L t > s`, with
  the value `∞` from the final value of `L` on. `HasExtendedSubordinatorCharacteristics` says that
  it is a subordinator with given drift and Lévy measure on `(0, ∞]`, whose mass at `∞` is the rate
  of killing.
- **Brownian excursions.** `IsBrownianExcursionLaw` is normalized by the local time of Tanaka's
  formula for `|B|`. `IsUnitBrownianExcursionLaw` is the law of the excursions of length one,
  positive or negative. `IsNormalizedBrownianExcursion` is for the nonnegative ones.
- **The Ray–Knight theorem** (29.17). `IsSquaredBesselOnUnitInterval d X P` asks for almost surely
  continuous paths and the law on `[0, 1]` of the squared norm of a Brownian motion in `ℝᵈ`.

## Stationary random measures (Chapter 30)

- **Translations.** On `ℝ^d`, `Measure.translate s μ` gives `B` mass `μ (B - s)`.
  `IsTranslationStationary` (30.9) asks for invariance in law under translations.
  `IsStationaryRandomMeasure` (30.10 to 30.12) also requires measurability of `ξ` and almost
  sure finiteness on bounded sets.
- **Stationary random closed sets** (`IsStationaryRandomClosedSet`) are closed almost surely.
  The events of hitting open sets must be measurable. For each finite family of open sets,
  the probability of hitting them all is unchanged by a common translation.
- **Sample intensity.** `sampleIntensity ξ P` is the conditional expectation of `ξ [0, 1)^d`
  given the invariant σ-field of `ξ`, with values in `[0, ∞]`. This σ-field consists of the
  inverse images under `ξ` of measurable sets of measures exactly invariant under every shift.
  The closed unit cube of 30.10 has the same mass almost surely.
- **Averaging sets** (`IsConvexAveragingSequence`, 30.10) are increasing bounded convex Borel
  sets. For each radius, all sufficiently late sets contain a ball of that radius. The centre
  may vary and the first sets may have volume `0`.
- **Weights** (`IsWeightFunction`, 30.11) are measurable functions with values in `[0, ∞)` and
  Lebesgue integral `1`. Asymptotic invariance is `Measure.IsAsymptoticallyInvariant` for the
  measures with these densities. Equivalently, for every fixed shift `s`,
  `∫ |f_n(x + s) - f_n(x)| dx → 0`.
- **Convergence in probability** on `[0, ∞]` (`TendstoInMeasureENNReal`) is tested after applying
  `x ↦ exp(-x)`, with `exp(-∞) = 0`. Mathlib's `TendstoInMeasure` for the extended distance is
  stronger, since every finite value is at infinite distance from `∞`.
- **Convergence in `L^p`** (`TendstoInLpENNReal`) requires `p ≠ 0` and membership in `L^p` for
  every term and the limit. The norm of the difference alone would vanish for two identical
  variables even if both had infinite mean.
- **Weak asymptotic invariance** (`Measure.IsWeaklyAsymptoticallyInvariant`) of probability
  measures on `ℝ^d` asks for asymptotic invariance after convolution with each finite measure
  absolutely continuous with respect to Lebesgue measure.
- **Smoothing** (30.12) assumes almost surely finite sample intensity. Vague convergence in
  probability (`TendstoInMeasureVague`) tests integrals of bounded continuous nonnegative
  functions of bounded support. Local convergence in total variation in probability
  (`TendstoInMeasureLocalTotalVariation`) compares restrictions to each bounded Borel set.

### Null arrays and Cox limits (30.1 to 30.8)

- **Null arrays.** In `IsNullRandomMeasureArray` the terms are random measures, independent
  within each row. For each bounded measurable `B`, `sup_j E (ξ_nj B ∧ 1) → 0`. The rows in
  30.1 to 30.4 are countable. In 30.1 and 30.2 almost sure finiteness of the row sums on
  bounded sets is a separate hypothesis.
- **Compound Poisson random measures.** `IsCompoundPoissonRandomMeasure ζ Λ P` prescribes
  the law of `ζ`. It is the law of `Measure.join η = ∫ μ η(dμ)` for a Poisson process `η`
  on `Measure S` with intensity `Λ` restricted to `μ ≠ 0`. This restriction must be σ-finite,
  but `Λ {0}` may be infinite. Finiteness of `ζ` on bounded sets is a separate condition.
- **Vague equivalence** (`SubseqEquivInLawVague`, 30.2) compares two sequences along every
  common subsequence. For each probability law `ρ` on `Measure S` carried by measures finite
  on bounded sets, either both subsequences converge vaguely in law to `ρ` or neither does.
  The vague limit theorems use a complete separable metric space with its Borel σ-field.
- **Equivalence in total variation.** `EquivInLawTotalVariation` asks that `etvDist` between
  the laws on `Measure S` tend to `0`. For probability laws this distance is twice the
  supremum of the absolute difference of their probabilities over measurable events.
  `EquivInLawLocalTotalVariation` compares the laws after restriction to each bounded
  measurable set. In 30.3 and 30.4 a measurable space with a bornology suffices, with the
  whole space bounded in 30.4.
- **Tightness of masses** (`HasTightBoundedMasses`, 30.6) means `sup_i P_i {ξ_i B > r} → 0`
  as `r → ∞` for each bounded measurable `B`. This needs no topology. `IsVaguelyTight` asks
  for tightness of the laws on `BoundedlyFiniteMeasure S` with the vague topology. The two
  conditions agree on metric spaces with compact closed balls.
- **Transforms with deletion.** `IsSubMarkovTransform ζ ξ ν P` relates two point processes
  by the conditional law `subMarkovTransformKernel ν` of `ζ` given `ξ`. For `ν t S ≤ 1`,
  `Kernel.withCemetery` puts the missing mass at `Sum.inr ()` in `S ⊕ Unit`. Each point
  moves independently and points sent to the cemetery disappear. For measurable `p`,
  `retentionKernel p` gives `p t δ_t`, hence thinning.
- **Cox limits.** `Kernel.IsDissipativeAlong` means `sup_t ν_i t B → 0` for every bounded
  measurable `B`. In 30.5 the source is localized standard Borel and the measure compared
  with the directing measure is `(η n ω).bind (ν n)`, or `p_n η_n` for thinnings in 30.7.
  For a localized standard Borel target, 30.5 (ii) assumes local convergence of these
  measures in total variation in probability and concludes local convergence of the laws
  of the transforms in total variation. In 30.8 the directing measure for a given process
  with a Cox law may require an extension.

### Displacements, velocities and flats (30.13 to 30.19)

- **Independent displacements** (30.13) use `IsKernelTransform` with `displacementKernel ν`.
  At `x` this kernel gives the law of `x + γ` for `γ` of law `ν`. The limiting Cox process
  may live on another space. Its directing measure has the law of Lebesgue measure multiplied
  by the sample intensity.
- **Convolution powers and dilations.** In 30.14 `IsNonLattice μ` excludes concentration
  on a translate of a proper closed additive subgroup. In 30.15 `Measure.IsLocallyInvariant μ`
  means weak asymptotic invariance of the laws of `t γ` as `t → ∞`, for `γ` of law `μ`.
- **Constant velocities.** `IsRandomization ζ ξ (Kernel.const _ μ) P` attaches independent
  velocities of law `μ` to the points of `ξ`. `Measure.freeMotion t` sends the measure of
  pairs forward by `(x, v) ↦ (x + t v, v)`. `Measure.positionsAt t` keeps just the positions.
  In 30.16 the randomization at a fixed `t > 0` is stated both with some common velocity
  law and with `μ`.
- **Space-time stationarity** (`IsSpaceTimeStationary`) means invariance in law of the
  measure of pairs under `(x, v) ↦ (x + s v + h, v)` for every `h` and every real `s`.
  This translates the lines `(x + r v, r)` by `(h, -s)`. It imposes no finiteness condition
  on the number of lines meeting a bounded set of space-time.
- **Flats.** In a finite-dimensional real inner product space `E`, `AffineSubspace.Flat E k`
  consists of the nonempty affine subspaces of dimension `k`. Each flat `a` is the translate
  of `a.direction` by `a.nearestPoint`, its point nearest to `0`. The direction belongs to
  `Submodule.Grassmannian E k`, the space of linear subspaces of dimension `k`.
- **Distance between flats.** The distance between directions is the operator norm of the
  difference of their orthogonal projections. `AffineSubspace.Flat.coordinates` pairs the
  projection with the nearest point. The distance between flats is the maximum of the two
  coordinate distances. A family of flats is bounded exactly when all its members meet a
  common ball.
- **Stationarity along a subspace.** `IsStationaryAlong u η P` requires a random measure
  whose law is invariant under translation by each `h ∈ u`. For `u = ⊤` this means
  stationarity under all translations. The conclusions of 30.17 and 30.18 give equality of
  the measures themselves, almost surely for all translations at once.
- **Pairs and directions.** `secondMomentMeasure η P` in 30.17 is `E (η ⊗ η)`, including
  the diagonal. In 30.18 the image of `η` under `AffineSubspace.Flat.direction` must almost
  surely be absolutely continuous with respect to `Submodule.Grassmannian.uniformMeasure E k`.
  For `k ≤ dim E` this is the law of the span of `k` independent standard Gaussian vectors.
  For `k > dim E` it is zero.
- **Processes indexed by flats.** `IsStationaryProcessAlong u X P` tests equality in law
  of `a ↦ X (h +ᵥ a)` and `X` on the product space for each `h ∈ u`. In 30.18 and 30.19,
  `dim u + k = d + 1`. In 30.19 `X` is jointly measurable and countably many measurable
  sets separate the points of its range space. For almost every direction under the uniform
  law, the null set in `X a = X b` may depend on the pair of flats of that direction.

### Branching clusters (13.17 and 30.20 to 30.25)

- **Brownian trees** (13.17). `IsBrownianBranching` combines the binary splitting of 13.16
  with independent Brownian motions, independent of the splitting variables and continuous
  for every outcome. Lifetimes have exponential rate `2`, with two children or none equally
  likely. `branchPosition` adds to `x₀` the displacements of the strict ancestors over their
  lifetimes and that of the individual since birth.
- **Observation times.** `branchingTree x₀ L D W t` counts the positions of those alive at
  `t`. For `s ≤ t`, `ancestralTree x₀ L D W t s` counts positions at `s` of individuals
  with descendants alive at `t`. An individual counts as its own descendant.
  `descendantCluster x₀ L D W t v` counts the descendants of `v` at their positions at `t`.
- **Surviving families.** For `t = s + h` the ancestors form a thinning of the population
  at `s` with retention probability `splittingSurvivalProb h = (1 + h)⁻¹`. Given their
  positions, the descendant clusters are independent marks. At `x` the mark has the law of
  a tree started at `x` and observed at age `h`, conditional on survival to that age.
- **The Yule tree.** Conditional on survival to `t`, the whole ancestral process on `[0, t]`
  has the law of a Brownian Yule tree started from one particle at `x₀`. `IsBrownianYule`
  supplies independent exponential clocks of rate `1` and independent Brownian motions.
  `timeChangedLife` applies the inverse integrated rate `rateInverse` to the birth and
  splitting times and takes their difference. The rate `ancestralRate t s` is
  `(1 + t - s)⁻¹` up to `t` and `1` thereafter.
- **Initial populations.** An element of `RootConfiguration ι d` is a finite set `s` of labels in
  `ι` and a position in `ℝ^d` for each member of `s`. The σ-field is that of the disjoint union of
  the spaces `s → ℝ^d`. The random population `X₀` may be empty, and its size and positions may have
  any joint law. Several labels may have the same position.
- **Independent trees.** `IsBrownianForest X₀ L D W P` gives every label the variables of an
  `IsBrownianBranching` tree. The families of variables for different labels are independent, and
  their whole family is independent of `X₀`. Only the trees of the labels in the initial population
  contribute to the forest.
- **The forest.** `branchingForest X₀ L D W t` sums the measures `branchingTree` at time `t`, each
  tree started at the position of its root. `ancestralForest X₀ L D W t s` sums the corresponding
  `ancestralTree` measures at `s`, with `t` the time of observation. For countable `ι` these are
  point processes. The independent marking by descendant clusters in 13.17 (ii) concerns the
  ancestral point measure, with multiplicities and without the labels.
- **The law of the ancestral forest** (13.17 (iii)). Given `X₀`, for countable `ι` it is the law of
  the sum of independent paths, one per root, on the product space indexed by `[0, t]`. For a root
  at `x`, `thinnedYuleLaw t e W P x` gives the empty path with probability `1 - p` and the Brownian
  Yule tree of rate `s ↦ (1 + t - s)⁻¹` with probability `p = (1 + t)⁻¹`. There is no conditioning
  on survival of the forest.
- **Cluster kernels.** `IsClusterKernel ν` requires each `ν s` to be a probability law on
  `Measure S` carried by point measures finite on bounded sets. `IsCriticalCluster` asks
  for one child on average at every `s`. `IsShiftInvariantCluster` says that translating
  the parent translates the offspring law by the same amount.
- **One generation.** On a localized standard Borel space, `clusterStepKernel ν` for a
  cluster kernel `ν` gives the law of the sum of independent clusters, one of law `ν s`
  for each particle at `s`. The sum may have infinite mass on a bounded set. From such a
  population, or from any measure that is not a point measure, the next generation is
  empty with law `Measure.dirac 0`.
- **Generation laws.** `clusterIterate ν n s` is the law at generation `n` from one particle
  at `s`, and `clusterLaw ν Q n` is the law from initial law `Q`. `IsClusterProcess ν ξ 𝓕 P`
  specifies a Markov chain for `𝓕` with one-step kernel `clusterStepKernel ν` and a point
  process at time `0`. `IsClusterKernel ν` is a separate hypothesis. From one particle,
  with a common offspring count law on `ℕ`, the generation sizes form a Bienaymé process
  for their own filtration.
- **Stationarity and stability** (30.20). `IsStationaryPointLaw Q` asks that the identity
  under `Q` be a spatially stationary point process. Stationarity in time of the chain is
  equivalent to `clusterLaw ν Q 1 = Q`. For every spatially stationary point law `Q` of
  finite mean mass on `[0, 1)^d`, `IsStableCluster` requires every vague subsequential
  limit in law `Q'` to have the original intensity, `Q'.join = Q.join`.
  `IsVanishingCluster` requires vague convergence in law to the empty measure for all
  these initial laws.
- **Hitting and truncation.** `clusterHitIntegral ν n r` integrates over `x` the probability
  that a cluster of age `n` rooted at `0` hits the open ball `B(x,r)`. `clusterHitLimit ν r`
  is the infimum over `n`, the decreasing limit for critical shift-invariant cluster kernels.
  For `r > 0`, `Measure.sparsePart r k χ` keeps each `x` with `χ B(x,r) ≤ k`, counting `x`
  itself with its multiplicity. A ball with an arbitrary centre can contain more than `k`
  retained points.
- **Palm pairs.** For a cluster `χ` of law `Q`, `centeredPalmPair Q` averages
  `(x, χ.translate (-x))` against `χ(dx)` and then over `Q`. Each point counts with its
  multiplicity, so the mass is the mean cluster size. `reducedPalmPair` removes one unit
  mass at `0` from the translated cluster. `centeredPalmLaw` and `reducedPalmLaw` are the
  respective second marginals.
- **The Palm recursion** (30.24). In `reducedPalmPair_clusterIterate_add` the two independent
  reduced Palm pairs have ages `m` and `n` and selected positions `x` and `w`. The selected
  position at age `m + n` is `x + w`. The descendants after `n` generations of the first
  reduced cluster are shifted by `-w` before adding the second reduced cluster.
- **Palm trees.** `IsPalmTree ν η P` asks for an almost surely increasing sequence with
  marginal laws `centeredPalmLaw (clusterIterate ν n 0)`, including the point at `0`.
  In `exists_isPalmTree_randomWalk` the walk `S` has step law `(ν 0).join`. The selected
  point is displaced by `S n` from the root, so the root is at `-S n` in the centred
  coordinates. The stability test in 30.25 uses the almost sure boundedness of the masses
  `η n` give a fixed ball of positive radius about `0`, for any Palm tree.

## Palm measures and point process kernels (Chapter 31)

- **Campbell measures.** `campbellMeasure ξ η P` integrates `f(s, η)` first against `ξ(ds)`,
  then against `P`. The measure `P` need not be a probability measure. The intensity of `ξ`
  is `P.bind ξ`.
- **Palm kernels.** `IsPalmKernel κ ν ξ η P` means that the Campbell measure is `ν ⊗ₘ κ`,
  with `ν` σ-finite and `κ` both s-finite and jointly σ-finite. This implies `E ξ ≪ ν`.
  A supporting measure (`IsSupportingMeasure`) must also satisfy `ν ≪ E ξ`. Thus Haar measure
  can serve as `ν` even for `ξ = 0`, when it is not a supporting measure.
- **Supporting measures for mixed processes** (31.10). For `IsMixedPoissonProcess ξ lam α P` on a
  localized space the intensity is `(E α) lam`, so `IsSupportingMeasure lam ξ P` holds exactly when
  `lam = 0` or `E α > 0`. For a mixed binomial process with `N` points of law `lam / lam S`, where
  `0 < lam S < ∞`, the intensity is `(E N / lam S) lam` and the condition is `E N > 0`. Both means
  may be infinite.
- **Palm probabilities** (31.1). For a random measure on a localized space and a measurable
  `η` in a nonempty standard Borel space, a σ-finite intensity can itself serve as `ν` with
  `κ` a probability kernel. For `ξ = δ_τ` and `ν` the law of `τ`, such kernels are precisely
  the conditional distributions of `η` given `τ`.
- **Conditional intensity** (`IsConditionalIntensity`) disintegrates the same Campbell measure
  in the other order, over the law of `η`. For each measurable `B`, `ρ(η, B) = E(ξ B | η)`
  almost surely. When these quantities can be infinite, the separate identities need not
  determine the kernel.
- **The Palm measure at the origin** (`palmMeasure`) is a measure on pairs. For a stationary
  pair `(ξ, η)` on `ℝ^d`, it averages the pair shifted by `-x` against `ξ(dx)` on `[0, 1)^d`
  and then against `P`. Its mass is the mean mass of the cube, possibly infinite.
  `palmDistribution` divides by this mass and is a probability law for finite positive mass.
- **Points on the line.** `orderedPoint` counts multiplicities, with `t_0 ≤ 0 < t_1`.
  Missing points have value `-∞` on the left and `∞` on the right. In 31.3 the inversion
  formula using `t_1` assumes `P` finite, since under a σ-finite measure a stationary process
  can have a last point.
- **Time and cycle stationarity** (31.4) concern simple point processes paired with a shifted
  random element. `IsTimeStationaryLaw` uses fixed shifts. `IsCycleStationaryLaw` requires
  infinitely many points on both sides and invariance under the shifts by `-t_n`. The integral
  of `t_1` under the cycle measure is the mass of the corresponding time measure.
- **Dissections** (`IsDissectionSystem`, 31.9) are nested countable partitions into bounded
  measurable sets generating the σ-field. Each bounded set is covered by finitely many cells
  at each stage. For `E ξ`-almost every point, some cell containing it must have finite
  intensity, and in (iii) some such cell must also have finite `E(η ξ)` mass. In (ii) the
  Palm laws are averaged over the cell with respect to normalized intensity.
- **Configurations.** The space `BoundedlyFiniteMeasure S` is standard Borel for a localized
  standard Borel space `S`. For kernels on this space, `Measure.boundedlyFiniteVersion` leaves
  a measure unchanged if it is finite on bounded sets and replaces it by `0` otherwise.
- **Deleting points.** `compoundCampbellMeasure` records the removed points first and the
  remaining configuration second. `Measure.finiteDeletions` counts finite sets of indices,
  including the empty set, so that multiplicities matter. `IsReducedPalmKernel` disintegrates
  this measure over the removed configuration. `reducedCampbellMeasure` records a single
  removed point and the remainder.
- **Gibbs and Papangelou kernels** (`IsGibbsKernel`, `IsPapangelouKernel`) are maximal partial
  disintegrations. With the remaining configuration first, they are the largest s-finite
  kernels whose products with the law of `ξ` are dominated by the compound and reduced
  Campbell measures, respectively. Maximality is up to a null set for the law of `ξ`.
- **Condition (Σ)** (`HasPosCondVoidProb`) asks that for each bounded measurable `B`, the
  conditional probability of `ξ B = 0` given the restriction of `ξ` to `Bᶜ` be positive almost
  surely. For a simple point process on a localized standard Borel space this gives equality
  in both disintegrations (31.17).
- **The modified Palm distribution** (`modifiedPalmDistribution`) averages the pair shifted
  by `-x` against `ξ(dx)` on `[0, 1)^d`, dividing by `sampleIntensity ξ P` before averaging
  over `P`. Under the hypotheses of `modifiedPalmDistribution_univ` its mass is
  `P {0 < ξ̄ < ∞}`. The law for the mark alone is its image under `Prod.snd`.
- **Modified Palm versions** (`IsModifiedPalmVersion`) are pairs with this joint law, possibly
  on a different sample space. In 31.7 the random shifts in the two directions are defined
  on extensions of the respective spaces and give equality in law of the pairs.
- **The invariant σ-field of the pair** (`Measure.vaddPairInvariants`) uses measurable sets
  exactly invariant under every joint shift. It is pulled back by `(ξ, η)` for conditioning
  on the sample space. For a stationary random measure and mark forming a stationary pair,
  the conditional mean of the unit cube mass for this σ-field is `sampleIntensity ξ P`
  almost surely under the hypotheses of 31.7. In 31.6 the shift average uses the conditional
  expectation under the original pair law, and the point average uses it under the modified
  Palm distribution.
- **Averaging over shifts** (`shiftAveragedLaw`) uses the joint shift `Measure.vaddPair x`
  and a fixed measure `μ` divided by its total mass. In 31.8 (i) these laws for a modified
  Palm version converge in total variation to the original pair law.
- **Averaging over points** (`pointAveragedLaw`) uses the joint shift `Measure.vaddPair (-x)`
  and the measure `p(x) ξ(dx)` divided by its mass on each sample. Under the hypotheses of
  `pointAveragedLaw_univ`, samples of zero or infinite weighted mass contribute zero.
  In 31.8 (ii) these laws converge in total variation to `modifiedPalmDistribution`.

## Stochastic equations and martingale problems (Chapter 32)

- **Continuous paths** form the space `C(ℝ≥0, E)` with the topology of locally uniform convergence.
  The state space is `Fin d → ℝ` with the sup norm, and the Brownian motion takes values in
  `EuclideanSpace ℝ (Fin r)`.
- **Progressive functionals** (`IsProgressiveFunctional`) use the raw filtration of the evaluations,
  `ContinuousMap.evalFiltration`. The value of a coefficient at `t` depends only on the path up to
  `t`. Thus `functionalAlong` can use the path stopped at `t`, even before a finite lifetime.
- **Solutions** (`IsSDESolution`) are adapted to a right-continuous complete filtration for which
  `B` is Brownian. Both `X` and `B` have continuous paths for every outcome. The coefficients are
  progressive and, almost surely, `∫₀ᵗ (|σ|² + |b|) ds < ∞` and the equation holds for all `t`.
- **Lifetimes.** In `IsSDESolutionBefore`, `ζ` is predictable and almost surely positive. Almost
  surely, `X` is continuous on `[0, ζ)` and solves the equation there. Values from `ζ` on play no
  role in the equation. `IsExplosionTime` adds that almost surely, if `ζ` is finite, `X` is
  unbounded on `[0, ζ)`.
- **Coefficient bounds.** `IsLipschitzCoefficients` uses the supremum of the distance between the
  paths up to `t`, and `HasLinearGrowthCoefficients` uses the running supremum of the norm. In both
  conditions the constant may depend on an upper bound for `t`. `IsBoundedCoefficients` uses one
  bound for all times, paths and entries.
- **Weak solutions.** `IsWeakSolutionLaw σ b Q` says that `Q` is the law of `X` on path space for
  some solution `(X, B)`. For a given initial law, `WeakExistence` asks for such a `Q` and
  `UniquenessInLaw` says there is at most one. The latter holds even if there is no solution.
- **Strong existence** (`StrongExistence`) asks for a solution on every basic triple with the
  given initial law. `IsBasicTriple` requires a right-continuous complete filtration `𝓕`, a
  Brownian motion for `𝓕` and an `𝓕 0`-measurable `ξ`. The solution starts at `ξ` almost surely.
- **Completion and augmentation.** For a filtration `𝓕` on `(Ω, m)`, `𝓕.completed P` adds all
  ambient `P`-null sets to each `𝓕 t`. The usual augmentation `𝓕.augmentation P` is
  `𝓕.rightCont.completed P`. Both filtrations live on `NullMeasurableSpace Ω P`, with the same
  points as `Ω`, the completed ambient σ-field and the measure `P.completion`.
- **Adaptedness.** At time `t` the three conditions are measurability for `𝓕 t` itself, for
  `𝓕.rightCont t`, the intersection of the `𝓕 s` over `s > t`, and for `𝓕.completed P t`,
  respectively. In the last case the value at `t` agrees almost surely with an `𝓕 t`-measurable
  random vector. The exceptional set may depend on `t`.
- **Strong solutions** (`IsStrongSolution σ b 𝓕 P B ξ X`). The continuous path `X` is adapted to
  `𝓕.completed P`, starts at `ξ` almost surely and solves the equation with `B` for
  `𝓕.augmentation P` and `P.completion`. In the existence and transfer theorems `B` is Brownian for
  `𝓕` itself and `ξ` is `𝓕 0`-measurable. Under the usual conditions the solution requirement
  reduces to `IsSDESolution` and the almost sure initial value.
- **The predictable representative** (32.14, 32.15). The definition also requires a process `Y` with
  `IsStronglyPredictable 𝓕 Y` and `Y 0 ω = ξ ω` for every `ω`, indistinguishable from `X` under `P`.
  For `𝓕 0`-measurable `ξ` this follows from the other conditions. The paths of `Y` are continuous
  almost surely. On the raw Wiener space there need be no modification with every path continuous
  that is adapted even to `𝓕.rightCont`.
- **Pathwise uniqueness** (`PathwiseUniqueness`) compares two solutions for the same filtration and
  Brownian motion. If their initial values agree almost surely and have the prescribed law, the
  paths agree almost surely.
- **Universal adaptedness.** At time `t`, `driverFiltration` is generated by `ξ` and the Brownian
  path up to `t`. `IsUniversallyAdapted F` requires `F(ξ, B)_t` to be measurable for the completion
  of this σ-field under every product of an initial law and Wiener measure. Borel measurability
  of `F` as a map to path space is a separate condition in 32.14.
- **The local martingale problem** (`IsLocalMartingaleProblemLaw`) uses the canonical process and
  the raw filtration. For each smooth `f` of compact support, `martingaleProblemProcess` is
  `f(X_t) - f(X_0) - ∫₀ᵗ A_s f(X_s) ds` and must be a local martingale. The progressive coefficients
  `a` and `b` must also be locally integrable in time along almost every path. Otherwise a divergent
  integral could count as `0`.
- **Well-posedness** (`IsWellPosed`) means existence of exactly one solution law for the specified
  initial law. `IsUniqueLocalMartingaleProblemLaw` also names that solution.
- **Extensions of the operator** (`LinearPMap.ExtendsSecondOrderOperator`, 32.11) agree with
  `secondOrderOperator` on all smooth functions of compact support. Uniqueness is among generators
  of Feller semigroups on `C₀(ℝ^d)`.

## One-dimensional equations and diffusions (Chapter 33)

- **Real equations** use `scalarDiffusion σ` and `scalarDrift b` to put `σ(X_t)` and `b(X_t)` into
  a one-entry matrix and a one-coordinate vector. The initial law is a measure on `Fin 1 → ℝ`.
- **The modulus of continuity** `w(h)` is `modulusOfContinuityOn Set.univ σ h`, taken over all pairs
  of real numbers at distance at most `h`. `HasDivergentModulus σ` means `∫₀^ε w(h)⁻² dh = ∞` for
  every `ε > 0`. The reciprocal is taken in `[0, ∞]`, so a constant `σ` satisfies the condition.
- **Pathwise uniqueness** (33.3) assumes this modulus condition in both cases. With a Lipschitz
  drift, neither coefficient need be bounded (`pathwiseUniqueness_of_lipschitzWith`). With a
  measurable drift, `pathwiseUniqueness_of_ne_zero` assumes both coefficients bounded and `σ`
  nowhere zero.
- **Comparison** uses the same filtration, Brownian motion and diffusion coefficient for both
  solutions. In `ae_forall_le_of_drift_le` (33.5) the order holds almost surely at all times.
  In `ae_forall_lt_of_drift_lt` (33.6) the initial values may coincide and the strict inequality
  holds almost surely at every positive time.
- **Singular sets** (`Measure.singularitySet`) consist of points whose every neighbourhood has
  infinite mass. The density of `reciprocalSquareMeasure σ` is `|σ|⁻²` in `[0, ∞]`, with value
  `∞` at a zero of `σ`. The driftless existence test in 33.1 compares the singular set of
  this measure with the zero set of `σ`.
- **Occupation densities** (`IsContinuousOccupationDensity`) use `L y t ω`, with the level
  first. Almost surely `L` is nonnegative and jointly continuous in level and time, and
  for all `t` it gives the density of the image of Lebesgue time on `[0, t]` under the path.
  For Brownian motion this is the local time of Tanaka's formula for `|B - y|`.
- **Local-time clocks.** `levelClock ν L` integrates `L` against `ν` in `[0, ∞]` and can jump
  to `∞`. `clockChangedProcess A B` evaluates `B` at `inverseRate A t`, the infimum of times
  when `A` strictly exceeds `t`. When that inverse is `⊤`, the function uses `B 0` as a junk
  value. With Lebesgue `ν` and a continuous path with occupation density, the clock is the
  identity almost surely at all times.
- **Diffusions in an interval** (`ProbabilityTheory.IsDiffusion`) are given by a probability
  kernel on continuous paths in `EReal`. For `x ∈ I`, the path stays in the extended closure
  of `I` almost surely under `P_x`. Every starting state outside `I` has the constant path
  law, so an excluded endpoint acts as its own absorbing state. The strong Markov property
  uses the right-continuous canonical filtration.
- **Hitting and exit times.** `firstHitTime` includes time `0` and is `⊤` if the path never
  hits the specified state. `firstHitTimePair` is the minimum of two such times, for
  endpoints that may be infinite. `meanExitTime` takes their mean in `[0, ∞]`.
- **Scale functions.** `IsScaleFunction I P p` requires continuity and strict increase on `I`
  and tests the stopped martingale for `a, b ∈ I` and `x ∈ [a, b]`. `scaledExitProcess` clamps
  the real value of the stopped path to `[a, b]` before applying `p`. `IsOnNaturalScale`
  uses the identity as `p`.
- **Brownian time-change measures.** `IsTimeChangeMeasure I P ν` requires zero mass off the
  real closure of `I` and finite positive mass on every nondegenerate closed subinterval of
  its interior. For each real starting point in the closure it equates the diffusion law
  and the Brownian time-change law as measures on `ℝ≥0 → EReal`.
- **Speed measures.** `IsSpeedMeasure` adds an infinite atom at every finite absorbing
  endpoint, whether included in `I` or excluded. For a regular diffusion on natural scale
  this specifies a unique speed measure. Standard Brownian motion has Lebesgue speed
  measure, and the driftless equation in `ClockLaws` gives density `σ⁻²` on the interior
  when `σ` is nowhere zero there.
- **The interval Green function** (`intervalGreenFunction`) is normalized as the expected
  Brownian local time at exit. For finite `a < b` it uses the positive part of
  `2 (min x y - a) (b - max x y) / (b - a)`. It vanishes at finite endpoints for
  `x ∈ [a, b]`, so an infinite endpoint atom contributes zero. It is `∞` for the whole line,
  and in 33.10 integrating it against the time-change measure gives `meanExitTime`.
- **Regularity and boundary behaviour.** `intervalEndpoints` takes the extended closure
  minus the real interior. `IsRegularDiffusion` requires nonempty interior and positive
  probability of hitting each state in `I` from each interior starting point.
  `IsAccessiblePoint` asks for a finite hit with positive probability from some interior
  point. `IsReflectingPoint` asks that the visit times have empty interior almost surely
  under `P_e`, while `IsAbsorbingPoint` asks that the path be constant under `P_e`.
- **Entrance boundaries.** `IsEntranceBoundary` requires an inaccessible endpoint `e` and,
  for each interior `x`, a positive uniform lower bound on the chance of hitting `x` by
  some finite time from interior points between `e` and `x`. `withEntranceBoundaries` adds
  these endpoints to `I` in `EReal`. In 33.13 the Feller operators use test functions
  extended by zero off this enlarged state space.
- **Recurrence.** `IsRecurrentDiffusion` requires an almost sure finite hit of each target
  in `I` from each start in `I`, with the null set allowed to depend on both.
  `IsNullRecurrentDiffusion` adds that the probability of being in each compact subset of
  `I` tends to zero. `IsPositiveRecurrentDiffusion` is recurrence with null recurrence
  excluded.
- **Ergodicity and invariant laws.** `IsErgodicDiffusion I P ν` adds to recurrence convergence
  against bounded continuous tests on `ℝ`, applied to `X_t.toReal`, with limit measure
  `(ν I)⁻¹ • ν`. The conversion sends both infinities to zero. `IsInvariantDiffusionLaw`
  requires a probability measure carried by `I`, invariant after embedding it in `EReal`
  and applying the time-`t` transition kernel for each `t`.
- **Products of Feller processes** (33.16). `IsProductSemigroup` specifies the action on
  products of two `C₀` functions. `OnePoint.prodMk` sends the pair to the single cemetery of
  `OnePoint (S × S')` as soon as either component is at its cemetery. The result with state
  space `OnePoint S × OnePoint S'` lets the surviving component continue.

## Brownian potential theory (Chapter 34)

- **Brownian motion.** For `E = EuclideanSpace ℝ (Fin d)`, `Q` is a kernel from `E` to
  `ContinuousPath E`. `IsBrownianFamily Q` means that under `Q x` the path minus `x` is standard
  Brownian motion. Domains are open sets and need not be connected.
- **The Cauchy problem.** `IsCauchySolutionOn` requires `ContDiffOneTwoOn`, with the time derivative
  and the first two space derivatives jointly continuous. Time derivatives are taken within the
  given interval, hence from the right at `0` on `[0, ∞)`.
- **Feynman–Kac** (34.1). `feynmanKacTransition` counts only paths still alive at `t`. Part (i)
  represents bounded classical solutions for a nonexplosive Feller diffusion, allowing killing
  inside the state space. In (ii) the potential is bounded, continuous and nonnegative, the initial
  function belongs to the generator domain and the derivative is in the norm of `C₀`.
- **Uniqueness in law** (34.2). The Cauchy criterion uses one `ε > 0` for all smooth initial
  functions `f` of compact support. Each must admit a bounded solution (`IsCauchySolutionOn`)
  on `[0, ε]` with potential `0`. The bound may depend on `f`.
- **Spherical means.** `HasMeanValueProperty` requires measurability and local boundedness on `D`.
  The average is taken with `sphereUniform x r` for every closed ball of positive radius contained
  in `D`. In dimension `1` the two endpoints have mass `1/2` each.
- **Exit times.** `domainExitTime D` is the infimum of the strictly positive times outside `D`, with
  value `⊤` if there are none. `firstExitTime` also tests time `0`. The two agree for continuous
  paths started inside an open set.
- **Regular boundary points.** `IsRegularBoundaryPoint Q D a` means that `a` is on the boundary and
  the exit time is `0` almost surely under `Q a`. For a closed set `K`, regularity of its boundary
  is `HasRegularBoundary Q Kᶜ`.
- **The Dirichlet problem.** `IsDirichletSolution D f u` requires `u` harmonic in `D`, continuous on
  its closure and equal to `f` on its boundary. `exitExpectation` counts only finite exits.
  Uniqueness in 34.5 (ii) is among bounded solutions and assumes almost sure exit from every
  starting point in `D`.
- **Hitting kernels.** `hittingKernel` uses `hittingPos` and counts only hits strictly before the
  lifetime. The required measurability is proved for continuous paths and sets closed relative to
  an open set `D` when the lifetime is the exit time from `D`.
- **Green functions.** `greenFunction` integrates `killedDensity` over time. Both vanish outside
  `D × D`. The Green function and `greenPotential` take values in `[0, ∞]` and are defined even
  on open sets that are not Greenian. The potential of `f ≥ 0` is that of `volume.withDensity f`.
- **Greenian open sets** (`IsGreenian`) are all open sets in dimension at least `3`. In lower
  dimensions Brownian motion must leave almost surely from every point of the set. For a connected
  open set it suffices to check this at one point.
- **Superharmonic functions** (`IsSuperharmonicOn`) are measurable on `D` and take values in
  `[0, ∞]`. On every closed ball of positive radius in `D`, the spherical mean is at most the value
  at the centre. Lower semicontinuity is a separate condition.
- **Excessive functions** (`IsExcessiveOn`) may also take the value `∞`, where the book considers
  finite functions. They are measurable on `D` and satisfy `T_t f ≤ f` and `T_t f → f` as `t ↓ 0`
  there. The operator `killedTransitionENNReal` integrates only over `{t < ζ_D}`.

### Green functions, capacities and additive functionals (34.8 to 34.32)

- **Green function normalization** (34.8). For any open `D`, connected or not, `greenFunction`
  is symmetric and uses Brownian motion with generator `½ Δ`. For Greenian `D` it is finite off
  the diagonal, and for `x ∈ D` its value at `(x, x)` is `∞` exactly when `d ≥ 2`. In dimension
  `1`, for `D = (-1, 1)` and `x ∈ D`, `g^D(x, 0) = 1 - |x|`. The equilibrium measure of `{0}`
  there is `Measure.dirac 0` and its capacity is `1` (`equilibriumMeasure_singleton_zero`).
- **Measures on an open set** (34.11). A measure on `D` is a measure on `ℝ^d` with `μ Dᶜ = 0`.
  In `eq_of_greenPotential_ae_eq` it suffices that the two potentials agree and be finite
  Lebesgue-almost everywhere on `D`. Neither finiteness of the measures nor the Greenian
  property of `D` is required.
- **Sweeping** (34.12). `IsRegularClosedIn Q D B` requires `B` closed in `D` and almost sure
  immediate hitting of `B` from each point of `frontier B ∩ D`. The compact members form
  `regularCompacts Q D`. For a measure `μ` on `D`, sweeping applies `μ.bind` to the hitting
  kernel for `B` before exit from `D`. If the potential of `μ` is finite everywhere on `B`,
  this gives the unique measure on `B` with that potential on `B`.
- **Last exit.** `lastExitTime D K` is the supremum of the visit times to `K` strictly before
  `ζ_D`. It is `0` for no visit or a visit at time `0` alone, and `⊤` for unbounded visit times.
  For compact `K` and Greenian `D` it is almost surely finite from each starting point.
  `quittingKernel Q D K` records the position at this time `γ` only on `{0 < γ < ∞}`.
- **Equilibrium measures** (34.14). `IsEquilibriumMeasure Q D K μ` requires a finite measure
  carried by `∂K` with `quittingKernel Q D K x = μ.withDensity (greenFunction Q D x)` for every
  `x ∈ D`. `equilibriumMeasure Q D K` chooses such a measure if one exists and is `0` otherwise.
  For compact `K ⊆ D` and Greenian `D` it exists uniquely even without regularity of the boundary.
  It is diffuse for `d ≥ 2`.
- **Green capacity** (34.14 to 34.16). `greenCapacity Q D K` is the total mass of the chosen
  measure, finite though written in `[0, ∞]`. For compact `K` in Greenian `D`, the potential
  of that measure on `D` is the probability of hitting `K` before exit. For
  `K ∈ regularCompacts Q D`, potential `1` on `K` characterizes the measure among measures on
  `K`. On this class the real capacity is alternating (`isAlternatingOn_greenCapacity`).
- **The condenser** (34.17). `IsCondenserMeasure Q D B K ν` requires a signed measure carried
  by `B ∪ K` with `G^D |ν|` finite there. It writes the prescribed potentials `0` on `B` and `1`
  on `K` as `G^D ν⁺ = G^D ν⁻` and `G^D ν⁺ = 1 + G^D ν⁻`, respectively.
- **Reversal at last exit** (34.18). `map_stopped_lastExitTime_eq_map_reversed` compares the
  laws of `X_{t ∧ γ}` and `X_{(γ - t)₊}` on the product σ-field. The initial measure is the
  equilibrium measure without normalization. Both maps replace `γ = ∞` by `0` on this null event.
- **Excursions** (34.19). For open `D ⊆ D'` and compact `K ⊆ D`, `excursionHittingTime` and
  `excursionQuittingTime` number from `0` the excursions in `D` reaching `K` before exit from
  `D'`. The first hit uses `hittingTimeBeforeExit D' K`, with value `⊤` unless the hit precedes
  exit. The hitting times are stopping times for the right-continuous path filtration, while the
  quitting times need not be. `extendedHittingKernel` and `extendedQuittingKernel` sum
  `valueKernel` over the respective times, counting each finite time, including `0`.
- **Dependence on the sets** (34.16, 34.20). For monotone sequences in `regularCompacts Q D`
  with limit in the same class, convergence of the equilibrium measures is weak convergence
  in `FiniteMeasure` on `ℝ^d`. For increasing sets the limit is the union itself. For fixed
  regular compact `K`, enlarging the Greenian open set decreases the equilibrium measure
  (`equilibriumMeasure_anti_domain`). In 34.20 convergence holds on every set, and for decreasing
  open sets the intersection itself must be open.
- **Processes before a lifetime.** `IsContinuousLocalMartingaleBefore` and `IsCompensatorBefore`
  test representatives stopped at times announcing `ζ`. The representatives agree with the
  given processes outside one null set for all `t < ζ`. At and after `ζ` the given values are
  unrestricted, even at `0` if `ζ = 0`. The given local martingale need not itself be adapted.
- **Additive functionals of the killed motion.** `IsKilledAdditiveFunctional Q D A` uses the
  uncompleted right-continuous path filtration and the laws `Q x` for `x ∈ D`. Almost surely
  `A` is continuous, nondecreasing, starts at `0` and stays constant from `ζ_D` on. It is finite
  at every finite time, including a finite exit. In the addition formula for `s < ζ_D` the
  null set may depend on `x` and `s` but is common to all `t`.
- **Excessive functions along paths** (34.29, 34.30). `valueInDomain D f` is real, with value
  `0` outside `D` and wherever `f = ∞`. For `f` excessive and finite on `D`, one killed
  functional `A` compensates `-f(X)` before `ζ_D` for every initial probability on `D`. Under
  each `Q x`, `x ∈ D`, uniqueness holds outside one null set for `A` at all times and for the
  continuous local martingale `f(X) + A` at all `t < ζ_D`. After a shift by `h > 0`,
  `isCompensatorBefore_shift` uses the exit time of the shifted path, whereas
  `isContinuousLocalMartingaleBefore_shift` uses the remaining lifetime `(ζ_D - h)₊`.
- **Harmonic minorants** (34.31). For locally bounded `f ≥ 0` on `D`, excessiveness is equivalent
  to `f = additivePotential Q A 0 + h` there with a killed functional `A` and harmonic `h ≥ 0`.
  `IsGreatestHarmonicMinorant f h D` compares `h` with every real harmonic minorant, including
  those that change sign. Uniqueness of `h` is on `D`.
- **Induced functionals** (34.32). `IsInducedAdditiveFunctional Q ν A` relates `ν` to an unkilled
  functional by `E_x A_{ζ_D} = G^D ν(x)` for every bounded open `D` and `x ∈ D`. The exit value
  is `terminalValue` of the stopped process, a supremum in `[0, ∞]`. `HasBoundedGreenPotentials`
  asks for a finite bound on `G^D ν` on each such `D`, allowed to depend on `D`. Under this
  hypothesis one can choose `A` for all open sets at once, with both sides possibly infinite
  on unbounded sets.

## Random closed sets (Chapters 23 and 34)

- **Closed sets.** `FellCloseds S` consists of all closed subsets of `S`, including `∅`.
  The Fell topology is generated by hitting open sets and missing compact sets. For a metric
  with compact closed balls, convergence is pointwise convergence of the distance functions
  (`Metric.infEDist`), with distance `∞` to `∅`.
- **Random closed sets** take values in `FellCloseds S` with its Borel σ-field. For `S` locally
  compact, Hausdorff and second countable, this space is compact and metrizable. The events
  `FellCloseds.hit G` for open `G` generate the σ-field, as do the hits of compact sets.
- **Hitting functions.** `hittingFunction φ P B` is the outer measure of `{φ ∩ B ≠ ∅}` as a real
  number, for any set `B`. Infinite mass gives `0`. Under the preceding hypotheses on `S`, for
  `φ` almost everywhere measurable and `P` a probability measure, hits of Borel sets are measurable
  for the completion of `P`. The hitting function is alternating on all Borel sets.
- **Separating classes.** `IsSeparatingClass 𝒰` asks that each member have compact closure and
  that for each compact `K` in an open `G` some `U ∈ 𝒰` satisfy `K ⊆ U ⊆ G`. The members need
  not be Borel. In 34.22 the hitting function on such a class determines the law.
- **Inner and outer capacities.** `innerCapacity 𝒰 h G` is the supremum of `h U` over `U ∈ 𝒰`
  with `closure U ⊆ G`. A real supremum is `0` if the values are unbounded above. In `[0, ∞]`
  it is then `∞`. `outerCapacity 𝒰 h K` takes the infimum over `U ∈ 𝒰` with `K ⊆ interior U`.
- **Choquet's theorem** (34.22). For a separating class closed under finite unions and
  `IsAlternatingOn p 𝒰` with `p ∅ = 0` and `p ≤ 1` on `𝒰`, the random closed set is the identity
  on `FellCloseds S` with a suitable probability law. Its hitting function agrees with the inner
  capacity on open sets and the outer capacity on compact sets.
- **Convergence in law** (23.24). With the Borel σ-field on `S`, `hittingContinuitySets ψ P`
  consists of the relatively compact Borel sets whose interior and closure the limit `ψ` hits
  with equal probabilities. For almost everywhere measurable maps, `TendstoInLaw` is equivalent
  to convergence of hitting probabilities on any separating class with this equality. The
  tests may even be non-Borel, using outer probabilities of hits or, equivalently, of misses.
- **Poisson unions and Green capacity** (34.21). `FellCloseds.atomUnion` takes the closure of
  the union of the closed sets of positive singleton mass. For a Poisson process with finite
  mean number of hits on each compact set the union is already closed almost surely.
  For open Greenian `D` the intensity on `FellCloseds D`, the space of relatively closed sets
  in `D`, is uniquely specified by zero mass at `∅` and hit mass `greenCapacity Q D K` for
  `K ∈ regularCompacts Q D`. This capacity is minus the logarithm of the probability that
  the union misses `K`.

## Stochastic differential geometry (Chapter 35)

- **Manifolds.** `S` is a smooth manifold in the sense of Mathlib. Finite dimension, the absence of a
  boundary, the Hausdorff property and a countable base are hypotheses of the statements whose proof
  uses them, and only of these. `ℝⁿ` and all finite-dimensional spaces are examples.
- **Forms.** `SmoothOneForm` and `SmoothBilinearForm` are linear and bilinear forms on the tangent
  spaces that depend smoothly on the point. A bilinear form need not be symmetric.
- **Connections** (`HessianConnection`) are linear maps `f ↦ ∇f` from the smooth functions to the
  symmetric bilinear forms, with `∇f² = 2f ∇f + 2 df ⊗ df`. In differential geometry such a map is
  the Hessian of a torsion-free connection. `flatConnection` is the second derivative on a vector
  space.
- **Coordinates.** `LocalCoordinates I S n` are diffeomorphisms from an open part of `S` onto an open
  part of `ℝⁿ`, not only the charts of a given atlas. `IsChristoffelSymbol` gives the formula
  `(∇f)_{ij} = ∂²_{ij} f - ∑ Γ^k_{ij} ∂_k f` on the domain of the coordinates.
- **Affine maps and geodesics.** `IsAffineMap` asks that the connections correspond under the
  pull-back. A geodesic for a connection (`IsGeodesicOn`) is a parametrized affine curve on an open
  interval. `IsGeodesicOnInterval` is for the other intervals, as the restriction of one on a larger
  open interval.
- **Convex functions.** `HessianConnection.IsConvex` says that `∇f(u, u) ≥ 0` for every tangent
  vector `u`. For a function that is smooth only on an open set, `HessianConnection.IsConvexOn` computes
  `∇f` at a point with any smooth function on `S` that agrees with it near this point.
- **Semimartingales in `S`** (`IsManifoldSemimartingale`) have almost surely continuous paths, and
  `f(X)` is a real semimartingale for every smooth `f`. They are defined for all times.
  `IsManifoldSemimartingaleBefore` is for processes on `[0, ζ)`, by stopping at times that announce
  the lifetime `ζ`.
- **The process `b[X]`** (`IsManifoldCovariation`) and **the integral of a form along `X`**
  (`IsManifoldStratonovichIntegral`) are required to satisfy the formula of the definition for every
  representation of the form by smooth functions, also after multiplication by a smooth function,
  which allows for the use of charts. Theorems 35.1 and 35.2 give existence and uniqueness up to
  indistinguishability.
- **Martingales for a connection** (`IsConnectionMartingale`) are the semimartingales `X` such that
  `f(X) - ½ ∇f[X]` is a continuous local martingale for every smooth `f`. `IsConnectionMartingaleBefore`
  is for processes on `[0, ζ)`.
- **Embedded submanifolds.** A smooth embedding `φ : S → F` identifies `S` topologically
  with its image and is a smooth immersion. `embeddedTangentSpace` is the range of `dφ` at
  the point. `tangentProjectionMatrix` gives the ambient orthogonal projector, while
  `tangentialProjection` returns a vector in the intrinsic tangent space. The latter uses
  the inverse of the pulled-back inner product, with value `0` if that map is singular.
- **Orthogonal retractions and induced connections.** `IsOrthogonalRetractionOn` asks for a
  smooth retraction `π` on an open neighbourhood of the image, with `y - φ (π y)` normal
  at `π y`. The condition is on that neighbourhood and requires only orthogonality of the
  displacement. `HessianConnection.IsInducedByEmbedding` uses the second derivative of
  `f ∘ π` on the images of two tangent vectors under `dφ`. `HessianConnection.IsInducedBy`
  uses any smooth local extension of `f` whose derivative vanishes in the normal directions
  at the point.
- **Metrics and isometric embeddings.** `SmoothRiemannianMetric` supplies the metric as
  explicit data. `IsIsometricEmbedding` requires a smooth embedding and pulls back the metric
  by `dφ` in both slots. It preserves tangent lengths and the length and energy of
  differentiable curves. `HessianConnection.IsRiemannianConnection` identifies the Hessian
  associated with Mathlib's Levi-Civita connection for the supplied metric.
- **Metric geodesics and normal coordinates.** `IsMetricGeodesicOn` tests stationarity of
  `curveEnergy` on every compact subinterval under smooth variations with fixed endpoints.
  The energy integrates `½ ‖γ̇‖²`, and `curveLength` integrates `‖γ̇‖`.
  `LocalCoordinates.IsNormalAt` asks for an orthonormal coordinate basis at `x` and sends
  metric geodesics through `x` that stay in the chart to straight lines at constant velocity.
- **Announced lifetimes.** `IsAnnouncedBy` uses stopping times `σ n` that almost surely
  increase to `ζ` and are all strictly below it where `ζ > 0`. Where `ζ = ∞` the stops
  are finite, and where `ζ = 0` they are all `0`, almost surely. The process is still an
  `S`-valued function at all times. Tests on the stopped paths use values before a positive
  lifetime almost surely, and use the initial value on the zero-lifetime event.
- **The projection equation.** `IsStratonovichProjectionBefore` relates an ambient driver
  `X` to an `S`-valued process `Y`. It asks for the embedded initial value to be measurable
  at time `0`. At each announcing stop it tests the coordinate equation
  `d(φ ∘ Y) = P(Y) ∘ dX`, with the tangent projector `P` evaluated on `S`. The integral
  equations hold up to indistinguishability, with one null set for all times for each stop
  and coordinate.
- **Maximal projections.** `IsMaximalProjection` adds an almost surely positive lifetime
  and `IsManifoldExplosionTime` to the projection equation. At a finite explosion time,
  almost surely each compact subset of `S` misses some value of the path before `ζ`.
  The path may return to a compact set after leaving it.
- **Drift.** `IsConnectionDriftProcess` gives an adapted finite-variation process `A_f`
  starting at `0` almost surely, for which `f(X) - ½ ∇f[X] - A_f` is a continuous local
  martingale. `IsLocalDrift` subtracts `∫ df(A) dt` in place of `A_f`, with `A` tangent
  along `X`. `IsAbsolutelyContinuousProcess` tests `|dA_f| ≪ dt` on almost every continuous
  path of locally finite variation. `IsNormalDrift` subtracts `∫ H dC` from the embedded
  coordinates, with `H` bounded and normal and `C` almost surely continuous and nondecreasing.
- **Diffusion rates.** `IsLocalDiffusionRate` tests a tensor `C` along `X`, represented as a
  continuous linear functional on bilinear forms on the tangent space. It requires symmetry
  under exchange of the two arguments at every time and outcome. For each smooth `b`,
  `∫ C(b) dt` is a version of `b[X]`, with the full covariation as its normalization.
  The definition uses only the manifold structure and the process, without a connection.
- **The rate martingale problem.** `IsRateMartingaleProblemSolution` subtracts the time
  integral of `df(A) + ½ C(∇f)` from `f(X)`. The scalar rate tests are strongly progressive
  and almost surely locally integrable in time. Under the hypotheses of 35.15, rates are
  unique for almost every outcome and then for almost every time. `IsLocalDriftBefore` and
  `IsLocalDiffusionRateBefore` use the scalar rates on `{t < ζ, t ≤ σ n}` and use `0` elsewhere.
- **Projected rates.** `mapTensor L` applies `L` in both tensor slots, giving `L C Lᵀ`
  in coordinates. The diffusion rate of an embedded process is sent forward by `dφ`, and
  the diffusion rate of a projection solution uses the tangential projection of the driver
  in both slots. Its drift rate is the tangential projection of the driver's drift plus
  `½ ∑ᵢⱼ Kⁱʲ tangentialCorrection(eᵢ, eⱼ)`, where `K` is the driver's diffusion matrix.
  The added term vanishes when `K` is a scalar matrix.
- **Isotropy and Brownian speed.** `IsIsotropicMartingale` tests that each pair of smooth
  functions with equal gradient lengths everywhere has a common quadratic variation along
  the connection martingale. In the projection theorem the isotropic clock `C` is the
  quadratic variation of each ambient coordinate, and the metric covariation of the projected
  process is `d C` at the announcing stops, where `d` is the dimension of `S`.
  `IsManifoldBrownianMotion` prescribes `ρ[B]_t = d t`, giving a unit clock for `d > 0`.
  `IsManifoldBrownianMotionBefore` prescribes `d (t ∧ σ n)` on each stopped process.
- **Traces and the Laplacian.** `metricTrace` sums `b(eᵢ, eᵢ)` in a metric-orthonormal basis.
  `metricLaplacian` takes this trace of the Hessian for the supplied connection. `IsHarmonicMap`
  equates the Laplacian of each pulled-back smooth function with the metric trace of the
  pulled-back target Hessian.
- **Measurable and smooth fields.** `IsMeasurableVectorField` tests the real functions `df(a)`.
  `IsMeasurableTensorField` and `IsSmoothTensorField` test `x ↦ c(x)(b(x))` for every smooth
  bilinear form `b`. A tensor acts as a continuous linear functional on the bilinear forms
  at its point.
- **Rate operators** (`IsRateOperator`) are real-linear maps from smooth bilinear forms
  to smooth functions that also commute with multiplication by smooth functions. They
  are unchanged by transposing the form and are nonnegative on forms with nonnegative
  diagonal. In 35.19 the covariation rate is `L b`, and the generator is `½ L(∇f)`.
- **Diffusion families.** `IsDiffusionFamily` puts the laws `κ x` on `FellerPath S`, with
  state space `OnePoint S` and absorbing cemetery `∞`. For every initial probability
  `ν`, the canonical process under `ν.bind κ` satisfies `MeasureTheory.IsDiffusion` for
  the right-continuous canonical filtration. Paths are almost surely continuous, and the
  strong Markov equality is almost sure on `{τ < ∞}` for each optional time and path event.
- **Autonomous rate problems.** `IsRateProblemLaw` asks for the law on `ℝ≥0 → S` of an
  all-time solution on some filtered probability space with the usual conditions and
  rates `a(X_t)` and `c(X_t)`. `IsRateProblemWellPosed` requires exactly one such law for
  the specified initial law.
- **Maximal solutions.** `IsMaximalRateSolution` tests the rates on paths stopped at times
  announcing an almost surely positive lifetime `ζ`. On finite lifetimes each compact
  set misses some pre-lifetime path value, almost surely. `killedProcess` takes values in
  `S` before `ζ` and at the cemetery from `ζ` on. For the smooth rates of 35.18, uniqueness
  is equality of these killed path laws for a common initial law.
- **Smooth generators.** `HasSmoothGenerator` tests the limit of `(E_x f(X_t) - f(x)) / t`
  as `t ↓ 0`, uniformly in `x ∈ S`, for smooth compactly supported `f` extended by zero at
  the cemetery. Preservation of `C₀(S)` is a separate Feller condition. The generator for
  smooth rates in 35.18 is `df(a) + ½ c(∇f)`, and for Brownian motion in 35.23 it is `½ Δ`.
- **Trace clocks.** `IsTraceClock` asks for one adapted, almost surely nondecreasing and
  right-continuous clock `T` starting at zero, with `b[M] = ∫ (tr b)(M_s) dT_s` in the
  sense of `IsManifoldCovariation`. In positive dimension `n`, for an isotropic
  martingale this agrees with `IsRateProcess`, which specifies `ρ[M] / n` up to
  indistinguishability. In dimension zero the trace formula allows any such increasing
  clock for the martingale, and the rate process is indistinguishable from zero.
- **Brownian time change** (35.22). The representation with `IsManifoldBrownianMotionBefore`
  uses the inverse-clock filtration on a standard extension. Almost surely the clock
  stays strictly below the Brownian lifetime at all finite times, and `M_t = B_{T_t}`
  holds on the extension with one null set for all times.
- **Left increments on Lie groups.** `IsContinuousLeftLevyProcess` uses the increments
  `X_s⁻¹ X_t` and independence from `𝓕 s`, with an arbitrary initial value. In 35.25 the
  same filtration is used for the rates, with the connection of an `IsLeftInvariantMetric`.
  `IsLeftInvariantVectorField` transports the vector by the derivative of left translation,
  and `IsLeftInvariantTensorField` transports the tensor in both slots. The two rate
  identities hold for `P`-almost every outcome and then for Lebesgue-almost every time.

## Appendices

- **Measurable selections** (A1.2). For measurable `A ⊆ Ω × S` and a standard Borel space `S`, the
  selection `ξ : B → S` is defined on a measurable subset `B` of `Prod.fst '' A` with
  `P (Prod.fst '' A \ B) = 0`, using outer measure. It satisfies `(ω, ξ ω) ∈ A` everywhere on `B`. A
  measurable selection on all of `Ω` with this property almost surely on the projection exists
  exactly when `S` is nonempty.
- **Supporting and separating hyperplanes** (A3.2) have the form `{x | f x = a}` for a nonzero
  `f : StrongDual ℝ E` in a finite-dimensional real normed space. A supporting hyperplane at `x`
  uses `a = f x`, even when `x` belongs only to the boundary of the convex set. Separation of `M`
  and `N` means `f x ≤ a ≤ f y` for `x ∈ M` and `y ∈ N`.
- **Reflexivity and the dual topologies** (A3.5). `NormedSpace.IsReflexive 𝕜 X` means that
  `x ↦ (f ↦ f x)` maps `X` onto its continuous double dual. On `StrongDual 𝕜 X` the norm topology is
  the default one. The weak and weak-star topologies are `TopologicalSpace.induced` by
  `toWeakSpace 𝕜 (StrongDual 𝕜 X)` and `StrongDual.toWeakDual`, respectively. For topologies
  `τ ≤ τ'` means `τ` is finer.
- **Adjoints** (A4.2, A4.3). `ContinuousLinearMap.dualAdjoint` maps a bounded linear form `f` to
  `f ∘ A`, between dual spaces. Mathlib's `ContinuousLinearMap.adjoint` is the adjoint on Hilbert
  spaces.
- **Hilbert space isomorphisms** (A3.8, A4.4) are surjective linear isometries, written `H ≃ₗᵢ[ℝ] K`
  in the real case. For σ-finite `μ` on a countably separated space, infinite dimension of `L²(μ)`
  means that no finite set carries `μ`. A unitary operator `U ∈ unitary (H →L[𝕜] H)` on a real or
  complex Hilbert space satisfies `U U* = U* U = I`. Equivalently it is a surjective isometry, or
  sends an orthonormal basis onto an orthonormal basis (`unitary_tfae`).
- **Orthogonal projections** (A4.5, A4.8). For `M : ClosedSubmodule 𝕜 H`,
  `M.toSubmodule.starProjection` is an operator from `H` to `H` sending `x` to the nearest point of
  `M`. The intersection of two closed subspaces is `M ⊓ N`. In the real case
  `Submodule.CondOrthogonal` given their intersection asks that their projections onto its
  orthogonal complement be orthogonal. This is equivalent to commutation of their projections onto
  `M` and `N`.
- **Continuous functions** (A5.1). `C(T, S)` carries the compact-open topology, which for metric `S`
  gives uniform convergence on compact sets. For locally compact `T` with a countable base and
  Polish `S` the space is Polish. For such `T` and regular `S` with a countable base, its Borel
  σ-field is generated by the evaluations.
- **Relative compactness** (A5.2) of `A` means `IsCompact (closure A)`.
  `modulusOfContinuityOn K x h` is the supremum in `[0, ∞]` of the distances between `x s` and `x t`
  for `s, t ∈ K` with `dist s t ≤ h`. For locally compact pseudometric `T` and complete metric `S`,
  the criterion tests relative compactness of the values at each point of a dense set and
  convergence of the modulus to zero as `h ↓ 0`, uniformly over `x ∈ A`, for each compact `K`.
- **Path spaces, measures and closed sets.** For A5.3 and A5.4 see *The Skorohod topology* in
  Chapter 23, and for A5.5 to A5.7 see the vague and weak topologies and measure-valued paths in the
  same chapter. For A6.1 to A6.3 see *Random closed sets* (Chapters 23 and 34). For A6.4 see the
  projective limit in 24.12, under *Large deviations*.
- **Inner radius** (A6.5). `Metric.innerRadius B` is the supremum in `[0, ∞]` of the radii of open
  balls contained in `B`, whether or not a largest ball exists. The bound for
  `Metric.cthickening ε (frontier B)` uses the points at distance at most `ε` from the boundary and
  assumes `ε > 0` and `0 < r_B < ∞`. Its right-hand side `2 ((1 + ε / r_B)^d - 1) λ^d B` is computed
  in `[0, ∞]`, where `ε / 0 = ∞`, `ε / ∞ = 0` and `0 * ∞ = 0`.
- **Chains** (A6.6). `IsChain (· ≤ ·) A` includes the empty chain. Requiring an upper bound in `S`
  for every chain therefore implies that `S` is nonempty. A maximal element `m` satisfies
  `m ≤ s → s = m` for every `s`.
- **Vector fields and forms** (A7.1 to A7.3). A vector field assigns to each `x` a vector in
  `TangentSpace I x` and acts on functions by `mvfderiv I f x (u x)`. A one-form assigns a
  continuous real linear form on that space, and a bilinear form a continuous real bilinear form,
  without a symmetry condition. The notation `Cₛ^∞` for vector fields and the types
  `SmoothOneForm I S` and `SmoothBilinearForm I S` require smooth sections, differentiable to every
  order.
- **Local flows and Lie derivatives** (A7.4, A7.5). `IsLocalFlowAt u x F` requires, near `(0, x)`,
  joint smoothness of `F t y`, `F 0 y = y` and velocity `u (F t y)` in time. Elsewhere `F` is
  unrestricted. `IsLieDerivativeOneForm u α β` and `IsLieDerivativeBilinearForm u b β` require at
  every `x`, for every such flow, that the pull-back by `F t` at `x` have derivative `β x` at
  `t = 0`. Where there is no local flow this imposes no condition.
