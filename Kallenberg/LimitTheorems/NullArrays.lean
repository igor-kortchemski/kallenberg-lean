/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.EMetricSpace.Weak
public import Kallenberg.LimitTheorems.CharacteristicFunctions
public import Kallenberg.Internal.LimitTheorems.ImportsNullArrays

/-! # Null arrays, Poisson and Gaussian convergence

[kallenberg2021], 6.6 to 6.8, 6.12, 6.13, 6.16.

Conventions: all terms of an array live on one probability space `(Ω, P)`, and the limit variables
on their own space `(Ω', P')`. Rows are `Fin (m n)` for real or vector terms, and an arbitrary
countable type `ι n` for nonnegative terms (6.6, 6.7, 6.8, 6.16), as the book allows. Sums of
countable rows of nonnegative terms are taken in `ℝ≥0∞`; in 6.16 they are viewed in `EReal`, to be
compared with a real Gaussian limit. Truncated moments are integrals of bounded measurable
functions, or lower Lebesgue integrals; the variances in 6.13 and in the countable form of 6.16 are
`evariance`, with values in `[0, ∞]`.

The definition of a null array includes the independence of the terms within each row; nothing is
assumed between different rows. In 6.6 and 6.13 the theorems assume this independence explicitly.
The propositions whose names end in `WithoutIndependence` are the readings in which it is not
assumed; each comes with a counterexample. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-- [kallenberg2021], definition before Lemma 6.6: a null array is a triangular array of random
elements of a normed group with rows `ι n`, measurable, independent within each row, such that
`sup_j E(‖ξ n j‖ ∧ 1) → 0`; the truncated means are lower integrals, so they have no junk value, and
the supremum over an empty row is `0`. -/
structure IsNullArray {Ω : Type*} [MeasurableSpace Ω] {ι : ℕ → Type*} {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] (ξ : (n : ℕ) → ι n → Ω → E) (P : Measure Ω) :
    Prop where
  /-- Every term of the array is a random element (measurable). -/
  measurable : ∀ n j, Measurable (ξ n j)
  /-- The terms of each row are independent. -/
  iIndepFun_row : ∀ n, iIndepFun (ξ n) P
  /-- The truncated means `E(‖ξ n j‖ ∧ 1)` tend to `0` uniformly in `j`. -/
  tendsto_iSup_lintegral : Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) atTop (𝓝 0)

/-- [kallenberg2021], Theorems 6.12 and 6.16, equivalence of (i) and (i′), reusable form: for a
null array of real random variables with finite rows, `∑_j P{|ξ n j| > ε} → 0` for every `ε > 0`
iff the row maxima of `|ξ n j|` tend to `0` in probability. -/
theorem IsNullArray.tendsto_sum_measure_lt_abs_iff_tendstoInMeasure_iSup
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → ℝ} (h : IsNullArray ξ P) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑ j, P {ω | ε < |ξ n j ω|}) atTop (𝓝 0)) ↔
      TendstoInMeasure P (fun n ω ↦ ⨆ j, |ξ n j ω|) atTop (fun _ ↦ 0) := by
  exact Kallenberg.Internal.LimitTheorems.ProbabilityTheory.tendsto_sum_measure_lt_abs_iff_tendstoInMeasure_iSup
    h.measurable h.iIndepFun_row

end ProbabilityTheory

section NullArrayTransforms

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- [kallenberg2021], Lemma 6.6(i), with the independence of the terms within each row as a
hypothesis (it is part of the definition of a null array, and the transform condition does not imply
it): for a triangular array of measurable random vectors in `ℝ^d` with finite rows, the array is
null iff `sup_j ‖1 - φ_{nj}(t)‖ → 0` for every `t`, where `φ_{nj}` is the characteristic function of
the law of `ξ n j`. Countable rows of nonnegative terms:
`Kallenberg.isNullArray_iff_tendsto_iSup_norm_one_sub_charFun_of_nonneg`. -/
theorem Kallenberg.isNullArray_iff_tendsto_iSup_norm_one_sub_charFun {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ n j, Measurable (ξ n j)) (hind : ∀ n, iIndepFun (ξ n) P) :
    IsNullArray ξ P ↔
      ∀ t, Tendsto (fun n ↦ ⨆ j, ‖1 - charFun (P.map (ξ n j)) t‖) atTop (𝓝 0) := by
  constructor
  · intro h t
    exact Kallenberg.Internal.LimitTheorems.MeasureTheory.tendsto_iSup_norm_one_sub_charFun_of_tendsto_lintegral
      (fun n j ↦ (h.measurable n j).aemeasurable) h.tendsto_iSup_lintegral t
  · intro h
    exact ⟨hξ, hind,
      Kallenberg.Internal.LimitTheorems.MeasureTheory.tendsto_iSup_lintegral_min_enorm_one_of_charFun
        (fun n j ↦ (hξ n j).aemeasurable) h⟩

/-- [kallenberg2021], Lemma 6.6(i), countable rows: for a triangular array of measurable random
vectors that are almost surely in the closed orthant, with countable (finite or infinite) rows,
whose terms are independent within each row (explicit hypothesis), the array is null iff
`sup_j ‖1 - φ_{nj}(t)‖ → 0` for every `t`. The supremum is a genuine real supremum: the family is
bounded by `2`, and it is `0` on an empty row. The orthant condition `_hpos` is the book's condition
for infinite rows; the equivalence itself does not use it. -/
theorem Kallenberg.isNullArray_iff_tendsto_iSup_norm_one_sub_charFun_of_nonneg {ι : ℕ → Type*}
    [∀ n, Countable (ι n)] {ξ : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ n j, Measurable (ξ n j)) (hind : ∀ n, iIndepFun (ξ n) P)
    (_hpos : ∀ n j, ∀ᵐ ω ∂P, ξ n j ω ∈ nonnegOrthant d) :
    IsNullArray ξ P ↔
      ∀ t, Tendsto (fun n ↦ ⨆ j, ‖1 - charFun (P.map (ξ n j)) t‖) atTop (𝓝 0) := by
  have _ := _hpos
  constructor
  · intro h t
    exact Kallenberg.Internal.LimitTheorems.MeasureTheory.tendsto_iSup_norm_one_sub_charFun_of_tendsto_lintegral
      (fun n j ↦ (h.measurable n j).aemeasurable) h.tendsto_iSup_lintegral t
  · intro h
    exact ⟨hξ, hind,
      Kallenberg.Internal.LimitTheorems.MeasureTheory.tendsto_iSup_lintegral_min_enorm_one_of_charFun
        (fun n j ↦ (hξ n j).aemeasurable) h⟩

/-- [kallenberg2021], Lemma 6.6(ii), with the independence of the terms within each row as a
hypothesis: for a triangular array of measurable random vectors that are almost surely in the closed
orthant, with nonempty countable (possibly infinite) rows, the array is null iff the row infima of
the Laplace transforms of the laws tend to `1` at every point of the orthant. -/
theorem Kallenberg.isNullArray_iff_tendsto_iInf_laplaceTransform {ι : ℕ → Type*}
    [∀ n, Countable (ι n)] [∀ n, Nonempty (ι n)]
    {ξ : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ n j, Measurable (ξ n j)) (hind : ∀ n, iIndepFun (ξ n) P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, ξ n j ω ∈ nonnegOrthant d) :
    IsNullArray ξ P ↔
      ∀ u ∈ nonnegOrthant d,
        Tendsto (fun n ↦ ⨅ j, laplaceTransform (P.map (ξ n j)) u) atTop (𝓝 1) := by
  constructor
  · intro hn u hu
    exact Kallenberg.Internal.LimitTheorems.MeasureTheory.tendsto_iInf_laplaceTransform_of_tendsto_lintegral
      (fun n j ↦ (hn.measurable n j).aemeasurable) hpos hn.tendsto_iSup_lintegral hu
  · intro h
    exact ⟨hξ, hind,
      Kallenberg.Internal.LimitTheorems.MeasureTheory.tendsto_iSup_lintegral_min_enorm_one_of_laplaceTransform
        (fun n j ↦ (hξ n j).aemeasurable) hpos h⟩

end NullArrayTransforms

/-- [kallenberg2021], Lemma 6.6(i), reading without independence within the rows, as a proposition:
for every triangular array of measurable random vectors in `ℝ^d`, with nonempty countable rows that
are all finite unless every term lies almost surely in the closed orthant, the array is null iff
`sup_j ‖1 - φ_{nj}(t)‖ → 0` for every `t`. Nullness includes the independence of the terms within
each row, which the transform condition does not see:
`Kallenberg.not_isNullArrayIffCharFunTendstoWithoutIndependence`. In the book, the terms within each
row of a triangular array are independent. -/
def Kallenberg.IsNullArrayIffCharFunTendstoWithoutIndependence : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ)
    (ι : ℕ → Type) [∀ n, Countable (ι n)] [∀ n, Nonempty (ι n)]
    (ξ : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ (Fin d)),
    (∀ n j, Measurable (ξ n j)) →
    ((∀ n, Finite (ι n)) ∨ ∀ n j, ∀ᵐ ω ∂P, ξ n j ω ∈ nonnegOrthant d) →
    (IsNullArray ξ P ↔
      ∀ t, Tendsto (fun n ↦ ⨆ j, ‖1 - charFun (P.map (ξ n j)) t‖) atTop (𝓝 0))

/-- [kallenberg2021], Lemma 6.6(i), counterexample to the reading without independence within the
rows: with `d = 1`, rows `ι n = Fin 2` and both terms of row `n` equal to `B / (n + 1)` for one
nonconstant Bernoulli variable `B`, the terms are nonnegative and their characteristic functions
tend to `1` uniformly in `j`, but no row is independent, so the array is not null. -/
theorem Kallenberg.not_isNullArrayIffCharFunTendstoWithoutIndependence :
    ¬ Kallenberg.IsNullArrayIffCharFunTendstoWithoutIndependence := by
  -- Witness: `Ω = Bool` with the fair Bernoulli law, `d = 1`, `ι n = Fin 2`,
  -- `ξ n j ω = (if ω then 1 / (n + 1) else 0) • EuclideanSpace.single 0 1` for both `j`.
  -- Then `‖1 - φ_{nj}(t)‖ ≤ |t 0| / (n + 1) → 0`, while `ξ n 0 = ξ n 1` is not a.s. constant,
  -- so `iIndepFun (ξ n) P` fails (`P {ξ n 0 ≠ 0, ξ n 1 ≠ 0} = 1/2 ≠ 1/4`).
  intro h
  have H := h ℝ Kallenberg.Internal.LimitTheorems.fairCoinMeasure 1 (fun _ ↦ Fin 2)
    Kallenberg.Internal.LimitTheorems.duplicatedBernoulliArray
    Kallenberg.Internal.LimitTheorems.measurable_duplicatedBernoulliArray
    (Or.inr Kallenberg.Internal.LimitTheorems.ae_nonneg_duplicatedBernoulliArray)
  have hn : IsNullArray Kallenberg.Internal.LimitTheorems.duplicatedBernoulliArray
      Kallenberg.Internal.LimitTheorems.fairCoinMeasure :=
    H.mpr Kallenberg.Internal.LimitTheorems.tendsto_iSup_norm_one_sub_charFun_duplicatedBernoulliArray
  exact Kallenberg.Internal.LimitTheorems.not_iIndepFun_duplicatedBernoulliArray_zero
    (hn.iIndepFun_row 0)

/-- [kallenberg2021], Lemma 6.6(ii), reading without independence within the rows, as a proposition:
for every triangular array of measurable random vectors almost surely in the closed orthant, with
nonempty countable (possibly infinite) rows, the array is null iff the row infima of the Laplace
transforms of the laws tend to `1` at every point of the orthant. See
`Kallenberg.not_isNullArrayIffLaplaceTendstoWithoutIndependence`. -/
def Kallenberg.IsNullArrayIffLaplaceTendstoWithoutIndependence : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ)
    (ι : ℕ → Type) [∀ n, Countable (ι n)] [∀ n, Nonempty (ι n)]
    (ξ : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ (Fin d)),
    (∀ n j, Measurable (ξ n j)) → (∀ n j, ∀ᵐ ω ∂P, ξ n j ω ∈ nonnegOrthant d) →
    (IsNullArray ξ P ↔
      ∀ u ∈ nonnegOrthant d,
        Tendsto (fun n ↦ ⨅ j, laplaceTransform (P.map (ξ n j)) u) atTop (𝓝 1))

/-- [kallenberg2021], Lemma 6.6(ii), counterexample to the reading without independence within the
rows: the array of `Kallenberg.not_isNullArrayIffCharFunTendstoWithoutIndependence` (two copies in
each row of `B / (n + 1)`, `B` a nonconstant Bernoulli variable, `d = 1`) lies in the orthant and
its Laplace transforms tend to `1` uniformly in `j`, but no row is independent, so it is not null.
-/
theorem Kallenberg.not_isNullArrayIffLaplaceTendstoWithoutIndependence :
    ¬ Kallenberg.IsNullArrayIffLaplaceTendstoWithoutIndependence := by
  -- Witness as for 6.6 (i): the Laplace transform of `ξ n j` at `u` is
  -- `(1 + exp (-(u 0) / (n + 1))) / 2 → 1`, and `iIndepFun (ξ n) P` fails for every `n`.
  intro h
  have H := h ℝ Kallenberg.Internal.LimitTheorems.fairCoinMeasure 1 (fun _ ↦ Fin 2)
    Kallenberg.Internal.LimitTheorems.duplicatedBernoulliArray
    Kallenberg.Internal.LimitTheorems.measurable_duplicatedBernoulliArray
    Kallenberg.Internal.LimitTheorems.ae_nonneg_duplicatedBernoulliArray
  have hn : IsNullArray Kallenberg.Internal.LimitTheorems.duplicatedBernoulliArray
      Kallenberg.Internal.LimitTheorems.fairCoinMeasure :=
    H.mpr Kallenberg.Internal.LimitTheorems.tendsto_iInf_laplaceTransform_duplicatedBernoulliArray
  exact Kallenberg.Internal.LimitTheorems.not_iIndepFun_duplicatedBernoulliArray_zero
    (hn.iIndepFun_row 0)

section PoissonConvergence

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  {ι : ℕ → Type*} [∀ n, Countable (ι n)] {ξ : (n : ℕ) → ι n → Ω → ℕ}

/-- [kallenberg2021], Theorem 6.7, main equivalence: for a null array of `ℤ₊`-valued random
variables with countable (finite or infinite) rows and a Poisson variable `Y` with mean `c`, the row
sums (in `[0, ∞]`) converge in distribution to `Y` iff `∑_j P{ξ n j > 1} → 0` and
`∑_j P{ξ n j = 1} → c`. -/
theorem Kallenberg.tendstoInDistribution_poisson_iff
    (hnull : IsNullArray (fun n j ω ↦ (ξ n j ω : ℝ)) P)
    {c : ℝ≥0} {Y : Ω' → ℕ} (hY : Measurable Y) (hYlaw : HasLaw Y (poissonMeasure c) P') :
    TendstoInDistribution (fun n ω ↦ ∑' j, (ξ n j ω : ℝ≥0∞)) atTop (fun ω ↦ (Y ω : ℝ≥0∞))
        (fun _ ↦ P) P' ↔
      Tendsto (fun n ↦ ∑' j, P {ω | 1 < ξ n j ω}) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∑' j, P {ω | ξ n j ω = 1}) atTop (𝓝 (c : ℝ≥0∞)) := by
  have _ := hY
  exact ProbabilityTheory.tendstoInDistribution_poisson_of_truncated_means_iff
    hnull.measurable hnull.iIndepFun_row hnull.tendsto_iSup_lintegral hYlaw

/-- [kallenberg2021], Theorem 6.7, condition (i) ⇔ (i′): for a null array of `ℤ₊`-valued random
variables with countable rows, `∑_j P{ξ n j > 1} → 0` iff `(sup_j ξ n j) ∨ 1 → 1` in probability,
the row supremum taken in `[0, ∞]`. -/
theorem Kallenberg.tendsto_tsum_measure_one_lt_iff_tendstoInMeasure_iSup
    (hnull : IsNullArray (fun n j ω ↦ (ξ n j ω : ℝ)) P) :
    Tendsto (fun n ↦ ∑' j, P {ω | 1 < ξ n j ω}) atTop (𝓝 0) ↔
      TendstoInMeasure P (fun n ω ↦ max (⨆ j, (ξ n j ω : ℝ≥0∞)) 1) atTop (fun _ ↦ 1) := by
  exact ProbabilityTheory.tendsto_tsum_measure_one_lt_iff_max_natCast
    hnull.measurable hnull.iIndepFun_row

/-- [kallenberg2021], Theorem 6.7, tight case: for a null array of `ℤ₊`-valued random variables
with countable rows whose row sums are tight (`sup_n P{∑_j ξ n j > r} → 0` as `r → ∞`),
`∑_j P{ξ n j > 1} → 0` iff every distributional limit of a subsequence of the row sums is a Poisson
law (of some mean `c ≥ 0`, mapped into `[0, ∞]`). -/
theorem Kallenberg.tendsto_tsum_measure_one_lt_iff_forall_limit_poisson
    (hnull : IsNullArray (fun n j ω ↦ (ξ n j ω : ℝ)) P)
    (htight : Tendsto (fun r : ℝ ↦ ⨆ n, P {ω | ENNReal.ofReal r < ∑' j, (ξ n j ω : ℝ≥0∞)})
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑' j, P {ω | 1 < ξ n j ω}) atTop (𝓝 0) ↔
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ ν : ProbabilityMeasure ℝ≥0∞,
        TendstoInDistribution (fun k ω ↦ ∑' j, (ξ (φ k) j ω : ℝ≥0∞)) atTop id (fun _ ↦ P)
          (ν : Measure ℝ≥0∞) →
        ∃ c : ℝ≥0, (ν : Measure ℝ≥0∞) = (poissonMeasure c).map (fun k : ℕ ↦ (k : ℝ≥0∞)) := by
  exact ProbabilityTheory.tendsto_large_jump_rate_iff_all_limits_poisson
    hnull.measurable hnull.iIndepFun_row hnull.tendsto_iSup_lintegral htight

end PoissonConvergence

/-- [kallenberg2021], Lemma 6.8: for a null array of constants `c n j ≥ 0` with countable (finite
or infinite) rows, that is `sup_j (c n j ∧ 1) → 0`, and any `s ∈ [0, ∞]`, the row products
`∏_j (1 - c n j)` tend to `exp (-s)` (equal to `0` when `s = ∞`) iff the row sums tend to `s`. -/
theorem Kallenberg.tendsto_tprod_one_sub_iff_tendsto_tsum {ι : ℕ → Type*} [∀ n, Countable (ι n)]
    (c : (n : ℕ) → ι n → ℝ≥0) (hnull : Tendsto (fun n ↦ ⨆ j, min (c n j : ℝ≥0∞) 1) atTop (𝓝 0))
    (s : ℝ≥0∞) :
    Tendsto (fun n ↦ ∏' j, (1 - (c n j : ℝ))) atTop (𝓝 (ENNReal.expNeg s)) ↔
      Tendsto (fun n ↦ ∑' j, (c n j : ℝ≥0∞)) atTop (𝓝 s) := by
  exact Kallenberg.Internal.LimitTheorems.tendsto_tprod_one_sub_iff_tendsto_tsum_aux c hnull s

section SymmetricTerms

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  {m : ℕ → ℕ} {ξ : (n : ℕ) → Fin (m n) → Ω → ℝ}

/-- [kallenberg2021], Theorem 6.12, first equivalence: for a null array of symmetric random
variables with finite rows and `Z` with law `N(0, c)`, `c ≥ 0`, the row sums converge in
distribution to `Z` iff the row sums of squares converge in probability to `c`. -/
theorem Kallenberg.symmetric_tendstoInDistribution_gaussian_iff_tendstoInMeasure_sum_sq
    (hnull : IsNullArray ξ P) (hsymm : ∀ n j, IdentDistrib (ξ n j) (fun ω ↦ -ξ n j ω) P P)
    {c : ℝ≥0} {Z : Ω' → ℝ} (hZ : Measurable Z) (hZlaw : HasLaw Z (gaussianReal 0 c) P') :
    TendstoInDistribution (fun n ω ↦ ∑ j, ξ n j ω) atTop Z (fun _ ↦ P) P' ↔
      TendstoInMeasure P (fun n ω ↦ ∑ j, ξ n j ω ^ 2) atTop (fun _ ↦ (c : ℝ)) := by
  exact
    Kallenberg.Internal.LimitTheorems.SymmetricArray.tendstoInDistribution_gaussian_iff_tendstoInMeasure_sum_sq
      hnull.measurable hnull.iIndepFun_row hsymm hnull.tendsto_iSup_lintegral hZ hZlaw

/-- [kallenberg2021], Theorem 6.12, criterion: for a null array of symmetric random variables
with finite rows and `c ≥ 0`, the row sums of squares converge in probability to `c` iff
(i) `∑_j P{|ξ n j| > ε} → 0` for every `ε > 0` and (ii) `∑_j E(ξ n j ^ 2 ∧ 1) → c`. -/
theorem Kallenberg.symmetric_tendstoInMeasure_sum_sq_iff
    (hnull : IsNullArray ξ P) (hsymm : ∀ n j, IdentDistrib (ξ n j) (fun ω ↦ -ξ n j ω) P P)
    (c : ℝ≥0) :
    TendstoInMeasure P (fun n ω ↦ ∑ j, ξ n j ω ^ 2) atTop (fun _ ↦ (c : ℝ)) ↔
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑ j, P {ω | ε < |ξ n j ω|}) atTop (𝓝 0)) ∧
        Tendsto (fun n ↦ ∑ j, ∫ ω, min (ξ n j ω ^ 2) 1 ∂P) atTop (𝓝 (c : ℝ)) := by
  have _ := hsymm
  exact Kallenberg.Internal.LimitTheorems.SymmetricArray.tendstoInMeasure_sum_sq_iff hnull.measurable
    hnull.iIndepFun_row hnull.tendsto_iSup_lintegral c.coe_nonneg

/-- [kallenberg2021], Theorem 6.12, condition (i) ⇔ (i′): for a null array of symmetric random
variables with finite rows, `∑_j P{|ξ n j| > ε} → 0` for every `ε > 0` iff `sup_j |ξ n j| → 0` in
probability (symmetry is not needed). -/
theorem Kallenberg.symmetric_tendsto_sum_measure_lt_abs_iff_tendstoInMeasure_iSup
    (hnull : IsNullArray ξ P) (_hsymm : ∀ n j, IdentDistrib (ξ n j) (fun ω ↦ -ξ n j ω) P P) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑ j, P {ω | ε < |ξ n j ω|}) atTop (𝓝 0)) ↔
      TendstoInMeasure P (fun n ω ↦ ⨆ j, |ξ n j ω|) atTop (fun _ ↦ 0) :=
  hnull.tendsto_sum_measure_lt_abs_iff_tendstoInMeasure_iSup

/-- [kallenberg2021], Theorem 6.12, tight sums: for a null array of symmetric random variables
with finite rows whose row sums are tight, condition (i) holds iff every distributional limit of a
subsequence of the row sums is Gaussian (degenerate laws included). -/
theorem Kallenberg.symmetric_tendsto_sum_measure_lt_abs_iff_forall_limit_gaussian
    (hnull : IsNullArray ξ P) (hsymm : ∀ n j, IdentDistrib (ξ n j) (fun ω ↦ -ξ n j ω) P P)
    (htight : IsTightMeasureSet (Set.range fun n ↦ P.map (fun ω ↦ ∑ j, ξ n j ω))) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑ j, P {ω | ε < |ξ n j ω|}) atTop (𝓝 0)) ↔
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ ν : ProbabilityMeasure ℝ,
        TendstoInDistribution (fun k ω ↦ ∑ j, ξ (φ k) j ω) atTop id (fun _ ↦ P)
          (ν : Measure ℝ) →
        ∃ (b : ℝ) (v : ℝ≥0), (ν : Measure ℝ) = gaussianReal b v := by
  exact Kallenberg.Internal.LimitTheorems.SymmetricArray.tendsto_sum_measure_iff_forall_limit_gaussian
    hnull.measurable hnull.iIndepFun_row hsymm hnull.tendsto_iSup_lintegral htight

/-- [kallenberg2021], Theorem 6.12, tight sums of squares: for a null array of symmetric random
variables with finite rows whose row sums of squares are tight, condition (i) holds iff every
distributional limit of a subsequence of the row sums of squares is degenerate (a Dirac law). -/
theorem Kallenberg.symmetric_tendsto_sum_measure_lt_abs_iff_forall_limit_dirac
    (hnull : IsNullArray ξ P) (hsymm : ∀ n j, IdentDistrib (ξ n j) (fun ω ↦ -ξ n j ω) P P)
    (htight : IsTightMeasureSet (Set.range fun n ↦ P.map (fun ω ↦ ∑ j, ξ n j ω ^ 2))) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑ j, P {ω | ε < |ξ n j ω|}) atTop (𝓝 0)) ↔
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ ν : ProbabilityMeasure ℝ,
        TendstoInDistribution (fun k ω ↦ ∑ j, ξ (φ k) j ω ^ 2) atTop id (fun _ ↦ P)
          (ν : Measure ℝ) →
        ∃ a : ℝ, (ν : Measure ℝ) = Measure.dirac a := by
  have _ := hsymm
  exact Kallenberg.Internal.LimitTheorems.SymmetricArray.tendsto_sum_measure_iff_forall_limit_dirac
    hnull.measurable hnull.iIndepFun_row hnull.tendsto_iSup_lintegral htight

/-- [kallenberg2021], Theorem 6.12, countable rows: the book allows countably infinite rows only for
nonnegative terms, and a symmetric nonnegative random variable vanishes almost surely, so the
countable nonnegative symmetric case of 6.12 reduces to the trivial array. -/
theorem Kallenberg.ae_eq_zero_of_symmetric_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hsymm : IdentDistrib X (fun ω ↦ -X ω) P P)
    (hnonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) : X =ᵐ[P] 0 := by
  have hnonpos : ∀ᵐ ω ∂P, X ω ≤ 0 := by
    have h := hsymm.ae_snd (p := fun x : ℝ ↦ 0 ≤ x)
      (isClosed_le continuous_const continuous_id).measurableSet hnonneg
    filter_upwards [h] with ω hω
    linarith
  filter_upwards [hnonneg, hnonpos] with ω hω₀ hω₁
  exact le_antisymm hω₁ hω₀

end SymmetricTerms

/-- [kallenberg2021], Theorem 6.13, reading without independence within the rows, as a proposition:
for a triangular array of measurable integrable random variables with mean `0` and row sums of
variances tending to `1`, the conjunction of convergence in distribution of the row sums to
`N(0, 1)` and `sup_j Var(ξ n j) → 0` is equivalent to the Lindeberg condition. See
`Kallenberg.not_lindebergFellerWithoutIndependence`. In the book, the terms within each row of a
triangular array are independent. Variances are `evariance`, truncated second moments lower
integrals. -/
def Kallenberg.LindebergFellerWithoutIndependence : Prop :=
  ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (m : ℕ → ℕ)
    (ξ : (n : ℕ) → Fin (m n) → Ω → ℝ) (Z : Ω' → ℝ),
    (∀ n j, Measurable (ξ n j)) → Measurable Z → HasLaw Z (gaussianReal 0 1) P' →
    (∀ n j, Integrable (ξ n j) P) → (∀ n j, ∫ ω, ξ n j ω ∂P = 0) →
    Tendsto (fun n ↦ ∑ j, evariance (ξ n j) P) atTop (𝓝 1) →
    ((TendstoInDistribution (fun n ω ↦ ∑ j, ξ n j ω) atTop Z (fun _ ↦ P) P' ∧
        Tendsto (fun n ↦ ⨆ j, evariance (ξ n j) P) atTop (𝓝 0)) ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ ∑ j, ∫⁻ ω in {ω | ε < |ξ n j ω|}, ENNReal.ofReal (ξ n j ω ^ 2) ∂P)
          atTop (𝓝 0))

/-- [kallenberg2021], Theorem 6.13, counterexample to the reading without independence within the
rows: row `n` consists of `n + 1` cancelling pairs `±R / √(2 (n + 1))`, for one fair sign `R` on
`Bool`. The hypotheses and the Lindeberg condition hold, but every row sum is `0`, so the row sums
do not converge in distribution to `N(0, 1)`. -/
theorem Kallenberg.not_lindebergFellerWithoutIndependence : ¬ Kallenberg.LindebergFellerWithoutIndependence := by

  -- Row `n`: `n + 1` cancelling pairs `±R/√(2(n+1))` from one fair sign `R` on `Bool`
  -- (row sums `0`, Lindeberg tails eventually `0`).
  intro h
  obtain ⟨hmeas, hint, hmean, hvar, hlin, hnot⟩ :=
    Kallenberg.Internal.LimitTheorems.Lind.coinArray_facts
  exact hnot ((h Bool ℝ Kallenberg.Internal.LimitTheorems.Lind.coinMeasure (gaussianReal 0 1)
    (fun n ↦ 2 * (n + 1)) Kallenberg.Internal.LimitTheorems.Lind.coinArray id hmeas measurable_id
    HasLaw.id hint hmean hvar).mpr hlin).1

/-- [kallenberg2021], Theorem 6.13 (Lindeberg–Feller): for a triangular array of measurable
integrable random variables with finite rows, independent terms within each row, mean `0` and row
sums of variances tending to `1`, and `Z` with law `N(0, 1)`, convergence in distribution of the row
sums to `Z` together with `sup_j Var(ξ n j) → 0` is equivalent to the Lindeberg condition
`∑_j E(ξ n j ^ 2; |ξ n j| > ε) → 0` for every `ε > 0`. -/
theorem Kallenberg.lindeberg_feller {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {m : ℕ → ℕ} {ξ : (n : ℕ) → Fin (m n) → Ω → ℝ} {Z : Ω' → ℝ}
    (hξ : ∀ n j, Measurable (ξ n j)) (hind : ∀ n, iIndepFun (ξ n) P)
    (hZ : Measurable Z) (hZlaw : HasLaw Z (gaussianReal 0 1) P')
    (hint : ∀ n j, Integrable (ξ n j) P) (hmean : ∀ n j, ∫ ω, ξ n j ω ∂P = 0)
    (hvar : Tendsto (fun n ↦ ∑ j, evariance (ξ n j) P) atTop (𝓝 1)) :
    (TendstoInDistribution (fun n ω ↦ ∑ j, ξ n j ω) atTop Z (fun _ ↦ P) P' ∧
        Tendsto (fun n ↦ ⨆ j, evariance (ξ n j) P) atTop (𝓝 0)) ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ ∑ j, ∫⁻ ω in {ω | ε < |ξ n j ω|}, ENNReal.ofReal (ξ n j ω ^ 2) ∂P)
          atTop (𝓝 0) := by
  have _ := hint
  exact Kallenberg.Internal.LimitTheorems.Lind.lindeberg_feller_aux hξ hind hZ hZlaw hmean hvar

section GaussianConvergence

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  {m : ℕ → ℕ} {ξ : (n : ℕ) → Fin (m n) → Ω → ℝ}

/-- [kallenberg2021], Theorem 6.16, main equivalence: for a null array of random variables with
finite rows and `Z` with law `N(b, c)`, `c ≥ 0`, the row sums converge in distribution to `Z` iff
(i) `∑_j P{|ξ n j| > ε} → 0` for every `ε > 0`, (ii) `∑_j E(ξ n j; |ξ n j| ≤ 1) → b` and (iii)
`∑_j Var(ξ n j 1{|ξ n j| ≤ 1}) → c`; the truncated variables are bounded and measurable. Countable
rows of nonnegative terms: `Kallenberg.tendstoInDistribution_tsum_gaussian_iff`. -/
theorem Kallenberg.tendstoInDistribution_gaussian_iff
    (hnull : IsNullArray ξ P) {b : ℝ} {c : ℝ≥0} {Z : Ω' → ℝ} (hZ : Measurable Z)
    (hZlaw : HasLaw Z (gaussianReal b c) P') :
    TendstoInDistribution (fun n ω ↦ ∑ j, ξ n j ω) atTop Z (fun _ ↦ P) P' ↔
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑ j, P {ω | ε < |ξ n j ω|}) atTop (𝓝 0)) ∧
        Tendsto (fun n ↦ ∑ j, ∫ ω, {ω | |ξ n j ω| ≤ 1}.indicator (ξ n j) ω ∂P) atTop (𝓝 b) ∧
        Tendsto (fun n ↦ ∑ j, Var[{ω | |ξ n j ω| ≤ 1}.indicator (ξ n j); P]) atTop
          (𝓝 (c : ℝ)) := by
  exact Kallenberg.Internal.LimitTheorems.Lind.tendstoInDistribution_gaussian_iff_aux
    hnull.measurable hnull.iIndepFun_row hnull.tendsto_iSup_lintegral hZ hZlaw

/-- [kallenberg2021], Theorem 6.16, condition (i) ⇔ (i′): for a null array of random variables with
finite rows, `∑_j P{|ξ n j| > ε} → 0` for every `ε > 0` iff `sup_j |ξ n j| → 0` in probability.
Countable rows of nonnegative terms: `Kallenberg.tendsto_tsum_measure_lt_iff_tendstoInMeasure_iSup`.
-/
theorem Kallenberg.tendsto_sum_measure_lt_abs_iff_tendstoInMeasure_iSup
    (hnull : IsNullArray ξ P) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑ j, P {ω | ε < |ξ n j ω|}) atTop (𝓝 0)) ↔
      TendstoInMeasure P (fun n ω ↦ ⨆ j, |ξ n j ω|) atTop (fun _ ↦ 0) :=
  hnull.tendsto_sum_measure_lt_abs_iff_tendstoInMeasure_iSup

/-- [kallenberg2021], Theorem 6.16, tight sums: for a null array of random variables with finite
rows whose row sums are tight, condition (i) holds iff every distributional limit of a subsequence
of the row sums is Gaussian (degenerate laws included). Countable rows of nonnegative terms:
`Kallenberg.tendsto_tsum_measure_lt_iff_forall_limit_gaussian`. -/
theorem Kallenberg.tendsto_sum_measure_lt_abs_iff_forall_limit_gaussian
    (hnull : IsNullArray ξ P)
    (htight : IsTightMeasureSet (Set.range fun n ↦ P.map (fun ω ↦ ∑ j, ξ n j ω))) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑ j, P {ω | ε < |ξ n j ω|}) atTop (𝓝 0)) ↔
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ ν : ProbabilityMeasure ℝ,
        TendstoInDistribution (fun k ω ↦ ∑ j, ξ (φ k) j ω) atTop id (fun _ ↦ P)
          (ν : Measure ℝ) →
        ∃ (b : ℝ) (v : ℝ≥0), (ν : Measure ℝ) = gaussianReal b v := by
  exact Kallenberg.Internal.LimitTheorems.Lind.tendsto_sum_measure_lt_abs_iff_forall_limit_gaussian_aux
    hnull.measurable hnull.iIndepFun_row hnull.tendsto_iSup_lintegral htight

end GaussianConvergence

section GaussianConvergenceNonneg

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  {ι : ℕ → Type*} [∀ n, Countable (ι n)] {ξ : (n : ℕ) → ι n → Ω → ℝ≥0}

/-- [kallenberg2021], Theorem 6.16, main equivalence, main form (the limit is `ζ`), countable rows
of nonnegative terms: for a null array of `ℝ₊`-valued random variables with countable (finite or
infinite) rows and `Z` with law `N(b, c)`, `c ≥ 0`, the row sums, taken in `[0, ∞]` and viewed in
`[-∞, ∞]`, converge in distribution to `Z` iff (i) `∑_j P{ξ n j > ε} → 0` for every `ε > 0`, (ii)
`∑_j E(ξ n j; ξ n j ≤ 1) → b` and (iii) `∑_j Var(ξ n j 1{ξ n j ≤ 1}) → c`. The sums in (i)–(iii) are
extended sums in `[0, ∞]`, with truncated means as lower integrals and variances as `evariance` of
bounded measurable truncations; (ii) is convergence in `[-∞, ∞]` to the real `b`. Finite rows of
real terms: `Kallenberg.tendstoInDistribution_gaussian_iff`. -/
theorem Kallenberg.tendstoInDistribution_tsum_gaussian_iff
    (hnull : IsNullArray (fun n j ω ↦ (ξ n j ω : ℝ)) P) {b : ℝ} {c : ℝ≥0} {Z : Ω' → ℝ}
    (hZ : Measurable Z) (hZlaw : HasLaw Z (gaussianReal b c) P') :
    TendstoInDistribution (fun n ω ↦ ((∑' j, (ξ n j ω : ℝ≥0∞) : ℝ≥0∞) : EReal)) atTop
        (fun ω ↦ (Z ω : EReal)) (fun _ ↦ P) P' ↔
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑' j, P {ω | ε < (ξ n j ω : ℝ)}) atTop (𝓝 0)) ∧
        Tendsto (fun n ↦ ((∑' j, ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator
            (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P : ℝ≥0∞) : EReal)) atTop (𝓝 (b : EReal)) ∧
        Tendsto (fun n ↦ ∑' j, evariance ({ω | ξ n j ω ≤ 1}.indicator (fun ω ↦ (ξ n j ω : ℝ))) P)
          atTop (𝓝 (c : ℝ≥0∞)) := by
  exact Kallenberg.Internal.LimitTheorems.Lind.tendstoInDistribution_tsum_gaussian_iff_aux
    hnull.measurable hnull.iIndepFun_row hnull.tendsto_iSup_lintegral hZ hZlaw

/-- [kallenberg2021], Theorem 6.16, condition (i) ⇔ (i′), countable rows of nonnegative terms: for a
null array of `ℝ₊`-valued random variables with countable (finite or infinite) rows,
`∑_j P{ξ n j > ε} → 0` (an extended sum) for every `ε > 0` iff `sup_j ξ n j → 0` in probability,
the row supremum taken in `[0, ∞]` (`0` on an empty row). Finite rows of real terms:
`Kallenberg.tendsto_sum_measure_lt_abs_iff_tendstoInMeasure_iSup`. -/
theorem Kallenberg.tendsto_tsum_measure_lt_iff_tendstoInMeasure_iSup
    (hnull : IsNullArray (fun n j ω ↦ (ξ n j ω : ℝ)) P) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑' j, P {ω | ε < (ξ n j ω : ℝ)}) atTop (𝓝 0)) ↔
      TendstoInMeasure P (fun n ω ↦ ⨆ j, (ξ n j ω : ℝ≥0∞)) atTop (fun _ ↦ 0) := by
  apply Kallenberg.Internal.LimitTheorems.ProbabilityTheory.tendsto_tsum_measure_lt_iff_tendstoInMeasure_iSup_nnreal
    (ξ := ξ)
  · intro n j
    exact measurable_coe_nnreal_real_iff.mp (hnull.measurable n j)
  · intro n
    have hi := (hnull.iIndepFun_row n).comp (fun _ ↦ Real.toNNReal)
      (fun _ ↦ measurable_real_toNNReal)
    apply hi.congr
    intro j
    exact ae_of_all _ fun ω ↦ by simp

/-- [kallenberg2021], Theorem 6.16, tight sums, countable rows of nonnegative terms: for a null
array of `ℝ₊`-valued random variables with countable rows whose row sums (in `[0, ∞]`) are tight in
the tail form `sup_n P{∑_j ξ n j > r} → 0` as `r → ∞`, condition (i) holds iff every distributional
limit in `[-∞, ∞]` of a subsequence of the row sums is a Gaussian law (degenerate laws included)
carried by the real line. Finite rows of real terms:
`Kallenberg.tendsto_sum_measure_lt_abs_iff_forall_limit_gaussian`. -/
theorem Kallenberg.tendsto_tsum_measure_lt_iff_forall_limit_gaussian
    (hnull : IsNullArray (fun n j ω ↦ (ξ n j ω : ℝ)) P)
    (htight : Tendsto (fun r : ℝ ↦ ⨆ n, P {ω | ENNReal.ofReal r < ∑' j, (ξ n j ω : ℝ≥0∞)})
      atTop (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑' j, P {ω | ε < (ξ n j ω : ℝ)}) atTop (𝓝 0)) ↔
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ ν : ProbabilityMeasure EReal,
        TendstoInDistribution (fun k ω ↦ ((∑' j, (ξ (φ k) j ω : ℝ≥0∞) : ℝ≥0∞) : EReal)) atTop id
          (fun _ ↦ P) (ν : Measure EReal) →
        ∃ (b : ℝ) (v : ℝ≥0),
          (ν : Measure EReal) = (gaussianReal b v).map (fun x : ℝ ↦ (x : EReal)) := by
  exact Kallenberg.Internal.LimitTheorems.Lind.tendsto_tsum_measure_lt_iff_forall_limit_gaussian_aux
    hnull.measurable hnull.iIndepFun_row hnull.tendsto_iSup_lintegral htight

end GaussianConvergenceNonneg
