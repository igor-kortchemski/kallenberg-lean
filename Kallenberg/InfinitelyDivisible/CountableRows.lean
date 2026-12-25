/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Moments.Covariance
public import Kallenberg.InfinitelyDivisible.CountableDefinitions
public import Kallenberg.Internal.InfinitelyDivisible.CountableRows
public import Kallenberg.Internal.InfinitelyDivisible.CountableSums
public import Kallenberg.Internal.InfinitelyDivisible.CountableNullArrays
public import Kallenberg.Internal.InfinitelyDivisible.CountableExtremes

/-! # Countable rows of nonnegative terms

[kallenberg2021], 7.2 (i) and 7.11 to 7.15.

Rows are countable, finite or infinite, and their terms nonnegative. Row sums are taken
coordinatewise in `[0, ∞]` and viewed in `[-∞, ∞]^d`. No row sum is assumed to be finite; the limits
are laws on `ℝ^d`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace Kallenberg

variable {d : ℕ}

section Vectors

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ι : ℕ → Type*} [∀ n, Countable (ι n)]
  {ξ : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ (Fin d)}
  {ξ' : (n : ℕ) → ι n → Ω' → EuclideanSpace ℝ (Fin d)}

/-- [kallenberg2021], Proposition 7.2(i), countable rows: for a null array in the nonnegative
orthant, the row sums and those of the associated compound Poisson array are equivalent along
subsequences. -/
theorem extSubseqEquiv_compoundPoisson_of_nonneg (hnull : IsNullArray ξ P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, ξ n j ω ∈ nonnegOrthant d) (hindep : ∀ n, iIndepFun (ξ' n) P')
    (hlaw : ∀ n j, HasLaw (ξ' n j) (P.map (ξ n j)).compoundPoisson P') :
    ExtSubseqEquiv (fun n ω ↦ extSum fun j ↦ ξ n j ω) P
      (fun n ω ↦ extSum fun j ↦ ξ' n j ω) P' := by
  exact Kallenberg.Internal.InfinitelyDivisible.Countable.extSubseqEquiv_compoundPoisson_of_nonneg hnull hpos hindep hlaw

/-- [kallenberg2021], Proposition 7.11, countable rows, existence of the recentered sums: they are
limits in probability in `[-∞, ∞]^d` of the finite sums. -/
theorem exists_isExtSumInProbability_compoundPoisson (hnull : IsNullArray ξ P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, ξ n j ω ∈ nonnegOrthant d) {h : ℝ} (hh : 0 < h)
    (hindep : ∀ n, iIndepFun (ξ' n) P')
    (hlaw : ∀ n j, HasLaw (ξ' n j)
      (P.map fun ω ↦ ξ n j ω - truncMeanOf (ξ n j) P h).compoundPoisson P') :
    ∃ R : ℕ → Ω' → Fin d → EReal,
      ∀ n, IsExtSumInProbability (fun j ω ↦ ξ' n j ω + truncMeanOf (ξ n j) P h) (R n) P' := by
  exact Kallenberg.Internal.InfinitelyDivisible.Countable.exists_isExtSumInProbability_compoundPoisson hnull hpos hh hindep hlaw

/-- [kallenberg2021], Proposition 7.11, countable rows: the row sums of a null array in the
nonnegative orthant are equivalent along subsequences to those of the compound Poisson array
associated with the centered terms, recentered and summed in probability. -/
theorem extSubseqEquiv_compoundPoisson (hnull : IsNullArray ξ P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, ξ n j ω ∈ nonnegOrthant d) {h : ℝ} (hh : 0 < h)
    (hindep : ∀ n, iIndepFun (ξ' n) P')
    (hlaw : ∀ n j, HasLaw (ξ' n j)
      (P.map fun ω ↦ ξ n j ω - truncMeanOf (ξ n j) P h).compoundPoisson P')
    {R : ℕ → Ω' → Fin d → EReal}
    (hR : ∀ n, IsExtSumInProbability (fun j ω ↦ ξ' n j ω + truncMeanOf (ξ n j) P h) (R n) P') :
    ExtSubseqEquiv (fun n ω ↦ extSum fun j ↦ ξ n j ω) P R P' := by
  exact Kallenberg.Internal.InfinitelyDivisible.Countable.extSubseqEquiv_compoundPoisson hnull hpos hh hindep hlaw hR

/-- [kallenberg2021], Lemma 7.12, countable rows: if either sequence of Proposition 7.11 converges
in distribution to a law on `ℝ^d`, the sums `∑_j |1 - φ_{nj}(u)|` in `[0, ∞]`, `φ_{nj}` the
characteristic function of the centered term, stay bounded as `n → ∞`, for every `u`. -/
theorem exists_eventually_tsum_enorm_one_sub_charFun_le (hnull : IsNullArray ξ P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, ξ n j ω ∈ nonnegOrthant d) {h : ℝ} (hh : 0 < h)
    (hindep : ∀ n, iIndepFun (ξ' n) P')
    (hlaw : ∀ n j, HasLaw (ξ' n j)
      (P.map fun ω ↦ ξ n j ω - truncMeanOf (ξ n j) P h).compoundPoisson P')
    {R : ℕ → Ω' → Fin d → EReal}
    (hR : ∀ n, IsExtSumInProbability (fun j ω ↦ ξ' n j ω + truncMeanOf (ξ n j) P h) (R n) P')
    (hconv : ∃ ρ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      TendstoInDistribution (fun n ω ↦ extSum fun j ↦ ξ n j ω) atTop extVec (fun _ ↦ P)
          (ρ : Measure (EuclideanSpace ℝ (Fin d))) ∨
        TendstoInDistribution R atTop extVec (fun _ ↦ P')
          (ρ : Measure (EuclideanSpace ℝ (Fin d))))
    (u : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ≥0, ∀ᶠ n in atTop,
      ∑' j, ‖1 - charFun (P.map fun ω ↦ ξ n j ω - truncMeanOf (ξ n j) P h) u‖ₑ ≤ C := by
  exact Kallenberg.Internal.InfinitelyDivisible.Countable.exists_eventually_tsum_enorm_one_sub_charFun_le hnull hpos hh hindep hlaw hR hconv u

variable {Z : Ω' → EuclideanSpace ℝ (Fin d)}

/-- [kallenberg2021], Corollary 7.13, countable rows: a limit in distribution, with values in `ℝ^d`,
of the row sums of a null array in the nonnegative orthant is infinitely divisible. -/
theorem isInfinitelyDivisible_of_tendstoInDistribution_extSum (hnull : IsNullArray ξ P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, ξ n j ω ∈ nonnegOrthant d)
    (h : TendstoInDistribution (fun n ω ↦ extSum fun j ↦ ξ n j ω) atTop (fun ω ↦ extVec (Z ω))
      (fun _ ↦ P) P') :
    (P'.map Z).IsInfinitelyDivisible := by
  exact Kallenberg.Internal.InfinitelyDivisible.Countable.isInfinitelyDivisible_of_tendstoInDistribution_extSum hnull hpos h

/-- [kallenberg2021], Theorem 7.14, countable rows: convergence of the row sums of a null array in
the nonnegative orthant to an infinitely divisible vector. The covariances of the truncated terms
are absolutely summable for large `n`, and the truncated means are summed in `[0, ∞]`. -/
theorem tendstoInDistribution_extSum_iff (hnull : IsNullArray ξ P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, ξ n j ω ∈ nonnegOrthant d) {T : LevyTriple d} (hZ : Measurable Z)
    (hT : HasCharacteristics (P'.map Z) T) {h : ℝ} (hh : 0 < h)
    (hsphere : T.levy {x | ‖x‖ = h} = 0) :
    TendstoInDistribution (fun n ω ↦ extSum fun j ↦ ξ n j ω) atTop (fun ω ↦ extVec (Z ω))
        (fun _ ↦ P) P' ↔
      TendstoPunctured (fun n ↦ Measure.sum fun j ↦ P.map (ξ n j)) atTop T.levy ∧
        (∀ i k, (∀ᶠ n in atTop, Summable fun j ↦
              cov[{ω | ‖ξ n j ω‖ ≤ h}.indicator (fun ω ↦ ξ n j ω i),
                {ω | ‖ξ n j ω‖ ≤ h}.indicator (fun ω ↦ ξ n j ω k); P]) ∧
            Tendsto (fun n ↦ ∑' j,
              cov[{ω | ‖ξ n j ω‖ ≤ h}.indicator (fun ω ↦ ξ n j ω i),
                {ω | ‖ξ n j ω‖ ≤ h}.indicator (fun ω ↦ ξ n j ω k); P]) atTop
              (𝓝 (T.truncCov h i k))) ∧
        Tendsto (fun n ↦ extSum fun j ↦ truncMeanOf (ξ n j) P h) atTop
          (𝓝 (extVec (T.truncDrift h))) := by
  exact Kallenberg.Internal.InfinitelyDivisible.Countable.tendstoInDistribution_extSum_iff hnull hpos hZ hT hh hsphere

end Vectors

/-- [kallenberg2021], Theorem 7.15, countable rows: for a null array of nonnegative random
variables, a Lévy measure `ν` and a Poisson process `η` of intensity `ν`, the following are
equivalent: vague convergence of `∑_j L(ξ_{nj})` to `ν` off `0`; for every nonnegative test function
`f` vanishing near `0`, convergence in distribution of the integrals of `f` against the row point
processes to that against `η`; convergence in distribution of `sup_j ξ_{nj}` and, separately, of
`sup_j (-ξ_{nj})` (in `[-∞, ∞]`, `0` for an empty row) to the corresponding extremes of `η`. Joint
convergence of the two extremes is not asserted. -/
theorem countable_sums_and_extremes_tfae {Ω Ω₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁]
    {P : Measure Ω} {P₁ : Measure Ω₁} [IsProbabilityMeasure P] [IsProbabilityMeasure P₁]
    {ι : ℕ → Type*} [∀ n, Countable (ι n)] {ξ : (n : ℕ) → ι n → Ω → ℝ} (hnull : IsNullArray ξ P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, 0 ≤ ξ n j ω) {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {η : Ω₁ → Measure ℝ} (hη : IsPoissonProcess η ν P₁) :
    [TendstoPunctured (fun n ↦ Measure.sum fun j ↦ P.map (ξ n j)) atTop ν,
      ∀ f : ℝ → ℝ, IsPuncturedTest f →
        TendstoInDistribution
          (fun n ω ↦ ((∑' j, ENNReal.ofReal (f (ξ n j ω)) : ℝ≥0∞) : EReal)) atTop
          (fun ω ↦ ((∫ x, f x ∂η ω : ℝ) : EReal)) (fun _ ↦ P) P₁,
      TendstoInDistribution (fun n ω ↦ extSup fun j ↦ ξ n j ω) atTop
          (fun ω ↦ ((sSup {x : ℝ | 0 ≤ x ∧ 0 < η ω {x}} : ℝ) : EReal)) (fun _ ↦ P) P₁ ∧
        TendstoInDistribution (fun n ω ↦ extSup fun j ↦ -ξ n j ω) atTop
          (fun ω ↦ ((sSup {x : ℝ | 0 ≤ x ∧ 0 < η ω {-x}} : ℝ) : EReal)) (fun _ ↦ P) P₁].TFAE := by
  exact Kallenberg.Internal.InfinitelyDivisible.Countable.countable_sums_and_extremes_tfae hnull hpos hν hη

end Kallenberg
