/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Martingale.Definitions
public import Kallenberg.Internal.Martingale.Regularization
public import Kallenberg.Internal.Martingale.ContinuousTime

/-! # Regularization and optional sampling in continuous time

[kallenberg2021], 9.28 to 9.33. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 9.28 and 9.29 -/

section Regularization

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], Theorem 9.28 (i): off a null set `A`, the restriction of a sub-martingale to
the rational times has a finite right limit at every time. The process `Z` equal to these limits off
`A` and to zero on `A` has right-continuous paths with finite left limits, and it is a
sub-martingale on the completed space for the augmented filtration. -/
theorem exists_isCadlag_rational_rightLimit {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) :
    ∃ (A : Set Ω) (Z : ℝ≥0 → Ω → ℝ), P A = 0 ∧
      (∀ ω ∉ A, ∀ t : ℝ≥0, Tendsto (fun q : ℚ≥0 ↦ X (q : ℝ≥0) ω)
        (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) (𝓝 (Z t ω))) ∧
      (∀ ω ∈ A, ∀ t, Z t ω = 0) ∧
      (∀ ω, IsCadlag fun t ↦ Z t ω) ∧
      Submartingale (Ω := NullMeasurableSpace Ω P) Z (𝓕.augmentation P) P.completion := by
  exact Kallenberg.Internal.Martingale.exists_isCadlag_rational_rightLimit hX

/-- [kallenberg2021], Theorem 9.28 (i), for an arbitrary exceptional null set: every process which
is almost surely, at all times together, the right limit of the restriction to the rational times is
a sub-martingale for the augmented filtration. -/
theorem submartingale_augmentation_of_rational_rightLimit {𝓕 : Filtration ℝ≥0 m}
    {X Z : ℝ≥0 → Ω → ℝ} (hX : Submartingale X 𝓕 P)
    (hZ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Tendsto (fun q : ℚ≥0 ↦ X (q : ℝ≥0) ω)
      (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) (𝓝 (Z t ω))) :
    Submartingale (Ω := NullMeasurableSpace Ω P) Z (𝓕.augmentation P) P.completion := by
  exact Kallenberg.Internal.Martingale.submartingale_augmentation_of_rational_rightLimit hX hZ

/-- [kallenberg2021], Theorem 9.28 (ii): for a right-continuous filtration, a sub-martingale has a
version with regular paths iff its mean is right-continuous. The version may be taken regular
everywhere (first form) or almost surely (second form); in the first form it is a sub-martingale
for the augmented filtration. It is not claimed to be adapted to `𝓕`. -/
theorem submartingale_exists_isCadlag_version_tfae {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {X : ℝ≥0 → Ω → ℝ} (hX : Submartingale X 𝓕 P) :
    [∃ Z : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Z t)) ∧ (∀ ω, IsCadlag fun t ↦ Z t ω) ∧
        IsVersion P X Z ∧
        Submartingale (Ω := NullMeasurableSpace Ω P) Z (𝓕.augmentation P) P.completion,
      ∃ Z : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Z t)) ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ Z t ω) ∧
        IsVersion P X Z,
      IsRightContinuous fun t ↦ ∫ ω, X t ω ∂P].TFAE := by
  exact Kallenberg.Internal.Martingale.submartingale_exists_isCadlag_version_tfae hX

/-- [kallenberg2021], Theorem 9.28 (ii), the martingale case: for a right-continuous filtration,
every martingale has a version with regular paths, which is a martingale for the augmented
filtration. -/
theorem martingale_exists_isCadlag_version {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X 𝓕 P) :
    ∃ Z : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Z t)) ∧ (∀ ω, IsCadlag fun t ↦ Z t ω) ∧
      IsVersion P X Z ∧
      Martingale (Ω := NullMeasurableSpace Ω P) Z (𝓕.augmentation P) P.completion := by
  exact Kallenberg.Internal.Martingale.martingale_exists_isCadlag_version hX

/-- [kallenberg2021], Lemma 9.29: a sub-martingale indexed by the nonpositive integers is uniformly
integrable iff its mean is bounded. The index `n : ℕᵒᵈ` stands for the time `-n`. -/
theorem submartingale_uniformIntegrable_iff_bounded_mean {𝓕 : Filtration ℕᵒᵈ m}
    {X : ℕᵒᵈ → Ω → ℝ} (hX : Submartingale X 𝓕 P) :
    UniformIntegrable X 1 P ↔ ∃ C : ℝ, ∀ n, |∫ ω, X n ω ∂P| ≤ C := by
  exact Kallenberg.Internal.Martingale.submartingale_uniformIntegrable_iff_bounded_mean hX

end Regularization

/-! ### 9.30 to 9.33 -/

section ContinuousTime

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], Theorem 9.30, bounded times: optional sampling for a right-continuous
sub-martingale and a right-continuous filtration, with the σ-field of the book at `σ`. The time `σ`
is arbitrary and `τ` is almost surely bounded. -/
theorem submartingale_stoppedValue_min_le_condExp {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {X : ℝ≥0 → Ω → ℝ} (hX : Submartingale X 𝓕 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) {σ τ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) (hbdd : IsAEBoundedTime P τ) :
    Integrable (stoppedValue X τ) P ∧
      stoppedValue X (fun ω ↦ min (σ ω) (τ ω)) ≤ᵐ[P] P[stoppedValue X τ | hσ.ambientSpace] := by
  exact Kallenberg.Internal.Martingale.submartingale_stoppedValue_min_le_condExp hX hrc hσ hτ hbdd

/-- [kallenberg2021], Theorem 9.30, unbounded times: the positive part is uniformly integrable iff
optional sampling holds for all pairs of optional times, for some integrable value of the process at
infinity. This value may be taken to be the almost sure limit (second form); conversely, it is
enough that sampling hold with some integrable value at infinity (third form). -/
theorem submartingale_uniformIntegrable_posPart_tfae {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] {X : ℝ≥0 → Ω → ℝ} (hX : Submartingale X 𝓕 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) :
    [UniformIntegrable (fun t ω ↦ (X t ω)⁺) 1 P,
      ∃ ξ : Ω → ℝ, Integrable ξ P ∧ (∀ᵐ ω ∂P, Tendsto (fun t ↦ X t ω) atTop (𝓝 (ξ ω))) ∧
        ∀ (σ τ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ), IsStoppingTime 𝓕 τ →
          Integrable (stoppedValueWithTop X ξ τ) P ∧
            stoppedValueWithTop X ξ (fun ω ↦ min (σ ω) (τ ω)) ≤ᵐ[P]
              P[stoppedValueWithTop X ξ τ | hσ.ambientSpace],
      ∃ ξ : Ω → ℝ, Integrable ξ P ∧
        ∀ (σ τ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ), IsStoppingTime 𝓕 τ →
          Integrable (stoppedValueWithTop X ξ τ) P ∧
            stoppedValueWithTop X ξ (fun ω ↦ min (σ ω) (τ ω)) ≤ᵐ[P]
              P[stoppedValueWithTop X ξ τ | hσ.ambientSpace]].TFAE := by
  exact Kallenberg.Internal.Martingale.submartingale_uniformIntegrable_posPart_tfae hX hrc

/-- [kallenberg2021], Corollary 9.31: for a continuous martingale started at zero and not almost
surely identically zero, bounds for the conditional probability of reaching `a < 0` before `b > 0`,
given that the martingale leaves zero. The hitting times are taken after time `0`. -/
theorem cond_hittingPos_lt_le {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) (hM0 : M 0 =ᵐ[P] 0)
    (hpos : 0 < P {ω | ∃ t, M t ω ≠ 0}) {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    (P[|{ω | ∃ t, M t ω ≠ 0}]).real {ω | hittingPos M {a} ω < hittingPos M {b} ω} ≤ b / (b - a) ∧
      b / (b - a) ≤
        (P[|{ω | ∃ t, M t ω ≠ 0}]).real {ω | hittingPos M {a} ω ≤ hittingPos M {b} ω} := by
  exact Kallenberg.Internal.Martingale.cond_hittingPos_lt_le hM hcont hM0 hpos ha hb

/-- [kallenberg2021], Lemma 9.32: almost surely, a nonnegative right-continuous super-martingale
vanishes from the first time `τ` on at which the process or its left limit is zero. The left limit
is Mathlib's `Function.leftLim`: it is `X 0` at time `0`, and `X t` if there is no left limit at
`t`. -/
theorem supermartingale_ae_eq_zero_of_debut_le {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Supermartingale X 𝓕 P) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (hnonneg : ∀ t, 0 ≤ᵐ[P] X t) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      debut {p : ℝ≥0 × Ω | min (X p.1 p.2) (Function.leftLim (fun s ↦ X s p.2) p.1) = 0} ω ≤ t →
        X t ω = 0 := by
  exact Kallenberg.Internal.Martingale.supermartingale_ae_eq_zero_of_debut_le hX hrc hnonneg

/-- [kallenberg2021], Theorem 9.33, Meyer's theorem: the supremum of an increasing sequence of
right-continuous super-martingales with bounded initial means. Almost surely, the supremum is finite
at all times and right-continuous; its real value is a super-martingale for the same filtration. -/
theorem supermartingale_iSup_of_monotone {𝓕 : Filtration ℝ≥0 m} {X : ℕ → ℝ≥0 → Ω → ℝ}
    (hX : ∀ n, Supermartingale (X n) 𝓕 P)
    (hrc : ∀ n, ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X n t ω)
    (hmono : ∀ n t, X n t ≤ᵐ[P] X (n + 1) t)
    (hbdd : BddAbove (Set.range fun n ↦ ∫ ω, X n 0 ω ∂P)) :
    (∀ᵐ ω ∂P, ∀ t, (⨆ n, (X n t ω : EReal)) < ⊤) ∧
      (∀ᵐ ω ∂P, IsRightContinuous fun t ↦ ⨆ n, (X n t ω : EReal)) ∧
      Supermartingale (fun t ω ↦ (⨆ n, (X n t ω : EReal)).toReal) 𝓕 P := by
  exact Kallenberg.Internal.Martingale.supermartingale_iSup_of_monotone hX hrc hmono hbdd

end ContinuousTime

end Kallenberg

