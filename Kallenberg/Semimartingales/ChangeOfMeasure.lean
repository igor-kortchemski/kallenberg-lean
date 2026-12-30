/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.DensityProcessChecks
public import Kallenberg.Internal.Semimartingales.CoinTossDensityProcess
public import Kallenberg.Internal.Semimartingales.DensityProcessExistence
public import Kallenberg.Internal.Semimartingales.DensityLowerBound
public import Kallenberg.Internal.Semimartingales.GirsanovTheorem
public import Kallenberg.Internal.Semimartingales.FiniteHorizonChangeOfMeasure
public import Kallenberg.Internal.Semimartingales.SemimartingaleMeasureChange
public import Kallenberg.Internal.Semimartingales.FiniteHorizonSemimartingales

/-! # Change of measure for semimartingales

[kallenberg2021], 20.9, 20.11. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 20.9 and 20.11: change of measure -/

section ChangeOfMeasure

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 m}

/-- Check of `IsDensityProcess`: a density process is a martingale for `P`, with mean `1`. So the
hypothesis of Theorem 20.9 that `Z` is a local martingale follows from the relation between `P` and
`Q`. -/
theorem martingale_and_integral_eq_one_of_isDensityProcess {Z : ℝ≥0 → Ω → ℝ} (hZ : IsDensityProcess 𝓕 P Q Z) :
    Martingale Z 𝓕 P ∧ ∀ t, ∫ ω, Z t ω ∂P = 1 := by
  exact Kallenberg.Internal.Semimartingales.martingale_and_integral_eq_one_of_isDensityProcess hZ

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- A consequence of the usual conditions: if `𝓕 0` contains the null sets of `P`, and `Q ≪ P` on
every `𝓕 t`, `t > 0`, then `Q ≪ P` on the whole σ-field. For `Q ≪ P` on each `𝓕 t` only, see
`Filtration.IsCompleteOnFiniteHorizons`. -/
theorem absolutelyContinuous_of_isCompleteFor (h𝓕 : 𝓕.IsCompleteFor P)
    (hQP : ∀ t : ℝ≥0, 0 < t → ∀ A : Set Ω, MeasurableSet[𝓕 t] A → P A = 0 → Q A = 0) : Q ≪ P := by
  exact Kallenberg.Internal.Semimartingales.absolutelyContinuous_of_isCompleteFor h𝓕 hQP

omit [IsProbabilityMeasure P] in
/-- Check of `Filtration.IsCompleteOnFiniteHorizons`: it follows from the completeness of the book.
-/
theorem isCompleteOnFiniteHorizons_of_isCompleteFor (h𝓕 : 𝓕.IsCompleteFor P) : 𝓕.IsCompleteOnFiniteHorizons P := by
  exact Kallenberg.Internal.Semimartingales.isCompleteOnFiniteHorizons_of_isCompleteFor h𝓕

/-- Check of `Filtration.IsCompleteOnFiniteHorizons` and `IsDensityProcess`: for a right-continuous
filtration that is only complete on finite horizons, there may be a density process with regular
paths for every `ω` although `P` and `Q` are mutually singular on the whole σ-field. By
`absolutelyContinuous_of_isCompleteFor`, this is impossible if `𝓕` is complete for `P`. -/
theorem exists_isDensityProcess_mutuallySingular : ∃ (Ω : Type) (m : MeasurableSpace Ω) (P Q : Measure Ω)
    (𝓕 : Filtration ℝ≥0 m) (Z : ℝ≥0 → Ω → ℝ), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ 𝓕.IsRightContinuous ∧
      𝓕.IsCompleteOnFiniteHorizons P ∧ IsDensityProcess 𝓕 P Q Z ∧ (∀ ω, IsCadlag fun t ↦ Z t ω) ∧ P ⟂ₘ Q := by
  exact Kallenberg.Internal.Semimartingales.exists_isDensityProcess_mutuallySingular

variable [𝓕.IsRightContinuous]

/-- [kallenberg2021], proof of Corollary 20.11: if `Q ≪ P` on every `𝓕 t`, `t > 0`, there is a
density process of `Q` with respect to `P`, and it is unique almost surely for `P`. It can be chosen
nonnegative, with regular paths, for every `ω`. Completeness on finite horizons is enough; it
follows from the completeness of the book, by `isCompleteOnFiniteHorizons_of_isCompleteFor`. -/
theorem exists_isDensityProcess_and_unique (h𝓕 : 𝓕.IsCompleteOnFiniteHorizons P)
    (hQP : ∀ t : ℝ≥0, 0 < t → ∀ A : Set Ω, MeasurableSet[𝓕 t] A → P A = 0 → Q A = 0) :
    (∃ Z : ℝ≥0 → Ω → ℝ, IsDensityProcess 𝓕 P Q Z ∧ (∀ ω, IsCadlag fun t ↦ Z t ω) ∧ ∀ t ω, 0 ≤ Z t ω) ∧
      ∀ Z Z' : ℝ≥0 → Ω → ℝ, IsDensityProcess 𝓕 P Q Z → IsDensityProcess 𝓕 P Q Z' → Indistinguishable P Z Z' := by
  exact Kallenberg.Internal.Semimartingales.exists_isDensityProcess_and_unique h𝓕 hQP

omit [IsProbabilityMeasure Q] [𝓕.IsRightContinuous] in
/-- [kallenberg2021], Theorem 20.9 and its proof: `Z` may vanish with positive probability for `P`,
but almost surely for `Q` it is bounded below by a positive constant on every `[0, t]`. So
`∫_0^t Z_-⁻¹ |dD|` is finite, almost surely for `Q`, for every process `D` with regular paths of
locally finite variation, almost surely for `P`. -/
theorem ae_exists_pos_le_of_isDensityProcess (h𝓕 : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → ℝ} (hZ : IsDensityProcess 𝓕 P Q Z) :
    (∀ᵐ ω ∂Q, ∀ t : ℝ≥0, ∃ c : ℝ, 0 < c ∧ ∀ s ≤ t, c ≤ Z s ω ∧ c ≤ leftLimProcess Z s ω) ∧
      ∀ D : ℝ≥0 → Ω → ℝ, (∀ᵐ ω ∂P, IsCadlag fun t ↦ D t ω) → HasLocallyFiniteVariation P D → ∀ᵐ ω ∂Q, ∀ t : ℝ≥0,
        ∫⁻ s in Set.Ioc 0 t, ‖(leftLimProcess Z s ω)⁻¹‖ₑ ∂pathVariationMeasure (fun s ↦ D s ω) < ∞ := by
  exact Kallenberg.Internal.Semimartingales.ae_exists_pos_le_of_isDensityProcess h𝓕 hZ

omit [IsProbabilityMeasure Q] [𝓕.IsRightContinuous] in
/-- The bounds of `ae_exists_pos_le_of_isDensityProcess` when `𝓕` need not be complete. The paths of
`Z` and `D` are regular for every `ω`, and `D` is adapted: an exceptional null set of `P` that
depends on the whole future could have positive measure for `Q`. So the integral in
`isLocalMartingale_sub_integral_of_isCompleteOnFiniteHorizons` exists almost surely for `Q`. -/
theorem ae_exists_pos_le_of_isDensityProcess_of_forall_isCadlag {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsDensityProcess 𝓕 P Q Z) (hZcad : ∀ ω, IsCadlag fun t ↦ Z t ω) :
    (∀ᵐ ω ∂Q, ∀ t : ℝ≥0, ∃ c : ℝ, 0 < c ∧ ∀ s ≤ t, c ≤ Z s ω ∧ c ≤ leftLimProcess Z s ω) ∧
      ∀ D : ℝ≥0 → Ω → ℝ, Adapted 𝓕 D → (∀ ω, IsCadlag fun t ↦ D t ω) → HasLocallyFiniteVariation P D → ∀ᵐ ω ∂Q, ∀ t : ℝ≥0,
        ∫⁻ s in Set.Ioc 0 t, ‖(leftLimProcess Z s ω)⁻¹‖ₑ ∂pathVariationMeasure (fun s ↦ D s ω) < ∞ := by
  exact Kallenberg.Internal.Semimartingales.ae_exists_pos_le_of_isDensityProcess_of_forall_isCadlag hZ hZcad

/-- [kallenberg2021], Theorem 20.9 (van Schuppen, Wong): let `Z` be a density process of `Q` with
respect to `P`, and `M` a regular local martingale for `P` such that `C = [M, Z]`, computed for `P`,
has locally integrable variation. Then `C` has a compensator `D = ⟨M, Z⟩` for `P`, and for every
such `D` the process `M - Z_-⁻¹ · D` is a local martingale for `Q`, with regular paths almost surely
for `Q`. The integral is a Stieltjes integral, which exists almost surely for `Q`, by
`ae_exists_pos_le_of_isDensityProcess`. -/
theorem isLocalMartingale_sub_integral_of_isDensityProcess (h𝓕 : 𝓕.IsCompleteFor P) {Z M C : ℝ≥0 → Ω → ℝ}
    (hZ : IsDensityProcess 𝓕 P Q Z) (hM : IsLocalMartingale 𝓕 P M) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω)
    (hC : IsOptionalCovariation 𝓕 P M Z C) (hint : HasLocallyIntegrableVariation 𝓕 P C) :
    (∃ D : ℝ≥0 → Ω → ℝ, IsSignedCompensator 𝓕 P C D) ∧ ∀ D : ℝ≥0 → Ω → ℝ, IsSignedCompensator 𝓕 P C D →
      IsLocalMartingale 𝓕 Q (fun t ω ↦ M t ω - finiteVariationIntegral (fun s ω ↦ (leftLimProcess Z s ω)⁻¹) D t ω) ∧
        ∀ᵐ ω ∂Q, IsCadlag fun t ↦ M t ω - finiteVariationIntegral (fun s ω ↦ (leftLimProcess Z s ω)⁻¹) D t ω := by
  exact Kallenberg.Internal.Semimartingales.isLocalMartingale_sub_integral_of_isDensityProcess h𝓕 hZ hM hcad hC hint

/-- [kallenberg2021], Theorem 20.9, when `𝓕` is only complete on finite horizons, so that `Q` need
not be absolutely continuous with respect to `P` on the whole σ-field. The paths are regular for
every `ω`, and `D = ⟨M, Z⟩`, the compensator of `M Z` for `P`, is measurable for the predictable
σ-field: an exceptional null set of `P` could have positive measure for `Q`. -/
theorem isLocalMartingale_sub_integral_of_isCompleteOnFiniteHorizons (h𝓕 : 𝓕.IsCompleteOnFiniteHorizons P)
    {Z M D : ℝ≥0 → Ω → ℝ} (hZ : IsDensityProcess 𝓕 P Q Z) (hZcad : ∀ ω, IsCadlag fun t ↦ Z t ω)
    (hM : IsLocalMartingale 𝓕 P M) (hMcad : ∀ ω, IsCadlag fun t ↦ M t ω) (hD : IsPredictableCovariation 𝓕 P M Z D)
    (hDpred : IsStronglyPredictable 𝓕 D) (hDcad : ∀ ω, IsCadlag fun t ↦ D t ω) :
    IsLocalMartingale 𝓕 Q (fun t ω ↦ M t ω - finiteVariationIntegral (fun s ω ↦ (leftLimProcess Z s ω)⁻¹) D t ω) ∧
      ∀ᵐ ω ∂Q, IsCadlag fun t ↦ M t ω - finiteVariationIntegral (fun s ω ↦ (leftLimProcess Z s ω)⁻¹) D t ω := by
  exact Kallenberg.Internal.Semimartingales.isLocalMartingale_sub_integral_of_isCompleteOnFiniteHorizons h𝓕 hZ hZcad hM hMcad hD hDpred hDcad

/-- [kallenberg2021], Corollary 20.11 (Jacod): if `Q ≪ P` on `𝓕 t` for every `t > 0`, then every
semi-martingale for `P` is a semi-martingale for `Q`, with the same filtration. -/
theorem isSemimartingale_of_forall_measure_eq_zero (h𝓕 : 𝓕.IsCompleteFor P)
    (hQP : ∀ t : ℝ≥0, 0 < t → ∀ A : Set Ω, MeasurableSet[𝓕 t] A → P A = 0 → Q A = 0) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingale 𝓕 P X) : IsSemimartingale 𝓕 Q X := by
  exact Kallenberg.Internal.Semimartingales.isSemimartingale_of_forall_measure_eq_zero h𝓕 hQP hX

/-- [kallenberg2021], Corollary 20.11, when `𝓕` is only complete on finite horizons, so that `Q`
need not be absolutely continuous with respect to `P` on the whole σ-field. The paths of `X` are
regular for every `ω`. -/
theorem isSemimartingale_of_forall_measure_eq_zero_of_isCompleteOnFiniteHorizons (h𝓕 : 𝓕.IsCompleteOnFiniteHorizons P)
    (hQP : ∀ t : ℝ≥0, 0 < t → ∀ A : Set Ω, MeasurableSet[𝓕 t] A → P A = 0 → Q A = 0) {X : ℝ≥0 → Ω → ℝ}
    (hcad : ∀ ω, IsCadlag fun t ↦ X t ω) (hX : IsSemimartingale 𝓕 P X) : IsSemimartingale 𝓕 Q X := by
  exact Kallenberg.Internal.Semimartingales.isSemimartingale_of_forall_measure_eq_zero_of_isCompleteOnFiniteHorizons h𝓕 hQP hcad hX

end ChangeOfMeasure

end Kallenberg

