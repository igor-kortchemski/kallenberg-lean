/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticIntegrators.Definitions
public import Kallenberg.Internal.StochasticIntegrators.PredictableImageChecks
public import Kallenberg.Internal.StochasticIntegrators.RandomMeasureImageProcess

/-! # Images of semimartingales under predictable maps

[kallenberg2021], 27.16. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg

/-! ### 27.16: checks of the definitions -/

section PredictableImageChecks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- Check of `IsPredictableImage`: `X ∘ V⁻¹` is unique, up to a null set for each `t`. -/
theorem isVersion_of_isPredictableImage {T : Type*} [Preorder T] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {V : ℝ≥0 → Ω → T} {Y Y' : T → Ω → EuclideanSpace ℝ (Fin d)}
    (hY : IsPredictableImage 𝓕 P X V Y) (hY' : IsPredictableImage 𝓕 P X V Y') : IsVersion P Y Y' := by
  exact Kallenberg.Internal.StochasticIntegrators.isVersion_of_isPredictableImage h𝓕 hY hY'

/-- Check of `IsPredictableImage`: for `V_s = s` the process `X ∘ V⁻¹` is `X`, if `X` is a
semi-martingale with `X_0 = 0`. -/
theorem isPredictableImage_id {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i) (hX₀ : ∀ᵐ ω ∂P, X 0 ω = 0) :
    IsPredictableImage 𝓕 P X (fun s _ ↦ s) X := by
  exact Kallenberg.Internal.StochasticIntegrators.isPredictableImage_id h𝓕 hX hX₀

/-- [kallenberg2021], before Theorem 27.16: if `X_t = ξ (0, t]` for a random measure `ξ` on
`(0, ∞)`, then `(X ∘ V⁻¹)_t = (ξ ∘ V⁻¹) [0, t]`, the distribution function of the image of `ξ` under
`V`. The image of `ξ` is assumed to be finite on the intervals `[0, t]`. -/
theorem isTerminalPredictableIntegral_massProcess {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ) (hadapted : Adapted 𝓕 (massProcess ξ)) {V : ℝ≥0 → Ω → ℝ≥0}
    (hV : IsStronglyPredictable 𝓕 V) (hfin : ∀ᵐ ω ∂P, ∀ t, (ξ ω).map (fun s ↦ V s ω) (Set.Iic t) < ∞) (t : ℝ≥0) :
    IsTerminalPredictableIntegral 𝓕 P (massProcess ξ) (fun s ω ↦ (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (V s ω))
      fun ω ↦ ((ξ ω).map (fun s ↦ V s ω) (Set.Iic t)).toReal := by
  exact Kallenberg.Internal.StochasticIntegrators.isTerminalPredictableIntegral_massProcess h𝓕 hξ hadapted hV hfin t

/-- Check of `IsPredictableImageOnUnitInterval`: `(X ∘ V⁻¹)_t` is the value at the time `1` of the
integral of `1 {V_s ≤ t}` with respect to `X`. No limit is needed. -/
theorem isPredictableImageOnUnitInterval_iff {𝓕 : Filtration I m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {X : I → Ω → EuclideanSpace ℝ (Fin d)} {V : I → Ω → I} {Y : I → Ω → EuclideanSpace ℝ (Fin d)} :
    IsPredictableImageOnUnitInterval 𝓕 P X V Y ↔ ∀ (t : I) (i : Fin d), ∃ J : ℝ≥0 → Ω → ℝ,
      IsPredictableIntegral 𝓕.extendUnitInterval P (fun s ω ↦ X (unitInterval.capOne s) ω i)
        (fun s ω ↦ (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (V (unitInterval.capOne s) ω)) J ∧ ∀ᵐ ω ∂P, Y t ω i = J 1 ω := by
  exact Kallenberg.Internal.StochasticIntegrators.isPredictableImageOnUnitInterval_iff h𝓕

end PredictableImageChecks

end Kallenberg

