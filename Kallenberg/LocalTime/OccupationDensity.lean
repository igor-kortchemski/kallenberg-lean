/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.Internal.LocalTime.OccupationDensityFormula

/-! # Occupation densities of continuous semimartingales

[kallenberg2021], 29.5. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 29.2: the reflection lemma of Skorohod -/

section Stochastic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-! ### 29.5: occupation density and the formula of Itô and Tanaka -/

/-- [kallenberg2021], Theorem 29.5 (i) (Meyer, Wang): outside one null set,
`∫_0^t f (X_s) d[X]_s = ∫ f (x) L_t^x dx` for every measurable `f ≥ 0` and every `t`. Both sides are
in `[0, ∞]`, and `f` may take the value `∞`. Almost surely `L ≥ 0`, so that `ENNReal.ofReal` loses
nothing. -/
theorem ae_increasingIntegral_comp_eq_lintegral_mul_of_isSemimartingaleLocalTimeField (h𝓕 : 𝓕.IsCompleteFor P)
    {X Q : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) (hQ : IsSemimartingaleCovariation 𝓕 P X X Q) :
    ∀ᵐ ω ∂P, ∀ f : ℝ → ℝ≥0∞, Measurable f → ∀ t : ℝ≥0,
      increasingIntegral (fun s ω' ↦ f (X s ω')) Q t ω = ∫⁻ x, f x * ENNReal.ofReal (L x t ω) := by
  exact Kallenberg.Internal.LocalTime.ae_increasingIntegral_comp_eq_lintegral_mul_of_isSemimartingaleLocalTimeField h𝓕 hL hQ

/-- [kallenberg2021], after Theorem 29.5: outside one null set, for every `t`, the occupation
measure `η_t` of `X` for the clock `[X]` is absolutely continuous, with density `x ↦ L_t^x`. -/
theorem ae_clockOccupationMeasure_eq_withDensity_of_isSemimartingaleLocalTimeField (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) (hQ : IsSemimartingaleCovariation 𝓕 P X X Q) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, clockOccupationMeasure X Q t ω ≪ volume ∧
      clockOccupationMeasure X Q t ω = volume.withDensity fun x ↦ ENNReal.ofReal (L x t ω) := by
  exact Kallenberg.Internal.LocalTime.ae_clockOccupationMeasure_eq_withDensity_of_isSemimartingaleLocalTimeField h𝓕 hL hQ

end Stochastic

end Kallenberg

