/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.Internal.LocalTime.LeftSignOccupationMeasure
public import Kallenberg.Internal.LocalTime.ConvexSecondDerivativeMeasure
public import Kallenberg.Internal.LocalTime.AbsoluteContinuityDensity

/-! # The sign function and measures of convex functions

[kallenberg2021], 29.5. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### Checks of the definitions -/

section ChecksDeterministic

/-- Check of `Real.leftSign`: it is `1_{(0, ∞)} - 1_{(-∞, 0]}`, it is the left derivative of the
absolute value, and it is left-continuous. -/
theorem leftSign_eq_indicator_and_derivWithin_abs (x : ℝ) :
    Real.leftSign x = (Set.Ioi (0 : ℝ)).indicator 1 x - (Set.Iic (0 : ℝ)).indicator 1 x ∧
      derivWithin (fun y : ℝ ↦ |y|) (Set.Iio x) x = Real.leftSign x ∧ IsLeftContinuous Real.leftSign := by
  exact Kallenberg.Internal.LocalTime.leftSign_eq_indicator_and_derivWithin_abs x

/-- [kallenberg2021], before Theorem 29.5: `μ_f [x, y) = f'(y-) - f'(x-)`, and `μ_f` is the only
measure with this property. In particular it is finite on bounded sets. -/
theorem secondDerivMeasure_Ico {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    (∀ x y : ℝ, hf.secondDerivMeasure (Set.Ico x y) =
        ENNReal.ofReal (derivWithin f (Set.Iio y) y - derivWithin f (Set.Iio x) x)) ∧
      ∀ μ : Measure ℝ, (∀ x y : ℝ, x ≤ y → μ (Set.Ico x y) =
        ENNReal.ofReal (derivWithin f (Set.Iio y) y - derivWithin f (Set.Iio x) x)) → μ = hf.secondDerivMeasure := by
  exact Kallenberg.Internal.LocalTime.secondDerivMeasure_Ico hf

/-- Check of `ConvexOn.secondDerivMeasure`: for `f x = |x - a|` it is twice the unit mass at `a`. -/
theorem secondDerivMeasure_abs_sub (a : ℝ) (hf : ConvexOn ℝ Set.univ fun x : ℝ ↦ |x - a|) :
    hf.secondDerivMeasure = 2 • Measure.dirac a := by
  exact Kallenberg.Internal.LocalTime.secondDerivMeasure_abs_sub a hf

/-- Check of `ConvexOn.secondDerivMeasure`: for a convex function of class `C²` it has the density
`f''`. -/
theorem secondDerivMeasure_eq_withDensity {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (hf2 : ContDiff ℝ 2 f) :
    hf.secondDerivMeasure = volume.withDensity fun x ↦ ENNReal.ofReal (deriv (deriv f) x) := by
  exact Kallenberg.Internal.LocalTime.secondDerivMeasure_eq_withDensity hf hf2

/-- [kallenberg2021], before Theorem 29.5: for `f = g - k` with `g` and `k` convex, the signed
measure `μ_f = μ_g - μ_k` does not depend on the choice of `g` and `k`. This is written without
signed measures: if `g - k = g' - k'`, then `μ_g + μ_k' = μ_g' + μ_k`. -/
theorem secondDerivMeasure_add_eq_add_of_sub_eq_sub {g k g' k' : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (hk : ConvexOn ℝ Set.univ k)
    (hg' : ConvexOn ℝ Set.univ g') (hk' : ConvexOn ℝ Set.univ k') (h : ∀ x, g x - k x = g' x - k' x) :
    hg.secondDerivMeasure + hk'.secondDerivMeasure = hg'.secondDerivMeasure + hk.secondDerivMeasure := by
  exact Kallenberg.Internal.LocalTime.secondDerivMeasure_add_eq_add_of_sub_eq_sub hg hk hg' hk' h

/-- [kallenberg2021], formula (2) of Chapter 29: `η_t B = ∫_0^t 1_B (X_s) dQ_s`, and more generally
`∫ f dη_t = ∫_0^t f (X_s) dQ_s`, for a measurable path of `X`. -/
theorem clockOccupationMeasure_apply_and_lintegral {Ω E : Type*} [MeasurableSpace E] {X : ℝ≥0 → Ω → E} {Q : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hX : Measurable fun s ↦ X s ω) (t : ℝ≥0) :
    (∀ B : Set E, MeasurableSet B →
      clockOccupationMeasure X Q t ω B = increasingIntegral (fun s ω' ↦ B.indicator 1 (X s ω')) Q t ω) ∧
      ∀ f : E → ℝ≥0∞, Measurable f →
        ∫⁻ x, f x ∂clockOccupationMeasure X Q t ω = increasingIntegral (fun s ω' ↦ f (X s ω')) Q t ω := by
  exact Kallenberg.Internal.LocalTime.clockOccupationMeasure_apply_and_lintegral hX t

/-- Check of the hypotheses of `ito_formula_of_absolutelyContinuous_deriv`: a function on `ℝ` is
absolutely continuous on every bounded interval iff it is the integral of a locally integrable
density. -/
theorem locallyAbsolutelyContinuousFunction_iff_exists_density (F : ℝ → ℝ) :
    LocallyAbsolutelyContinuousFunction F ↔
      ∃ g : ℝ → ℝ, LocallyIntegrable g ∧ ∀ a b : ℝ, F b - F a = ∫ x in a..b, g x := by
  exact Kallenberg.Internal.LocalTime.locallyAbsolutelyContinuousFunction_iff_exists_density F

end ChecksDeterministic

end Kallenberg

