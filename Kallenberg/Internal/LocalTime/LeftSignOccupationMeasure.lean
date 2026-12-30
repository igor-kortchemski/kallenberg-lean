/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions

/-! # Auxiliary results: The left-continuous sign and the occupation measure

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ConvexMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-- The left-continuous sign `Real.leftSign` is measurable. -/
theorem measurable_real_leftSign : Measurable Real.leftSign := by
  unfold Real.leftSign
  exact measurable_const.ite measurableSet_Ioi measurable_const

/-- The left-continuous sign has absolute value `1`. -/
theorem abs_real_leftSign (x : ℝ) : |Real.leftSign x| = 1 := by
  unfold Real.leftSign
  split_ifs <;> simp

/-- The left-continuous sign has square `1`. -/
theorem real_leftSign_sq (x : ℝ) : Real.leftSign x ^ 2 = 1 := by
  unfold Real.leftSign
  split_ifs <;> norm_num

/-- Check of `Real.leftSign`: it is `1_{(0, ∞)} - 1_{(-∞, 0]}`, it is the left derivative of the
absolute value, and it is left-continuous. -/
theorem leftSign_eq_indicator_and_derivWithin_abs (x : ℝ) :
    Real.leftSign x = (Set.Ioi (0 : ℝ)).indicator 1 x - (Set.Iic (0 : ℝ)).indicator 1 x ∧
      derivWithin (fun y : ℝ ↦ |y|) (Set.Iio x) x = Real.leftSign x ∧ IsLeftContinuous Real.leftSign := by
  constructor
  · by_cases hx : 0 < x
    · simp [Real.leftSign, Set.indicator, hx, not_le.mpr hx]
    · simp [Real.leftSign, Set.indicator, hx, le_of_not_gt hx]
  · constructor
    · rcases le_or_gt x 0 with hx | hx
      · have h1 : HasDerivWithinAt (fun y : ℝ => -y) (-1) (Set.Iio x) x :=
          (hasDerivAt_neg x).hasDerivWithinAt
        have heq : (fun y : ℝ => |y|) =ᶠ[𝓝[Set.Iio x] x] (fun y : ℝ => -y) := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact abs_of_neg (lt_of_lt_of_le hy hx)
        have hderiv : HasDerivWithinAt (fun y : ℝ => |y|) (-1) (Set.Iio x) x :=
          h1.congr_of_eventuallyEq heq (abs_of_nonpos hx)
        rw [hderiv.derivWithin (uniqueDiffWithinAt_Iio x)]
        simp [Real.leftSign, hx]
      · have h1 : HasDerivWithinAt (fun y : ℝ => y) 1 (Set.Iio x) x :=
          (hasDerivAt_id x).hasDerivWithinAt
        have heq : (fun y : ℝ => |y|) =ᶠ[𝓝[Set.Iio x] x] (fun y : ℝ => y) := by
          filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx)] with y hy
          exact abs_of_pos hy
        have hderiv : HasDerivWithinAt (fun y : ℝ => |y|) 1 (Set.Iio x) x :=
          h1.congr_of_eventuallyEq heq (abs_of_pos hx)
        rw [hderiv.derivWithin (uniqueDiffWithinAt_Iio x)]
        simp [Real.leftSign, hx]
    · intro a
      rcases le_or_gt a 0 with ha | ha
      · have hconst : ContinuousWithinAt (fun _ : ℝ => (-1 : ℝ)) (Set.Iio a) a :=
          continuousWithinAt_const
        have heq : Real.leftSign =ᶠ[𝓝[Set.Iio a] a] (fun _ : ℝ => (-1 : ℝ)) := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          rw [Real.leftSign]
          exact ite_eq_right (not_lt.mpr (le_of_lt (lt_of_lt_of_le hy ha)))
        have hval : Real.leftSign a = -1 := by
          rw [Real.leftSign]
          exact ite_eq_right (not_lt.mpr ha)
        exact hconst.congr_of_eventuallyEq heq hval
      · have hconst : ContinuousWithinAt (fun _ : ℝ => (1 : ℝ)) (Set.Iio a) a :=
          continuousWithinAt_const
        have heq : Real.leftSign =ᶠ[𝓝[Set.Iio a] a] (fun _ : ℝ => (1 : ℝ)) := by
          filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ha)] with y hy
          rw [Real.leftSign]
          exact ite_eq_left (show 0 < y from hy)
        have hval : Real.leftSign a = 1 := by
          rw [Real.leftSign]
          exact ite_eq_left ha
        exact hconst.congr_of_eventuallyEq heq hval

/-- [kallenberg2021], formula (2) of Chapter 29: `η_t B = ∫_0^t 1_B (X_s) dQ_s`, and more generally
`∫ f dη_t = ∫_0^t f (X_s) dQ_s`, for a measurable path of `X`. -/
theorem clockOccupationMeasure_apply_and_lintegral {Ω E : Type*} [MeasurableSpace E] {X : ℝ≥0 → Ω → E} {Q : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hX : Measurable fun s ↦ X s ω) (t : ℝ≥0) :
    (∀ B : Set E, MeasurableSet B →
      clockOccupationMeasure X Q t ω B = increasingIntegral (fun s ω' ↦ B.indicator 1 (X s ω')) Q t ω) ∧
      ∀ f : E → ℝ≥0∞, Measurable f →
        ∫⁻ x, f x ∂clockOccupationMeasure X Q t ω = increasingIntegral (fun s ω' ↦ f (X s ω')) Q t ω := by
  constructor
  · intro B hB
    unfold clockOccupationMeasure increasingIntegral
    rw [Measure.map_apply hX hB]
    have hcomp : (fun s : ℝ≥0 => (B.indicator (1 : E → ℝ≥0∞)) (X s ω)) =
        (fun s : ℝ≥0 => (((fun s : ℝ≥0 => X s ω) ⁻¹' B).indicator (1 : ℝ≥0 → ℝ≥0∞)) s) := by
      funext s
      rfl
    rw [hcomp, lintegral_indicator_one (hX hB)]
  · intro f hf
    unfold clockOccupationMeasure increasingIntegral
    rw [lintegral_map hf hX]

end Kallenberg.Internal.LocalTime
