/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.JumpProcess.Points

/-! # Lebesgue measure on the unit interval of `ℝ₊`

The interval `[0, 1]` has mass `1` for Lebesgue measure on `ℝ≥0`, used for the time averages of
laws. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Kallenberg.Internal.ErgodicTheory

/-- Lebesgue measure of `[0, 1]` in `ℝ≥0` is `1`. -/
theorem lebesgueNNReal_Icc_zero_one : lebesgueNNReal (Set.Icc 0 1) = 1 := by
  rw [← Set.Ico_union_right zero_le_one, measure_union (by simp) (measurableSet_singleton _), Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico,
    Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton]
  simp

/-- Lebesgue measure on `[0, 1]`, as a measure on `ℝ≥0`, is a probability measure. -/
theorem isProbabilityMeasure_lebesgueNNReal_restrict_Icc : IsProbabilityMeasure (lebesgueNNReal.restrict (Set.Icc 0 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, lebesgueNNReal_Icc_zero_one]⟩

end Kallenberg.Internal.ErgodicTheory
