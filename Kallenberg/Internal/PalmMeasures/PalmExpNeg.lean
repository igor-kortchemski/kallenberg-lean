/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PointProcesses.ExpNeg

/-! # The function `x ↦ e^{-x}` on `[0, ∞]`

Two complements to `Kallenberg.Internal.PointProcesses.ExpNeg`, used for Laplace functionals of
random measures. -/

@[expose] public section

open scoped ENNReal

namespace Kallenberg.Internal.PalmMeasures

/-- The function `x ↦ e^{-x}` on `[0, ∞]`, with values in `[0, ∞]`, is measurable. -/
theorem measurable_expNegENN : Measurable (Internal.PointProcesses.expNegENN : ℝ≥0∞ → ℝ≥0∞) :=
  Internal.PointProcesses.expNegENN_antitone.measurable

/-- The number `e^{-x}` is `1 - (1 - e^{-x})` in `[0, ∞]`. -/
theorem ofReal_expNeg_eq_one_sub_oneSubExpNeg (x : ℝ≥0∞) : ENNReal.ofReal (ENNReal.expNeg x) = 1 - ENNReal.oneSubExpNeg x := by
  rw [← Internal.PointProcesses.expNegENN_eq_ofReal_expNeg, Internal.PointProcesses.oneSubExpNeg_eq_expNegENN,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (Internal.PointProcesses.expNegENN_le_one x)]

end Kallenberg.Internal.PalmMeasures
