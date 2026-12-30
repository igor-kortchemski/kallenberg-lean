/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base

/-! # The absolute value on `[-∞, ∞]`

Measurability of `EReal.abs`, and the bound `|a| ≤ b` from `a ≤ b` and `-a ≤ b`. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Kallenberg.Internal.ErgodicTheory

/-- The absolute value `x ↦ |x|` on `EReal`, with values in `[0, ∞]`, is measurable. -/
theorem EReal.measurable_abs : Measurable fun x : EReal => x.abs := by
  refine EReal.measurable_of_measurable_real ?_
  change Measurable fun p : ℝ => ENNReal.ofReal |p|
  exact ENNReal.measurable_ofReal.comp continuous_abs.measurable

/-- In `[-∞, ∞]`, if `a ≤ b` and `-a ≤ b`, then `|a| ≤ b.toENNReal`. -/
theorem EReal.abs_le_toENNReal {a b : EReal} (hab : a ≤ b) (hneg : -a ≤ b) :
    a.abs ≤ b.toENNReal := by
  induction a using EReal.rec with
  | bot =>
      have hb : b = ⊤ := le_antisymm le_top hneg
      subst hb
      simp
  | coe x =>
      induction b using EReal.rec with
      | bot => exact (EReal.coe_ne_bot x (le_bot_iff.mp hab)).elim
      | coe y =>
          rw [EReal.abs_def, EReal.real_coe_toENNReal]
          have hxy : x ≤ y := EReal.coe_le_coe_iff.mp hab
          have hnxy : -x ≤ y := by
            rw [← EReal.coe_neg] at hneg
            exact EReal.coe_le_coe_iff.mp hneg
          exact ENNReal.ofReal_le_ofReal (abs_le'.2 ⟨hxy, hnxy⟩)
      | top => simp
  | top =>
      have hb : b = ⊤ := le_antisymm le_top hab
      subst hb
      simp

end Kallenberg.Internal.ErgodicTheory
