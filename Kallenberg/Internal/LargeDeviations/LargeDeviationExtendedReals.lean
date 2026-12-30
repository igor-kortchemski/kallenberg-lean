/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions

/-! # Large deviations helpers: extended real numbers

Order properties of `EReal.toENNReal`, the opposite of a supremum, and the cancellation of the
factor `n` in the rates `n⁻¹ log (p ^ n)`. -/

@[expose] public section

open scoped ENNReal

namespace Kallenberg.Internal.LargeDeviations

/-- The nonnegative part of an extended real number `x` is at most `y : ℝ≥0∞` if and only if
`x ≤ y`. -/
theorem toENNReal_le_iff {x : EReal} {y : ℝ≥0∞} : x.toENNReal ≤ y ↔ x ≤ (y : EReal) := by
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal_eq_max, max_le_iff]
  exact and_iff_right (EReal.coe_ennreal_nonneg y)

/-- The nonnegative part of a supremum in `[-∞, ∞]` is the supremum of the nonnegative parts. -/
theorem toENNReal_iSup {ι : Sort*} (f : ι → EReal) : (⨆ i, f i).toENNReal = ⨆ i, (f i).toENNReal :=
  le_antisymm (toENNReal_le_iff.2 (iSup_le fun i ↦ toENNReal_le_iff.1 (le_iSup (fun j ↦ (f j).toENNReal) i)))
    (iSup_le fun i ↦ EReal.toENNReal_le_toENNReal (le_iSup f i))

/-- In `[-∞, ∞]`, the opposite of a supremum is the infimum of the opposites. -/
theorem neg_iSup_eq_iInf_neg {ι : Sort*} (f : ι → EReal) : -(⨆ i, f i) = ⨅ i, -f i := by
  apply le_antisymm
  · exact le_iInf fun i ↦ EReal.neg_le_neg_iff.2 (le_iSup f i)
  · rw [EReal.le_neg]
    refine iSup_le fun i ↦ ?_
    rw [EReal.le_neg]
    exact iInf_le (fun i ↦ -f i) i

/-- For `n ≥ 1` and `L` in `[-∞, ∞]`, `n⁻¹ (n L) = L`. -/
theorem inv_natCast_mul_natCast_mul {n : ℕ} (hn : 1 ≤ n) (L : EReal) :
    (((n : ℝ)⁻¹ : ℝ) : EReal) * ((n : EReal) * L) = L := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [← EReal.coe_coe_eq_natCast, ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hn0, EReal.coe_one, one_mul]

end Kallenberg.Internal.LargeDeviations
