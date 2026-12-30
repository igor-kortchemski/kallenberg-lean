/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Basic.ENNReal.BigOperators

/-! # Real parts of extended nonnegative numbers

Small identities between `[0, ∞]` and `ℝ`: the norm of a real part, finite sums and averages, the
symmetric difference, and the complement of a truncated quotient. -/

@[expose] public section

open scoped ENNReal

namespace Kallenberg.Internal.ErgodicTheory

/-- For finite `a, b : ℝ≥0∞`, the symmetric distance `(a - b) + (b - a)` is the real distance
`|a.toReal - b.toReal|` embedded in `[0, ∞]`. -/
theorem add_tsub_add_tsub_eq_ofReal_abs_toReal_sub {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    (a - b) + (b - a) = ENNReal.ofReal |a.toReal - b.toReal| := by
  rcases le_total b a with h | h
  · rw [tsub_eq_zero_of_le h, add_zero,
      abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono ha h)),
      ← ENNReal.toReal_sub_of_le h ha, ENNReal.ofReal_toReal (ENNReal.sub_ne_top ha)]
  · rw [tsub_eq_zero_of_le h, zero_add,
      abs_of_nonpos (sub_nonpos.2 (ENNReal.toReal_mono hb h)), neg_sub,
      ← ENNReal.toReal_sub_of_le h hb, ENNReal.ofReal_toReal (ENNReal.sub_ne_top hb)]

/-- For `a : ℝ≥0∞`, the real number `a.toReal` has extended norm at most `a`. -/
lemma enorm_toReal_le (a : ℝ≥0∞) : ‖a.toReal‖ₑ ≤ a := by
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

/-- If all terms of a finite sum of extended nonnegative reals are finite, the sum is the
embedding of the sum of the real parts. -/
lemma ofReal_sum_toReal_eq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    (hf : ∀ k ∈ s, f k ≠ ⊤) :
    ENNReal.ofReal (∑ k ∈ s, (f k).toReal) = ∑ k ∈ s, f k := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ ENNReal.toReal_nonneg)]
  exact Finset.sum_congr rfl fun k hk ↦ ENNReal.ofReal_toReal (hf k hk)

/-- For a positive integer `n` and finite extended nonnegative reals `f k`, multiplying the
finite sum by `n⁻¹` in `[0, ∞]` agrees with the embedding of the corresponding real product. -/
lemma inv_nat_mul_sum_eq_ofReal {ι : Type*} (s : Finset ι) {n : ℕ} (hn : 1 ≤ n)
    (f : ι → ℝ≥0∞) (hf : ∀ k ∈ s, f k ≠ ⊤) :
    (n : ℝ≥0∞)⁻¹ * ∑ k ∈ s, f k =
      ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ k ∈ s, (f k).toReal) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg n)), ofReal_sum_toReal_eq_sum s f hf,
    ENNReal.ofReal_inv_of_pos hnpos, ENNReal.ofReal_natCast]

/-- For `Y < r`, the number `1 - Y / r` computed in `ℝ` is `1 - (Y / r) ∧ 1` computed in `[0, ∞]`.
-/
lemma ofReal_one_sub_toReal_div_eq_one_sub_min {Y : ℝ≥0∞} {r : ℝ} (hr : 0 < r)
    (hYr : Y < ENNReal.ofReal r) :
    ENNReal.ofReal (1 - Y.toReal / r) = 1 - min (Y / ENNReal.ofReal r) 1 := by
  have hYtop : Y ≠ ∞ := (hYr.trans ENNReal.ofReal_lt_top).ne
  have hle1 : Y / ENNReal.ofReal r ≤ 1 := ENNReal.div_le_of_le_mul (by simpa using hYr.le)
  rw [min_eq_left hle1, ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_toReal hYtop]

end Kallenberg.Internal.ErgodicTheory
