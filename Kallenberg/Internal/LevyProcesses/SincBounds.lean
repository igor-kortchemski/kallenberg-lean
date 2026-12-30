/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Lower bounds for `1 - sinc`

The truncated square `min (y ^ 2) 1` is bounded by a multiple of `1 - sinc (δ * y)`. -/

@[expose] public section

namespace Kallenberg.Internal.LevyProcesses

/-- The function `1 - sinc` is at least `min (z ^ 2) 1 / 32`. -/
lemma min_sq_le_one_sub_sinc (z : ℝ) : min (z ^ 2) 1 / 32 ≤ 1 - Real.sinc z := by
  wlog hz0 : 0 ≤ z generalizing z
  · have h := this (-z) (by linarith)
    simpa [Real.sinc_neg] using h
  rcases hz0.eq_or_lt with rfl | hpos
  · simp [Real.sinc_zero]
  rw [Real.sinc_of_ne_zero hpos.ne']
  rcases le_total z 2 with hz | hz
  · have habs : |z / 2| = z / 2 := abs_of_nonneg (by linarith)
    have hb := (abs_le.1 (Real.sin_bound (x := z / 2) (by rw [habs]; linarith))).2
    rw [habs] at hb
    have hsin0 : 0 ≤ Real.sin (z / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
    have h1 : Real.sin z ≤ 2 * Real.sin (z / 2) := by
      have : Real.sin z = 2 * Real.sin (z / 2) * Real.cos (z / 2) := by
        rw [← Real.sin_two_mul]
        congr 1
        ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)
    have h2 : (z / 2) ^ 5 ≤ (z / 2) ^ 3 := pow_le_pow_of_le_one (by linarith) (by linarith) (by norm_num)
    have h3 : Real.sin z ≤ z - z ^ 3 / 32 := by
      have : 0 ≤ z ^ 3 := by positivity
      have e : (z / 2) ^ 3 = z ^ 3 / 8 := by ring
      rw [e] at h2 hb
      linarith
    have h4 : Real.sin z / z ≤ 1 - z ^ 2 / 32 := by
      rw [div_le_iff₀ hpos]
      linarith [show (1 - z ^ 2 / 32) * z = z - z ^ 3 / 32 by ring]
    linarith [min_le_left (z ^ 2) 1]
  · have h1 : Real.sin z / z ≤ 1 / 2 := by
      rw [div_le_iff₀ hpos]
      linarith [Real.sin_le_one z]
    linarith [min_le_right (z ^ 2) 1]

/-- For `0 < δ ≤ 1`, the truncated square of `y` is at most `(32 / δ ^ 2) * (1 - sinc (δ * y))`. -/
lemma min_sq_one_le_mul_one_sub_sinc {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (y : ℝ) :
    min (y ^ 2) 1 ≤ (32 / δ ^ 2) * (1 - Real.sinc (δ * y)) := by
  have h1 := min_sq_le_one_sub_sinc (δ * y)
  have h2 : δ ^ 2 * min (y ^ 2) 1 ≤ min ((δ * y) ^ 2) 1 := by
    refine le_min ?_ ?_
    · rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    · exact (mul_le_of_le_one_left (le_min (sq_nonneg _) zero_le_one) (pow_le_one₀ hδ0.le hδ1)).trans (min_le_right _ _)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

end Kallenberg.Internal.LevyProcesses
