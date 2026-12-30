/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral

/-! # Truncations of a real number

The cut-off `cutoff n x`, which is `x` if `|x| ≤ n` and `0` otherwise, and the continuous function
`largePart c`, which for `c > 0` vanishes near `0` and is within `c / 2` of the identity. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The truncation of `x` at the level `n`: `x` if `|x| ≤ n`, and `0` otherwise. -/
noncomputable def cutoff (n : ℕ) (x : ℝ) : ℝ := if |x| ≤ n then x else 0

/-- The cut-off at the level `n` is measurable. -/
theorem measurable_cutoff (n : ℕ) : Measurable (cutoff n) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_id measurable_const

/-- The cut-off at the level `n` is bounded by `n`. -/
theorem abs_cutoff_le (n : ℕ) (x : ℝ) : |cutoff n x| ≤ n := by
  unfold cutoff
  split_ifs with h
  · exact h
  · simp

/-- The cut-off does not increase the absolute value. -/
theorem abs_cutoff_le_abs (n : ℕ) (x : ℝ) : |cutoff n x| ≤ |x| := by
  unfold cutoff
  split_ifs with h <;> simp

/-- What the cut-off removes from `x` is at most `|x|` in absolute value. -/
theorem abs_sub_cutoff_le_abs (n : ℕ) (x : ℝ) : |x - cutoff n x| ≤ |x| := by
  unfold cutoff
  split_ifs with h <;> simp

/-- The cut-offs of `x` at the level `n` equal `x` for large `n`. -/
theorem eventually_cutoff_eq (x : ℝ) : ∀ᶠ n : ℕ in atTop, cutoff n x = x := by
  obtain ⟨N, hN⟩ := exists_nat_ge |x|
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  exact ite_eq_left (hN.trans hn')

/-- For `c > 0`, a continuous truncation of the identity, which vanishes near `0` and is the
identity off `(-c / 2, c / 2)`. For `c ≤ 0` it is `0`. -/
noncomputable def largePart (c x : ℝ) : ℝ := x * min 1 (max 0 (4 * |x| / c - 1))

/-- The function `largePart c` is continuous. -/
theorem continuous_largePart (c : ℝ) : Continuous (largePart c) := by
  unfold largePart
  fun_prop

/-- The function `largePart c` vanishes on `[-c / 4, c / 4]`. -/
theorem largePart_eq_zero {c x : ℝ} (hc : 0 < c) (hx : |x| ≤ c / 4) : largePart c x = 0 := by
  have h1 : 4 * |x| / c - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hc]
    linarith
  rw [largePart, max_eq_left h1, min_eq_right zero_le_one, mul_zero]

/-- The function `largePart c` does not increase the absolute value. -/
theorem abs_largePart_le (c x : ℝ) : |largePart c x| ≤ |x| := by
  have h0 : 0 ≤ min 1 (max 0 (4 * |x| / c - 1)) := le_min zero_le_one (le_max_left _ _)
  rw [largePart, abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_right (abs_nonneg x) (min_le_left _ _)

/-- The function `largePart c` is within `c / 2` of the identity. -/
theorem abs_sub_largePart_le {c : ℝ} (hc : 0 < c) (x : ℝ) : |x - largePart c x| ≤ c / 2 := by
  have h0 : 0 ≤ min 1 (max 0 (4 * |x| / c - 1)) := le_min zero_le_one (le_max_left _ _)
  have h1 : min 1 (max 0 (4 * |x| / c - 1)) ≤ 1 := min_le_left _ _
  rcases le_total |x| (c / 2) with hx | hx
  · have h2 : x - largePart c x = x * (1 - min 1 (max 0 (4 * |x| / c - 1))) := by
      rw [largePart]
      ring
    rw [h2, abs_mul, abs_of_nonneg (sub_nonneg.2 h1)]
    exact (mul_le_of_le_one_right (abs_nonneg x) (by linarith)).trans hx
  · have h2 : 1 ≤ 4 * |x| / c - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hc]
      linarith
    rw [largePart, min_eq_left (h2.trans (le_max_right _ _)), mul_one, sub_self, abs_zero]
    linarith

/-- The function `largePart c` vanishes near `0`. -/
theorem eventually_largePart_eq_zero {c : ℝ} (hc : 0 < c) : ∀ᶠ x in 𝓝 (0 : ℝ), largePart c x = 0 := by
  have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), |x| < c / 4 :=
    continuous_abs.continuousAt.eventually_lt continuousAt_const (by rw [abs_zero]; positivity)
  filter_upwards [h1] with x hx using largePart_eq_zero hc hx.le

end Kallenberg.Internal.Semimartingales
