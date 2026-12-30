/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Kallenberg.Internal.ErgodicTheory.ExtendedIntegralChecks

/-! # The function `x ↦ x (log₊ x)^r` on `[0, ∞]`

Monotonicity, measurability and comparison of the functions `ENNReal.mulLogPow r`, for `r ≥ 0`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-- For `r ≥ 0`, the function `x ↦ x (log₊ x)^r` is monotone on `[0, ∞]`. -/
theorem mulLogPow_mono {r : ℝ} (hr : 0 ≤ r) : Monotone (ENNReal.mulLogPow r) := by
  intro x y hxy
  exact mul_le_mul' hxy
    (ENNReal.rpow_le_rpow (EReal.toENNReal_le_toENNReal (ENNReal.log_monotone hxy)) hr)

/-- For `r ≥ 0`, `x (log₊ x)^r` equals `∞` at `∞`. -/
theorem mulLogPow_top {r : ℝ} (hr : 0 ≤ r) : ENNReal.mulLogPow r ⊤ = ⊤ := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · rw [ENNReal.mulLogPow, ENNReal.rpow_zero, mul_one]
  · simp [ENNReal.mulLogPow, hrpos]

/-- On nonnegative real arguments, `x (log₊ x)^r` is the real expression `x (log₊ x)^r`. -/
theorem mulLogPow_ofReal {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) :
    ENNReal.mulLogPow r (ENNReal.ofReal a) = ENNReal.ofReal (a * Real.posLog a ^ r) := by
  have h := (mulLogPow_ofReal_abs_and_mulLogPow_zero).1 r a hr
  simpa [abs_of_nonneg ha] using h

/-- For `r = 0`, the function `x (log₊ x)^r` is `x`. -/
theorem mulLogPow_zero (x : ℝ≥0∞) : ENNReal.mulLogPow 0 x = x := by
  rw [ENNReal.mulLogPow, ENNReal.rpow_zero, mul_one]

/-- The function `x ↦ x (log₊ x)^r` is measurable on `[0, ∞]`. -/
theorem measurable_mulLogPow (r : ℝ) : Measurable (ENNReal.mulLogPow r) :=
  measurable_id.mul ((EReal.continuous_toENNReal.measurable.comp ENNReal.measurable_log).pow_const r)

/-- For `0 ≤ a ≤ b`, the function `x (log₊ x)^a` is at most `e + x (log₊ x)^b` on `[0, ∞]`. -/
theorem mulLogPow_le_exp_add_mulLogPow {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (x : ℝ≥0∞) :
    ENNReal.mulLogPow a x ≤ ENNReal.ofReal (Real.exp 1) + ENNReal.mulLogPow b x := by
  have he : (ENNReal.log (ENNReal.ofReal (Real.exp 1))).toENNReal = 1 := by
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos 1), Real.log_exp, EReal.toENNReal_of_ne_top (EReal.coe_ne_top 1), EReal.toReal_coe,
      ENNReal.ofReal_one]
  rcases le_total x (ENNReal.ofReal (Real.exp 1)) with hx | hx
  · have h1 : (ENNReal.log x).toENNReal ≤ 1 := he ▸ EReal.toENNReal_le_toENNReal (ENNReal.log_monotone hx)
    exact ((mul_le_of_le_one_right zero_le (ENNReal.rpow_le_one h1 ha)).trans hx).trans le_self_add
  · have h1 : 1 ≤ (ENNReal.log x).toENNReal := he ▸ EReal.toENNReal_le_toENNReal (ENNReal.log_monotone hx)
    exact (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow_of_exponent_le h1 hab)).trans le_add_self

/-- For a finite measure, the class `L log^b L` is contained in `L log^a L` if `0 ≤ a ≤ b`. -/
theorem lintegral_mulLogPow_lt_top_of_le {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ] {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) {g : S → ℝ≥0∞} (hg : ∫⁻ s, ENNReal.mulLogPow b (g s) ∂μ < ∞) : ∫⁻ s, ENNReal.mulLogPow a (g s) ∂μ < ∞ := by
  refine (lintegral_mono fun s ↦ mulLogPow_le_exp_add_mulLogPow ha hab (g s)).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_const]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _), hg⟩

end Kallenberg.Internal.ErgodicTheory
