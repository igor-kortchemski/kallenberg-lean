/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral

/-! # Elementary inequalities for norms and powers

Inequalities between squares in `ℝ≥0∞`, and `L^p` seminorms of real functions as integrals of
powers. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- In `[0, ∞]`, the square of a sum is at most `4` times the sum of the squares. -/
theorem add_sq_le_four_mul (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2) := by
  have h1 : x + y ≤ 2 * max x y := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have h2 : max x y ^ 2 ≤ x ^ 2 + y ^ 2 := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]
      exact le_add_self
    · rw [max_eq_left h]
      exact le_self_add
  calc (x + y) ^ 2 ≤ (2 * max x y) ^ 2 := pow_le_pow_left' h1 2
    _ = 4 * max x y ^ 2 := by
      rw [mul_pow]
      norm_num
    _ ≤ 4 * (x ^ 2 + y ^ 2) := mul_le_mul_right h2 4

/-- The square of the extended norm of a real number. -/
theorem enorm_sq_eq_ofReal_sq (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]

/-- A sum of squares of extended norms is the image of the sum of the squares, if this sum
converges. -/
theorem tsum_enorm_sq_eq_ofReal_tsum {ι : Type*} {f : ι → ℝ} (hf : Summable fun i ↦ f i ^ 2) :
    ∑' i, ‖f i‖ₑ ^ 2 = ENNReal.ofReal (∑' i, f i ^ 2) := by
  simp only [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ sq_nonneg (f i)) hf, enorm_sq_eq_ofReal_sq]

/-- The squares of a real family are summable if the sum of the squares of the extended norms is
finite. -/
theorem summable_sq_of_tsum_enorm_sq_ne_top {ι : Type*} {f : ι → ℝ} (h : ∑' i, ‖f i‖ₑ ^ 2 ≠ ∞) :
    Summable fun i ↦ f i ^ 2 :=
  (ENNReal.summable_toReal h).congr fun i ↦ by rw [enorm_sq_eq_ofReal_sq, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- The square of `|x - y|` is at most `2 |x - z|² + 2 |y - z|²`. -/
theorem enorm_sub_sq_le (x y z : ℝ) : ‖x - y‖ₑ ^ 2 ≤ 2 * ‖x - z‖ₑ ^ 2 + 2 * ‖y - z‖ₑ ^ 2 := by
  simp only [enorm_sq_eq_ofReal_sq]
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (x - z + (y - z))])

/-- The supremum of a family of nonnegative extended reals raised to the power `1 / 2` is the
power `1 / 2` of the supremum. -/
theorem iSup_iSup_rpow_half {α : Type*} {P : α → Prop} (g : α → ℝ≥0∞) :
    (⨆ a, ⨆ (_ : P a), g a ^ (1 / 2 : ℝ)) = (⨆ a, ⨆ (_ : P a), g a) ^ (1 / 2 : ℝ) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun a => iSup_le fun ha => ?_
    exact ENNReal.rpow_le_rpow (le_iSup_of_le a (le_iSup_of_le ha le_rfl)) (by norm_num)
  · let B : ℝ≥0∞ := ⨆ a, ⨆ (_ : P a), g a ^ (1 / 2 : ℝ)
    have hBr : (⨆ a, ⨆ (_ : P a), g a) ≤ B ^ (2 : ℝ) := by
      refine iSup_le fun a => iSup_le fun ha => ?_
      have hle : g a ^ (1 / 2 : ℝ) ≤ B := le_iSup_of_le a (le_iSup_of_le ha le_rfl)
      calc
        g a = (g a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_mul]
          have hexp : (1 / 2 : ℝ) * 2 = 1 := by norm_num
          rw [hexp, ENNReal.rpow_one]
        _ ≤ B ^ (2 : ℝ) := ENNReal.rpow_le_rpow hle (by norm_num)
    have hsq : ((⨆ a, ⨆ (_ : P a), g a) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ≤ B ^ (2 : ℝ) := by
      rw [← ENNReal.rpow_mul]
      have hexp : (1 / 2 : ℝ) * 2 = 1 := by norm_num
      rw [hexp, ENNReal.rpow_one]
      exact hBr
    exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1 hsq

/-- The `L^p` seminorm of a real function, for a real `p > 0`, as a root of an integral. -/
theorem eLpNorm_ofReal_eq_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ = (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) := by
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (le_of_lt hp)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top hf, htoReal]

/-- A bound of the `L^p` seminorm gives a bound of the integral of the `p`-th power. -/
theorem lintegral_rpow_le_of_eLpNorm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {δ : ℝ≥0∞}
    (hδ : eLpNorm f (ENNReal.ofReal p) μ ≤ δ) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≤ δ ^ p := by
  have hEq := eLpNorm_ofReal_eq_lintegral hp hf
  have hpow : (eLpNorm f (ENNReal.ofReal p) μ) ^ p =
      ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
    rw [hEq, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (ne_of_gt hp), ENNReal.rpow_one]
  rw [← hpow]
  exact ENNReal.rpow_le_rpow hδ (le_of_lt hp)

/-- The square root of a real number, sent to `[0, ∞]`, is the power `1 / 2`. -/
theorem ofReal_sqrt_eq_rpow_half (x : ℝ) : ENNReal.ofReal √x = ENNReal.ofReal x ^ (1 / 2 : ℝ) := by
  rcases le_total 0 x with h | h
  · rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg h (by norm_num)]
  · rw [Real.sqrt_eq_zero_of_nonpos h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num)]

/-- In `[0, ∞]`, the square root of `x` is at most `y` if and only if `x` is at most the square of
`y`. -/
theorem rpow_half_le_iff {x y : ℝ≥0∞} : x ^ (1 / 2 : ℝ) ≤ y ↔ x ≤ y ^ (2 : ℝ) := by
  rw [← ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num), ← ENNReal.rpow_mul]
  norm_num

/-- The square of the `L²` norm is the integral of the square. -/
theorem eLpNorm_two_sq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {E : Type*} [TopologicalSpace E] [ContinuousENorm E] {f : Ω → E}
    (hf : AEStronglyMeasurable f P) : eLpNorm f 2 P ^ 2 = ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P := by
  have he := eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := P) (f := f) (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hf
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at he
  rw [← ENNReal.rpow_natCast (eLpNorm f 2 P) 2, he, ← ENNReal.rpow_mul]
  rw [show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  simp only [ENNReal.rpow_two]

/-- The square of the `L²` norm of a function with values in `[0, ∞]` is the integral of the square.
-/
theorem eLpNorm_two_sq_of_ennreal {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) :
    eLpNorm f 2 P ^ 2 = ∫⁻ ω, f ω ^ 2 ∂P := by
  simpa only [enorm_eq_self] using eLpNorm_two_sq hf.aestronglyMeasurable

/-- The square of a series is bounded by a weighted series of squares. -/
theorem sq_tsum_le_tsum_four_pow_mul_sq (T : ℕ → ℝ≥0∞) : (∑' k, T k) ^ 2 ≤ ∑' k, 4 ^ (k + 1) * T k ^ 2 := by
  have h1 (n : ℕ) : ∀ T : ℕ → ℝ≥0∞, (∑ k ∈ Finset.range n, T k) ^ 2 ≤ ∑ k ∈ Finset.range n, 4 ^ (k + 1) * T k ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro T
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      refine (add_sq_le_four_mul _ _).trans ?_
      rw [mul_add, zero_add, pow_one]
      refine add_le_add ((mul_le_mul_right (ih fun k ↦ T (k + 1)) 4).trans_eq ?_) le_rfl
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, ← pow_succ']
  exact le_of_tendsto' (((ENNReal.continuous_pow 2).tendsto _).comp (ENNReal.tendsto_nat_tsum T)) fun n ↦
    (h1 n T).trans (ENNReal.sum_le_tsum _)

end Kallenberg.Internal.Semimartingales
