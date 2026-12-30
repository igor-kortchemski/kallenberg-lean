/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomWalk.Recurrence
public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding

/-! # Counting functions of renewal processes

A counting function of a real sequence `x` is a function `M` with `n < M t ↔ x n ≤ t`. The lemmas
give its limit and its equivalent at infinity, and two elementary facts on renewal processes. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

/-- A probability law with mean `1` is not the unit mass at `0`. -/
lemma measure_singleton_zero_lt_one_of_integral_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmean : ∫ x, x ∂μ = 1) : μ {0} < 1 := by
  refine lt_of_le_of_ne prob_le_one fun h ↦ ?_
  have h0 : ∀ᵐ x ∂μ, x = 0 := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff (measurableSet_singleton 0)).2 h
  rw [integral_congr_ae h0, integral_zero] at hmean
  exact zero_ne_one hmean

/-- The renewal counting process takes integer values. -/
lemma exists_nat_renewalCountingProcess_eq {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ∃ n : ℕ, renewalCountingProcess X t ω = n := by
  rw [renewalCountingProcess, Measure.real_def, Kallenberg.occupationMeasure_apply X ω measurableSet_Iic]
  generalize ({n : ℕ | X n ω ∈ Set.Iic (t : ℝ)}.encard) = N
  induction N using ENat.recTopCoe with
  | top => exact ⟨0, by simp⟩
  | coe n => exact ⟨n, by simp⟩

/-- A counting function, with `n < M t ↔ x n ≤ t`, tends to infinity. -/
lemma tendsto_atTop_of_forall_lt_iff_le {x : ℕ → ℝ} {M : ℝ≥0 → ℕ}
    (hM : ∀ (n : ℕ) (t : ℝ≥0), n < M t ↔ x n ≤ (t : ℝ)) : Tendsto M atTop atTop := by
  refine tendsto_atTop.2 fun n ↦ ?_
  filter_upwards [eventually_ge_atTop (Real.toNNReal (x n))] with t ht
  exact ((hM n t).2 ((Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 ht))).le

/-- If `x n / n → 1`, then the counting function `M` of `x` satisfies `M t / t → 1`. -/
lemma tendsto_natCast_div_of_forall_lt_iff_le {x : ℕ → ℝ} {M : ℝ≥0 → ℕ}
    (hM : ∀ (n : ℕ) (t : ℝ≥0), n < M t ↔ x n ≤ (t : ℝ))
    (hx : Tendsto (fun n : ℕ ↦ x n / n) atTop (𝓝 1)) :
    Tendsto (fun t : ℝ≥0 ↦ (M t : ℝ) / (t : ℝ)) atTop (𝓝 1) := by
  have hMtop : Tendsto M atTop atTop := tendsto_atTop_of_forall_lt_iff_le hM
  have h1 : Tendsto (fun t ↦ x (M t) / (M t : ℝ)) atTop (𝓝 1) := hx.comp hMtop
  have hx' : Tendsto (fun n : ℕ ↦ x (n - 1) / n) atTop (𝓝 1) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have h := hx.mul (tendsto_natCast_div_add_atTop (1 : ℝ))
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [Nat.add_sub_cancel, div_mul_div_cancel₀ hn0, Nat.cast_add, Nat.cast_one]
  have h2 : Tendsto (fun t ↦ x (M t - 1) / (M t : ℝ)) atTop (𝓝 1) := hx'.comp hMtop
  have h3 : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ) / (M t : ℝ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 ?_ (.of_forall fun t ↦ ?_)
    · filter_upwards [hMtop.eventually_gt_atTop 0] with t ht
      exact div_le_div_of_nonneg_right ((hM (M t - 1) t).1 (by omega)) (Nat.cast_nonneg _)
    · have hlt : (t : ℝ) < x (M t) := not_le.1 fun h ↦ lt_irrefl _ ((hM _ _).2 h)
      exact div_le_div_of_nonneg_right hlt.le (Nat.cast_nonneg _)
  simpa using h3.inv₀ one_ne_zero

/-- If `M t / t → 1` for an integer-valued function `M`, then `(M t - 1) / t → 1`, with the
truncated subtraction. -/
lemma tendsto_natCast_sub_one_div {M : ℝ≥0 → ℕ}
    (hM : Tendsto (fun t : ℝ≥0 ↦ (M t : ℝ) / (t : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun t : ℝ≥0 ↦ ((M t - 1 : ℕ) : ℝ) / (t : ℝ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  have h := hM.sub hinv
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hM.eventually (lt_mem_nhds one_pos)] with t ht
  have hpos : 1 ≤ M t := by
    rcases Nat.eq_zero_or_pos (M t) with h0 | h0
    · simp [h0] at ht
    · exact h0
  rw [Nat.cast_sub hpos, Nat.cast_one, sub_div, one_div]

end Kallenberg.Internal.FunctionalConvergence
