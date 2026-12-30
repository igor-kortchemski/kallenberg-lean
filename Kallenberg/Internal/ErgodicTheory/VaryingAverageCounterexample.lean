/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.Definitions
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Auxiliary results

[kallenberg2021], 25.8 (ii): a counterexample without a bound on each column.

Lemmas for the proofs of the statements of
`Kallenberg.ErgodicTheory.DominatedErgodicCounterexample`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-- [kallenberg2021], Corollary 25.8 (ii): without a bound on `‖f_{m,k}‖_p` for fixed `k` the
averages need not converge, even if all the hypotheses of part (i) are kept and every function
`f_{m,k}` is in `L²`. On `(0, 1)` with Lebesgue measure, take `T` and `ξ` equal to the identity,
`f = 0`, `f_{m,0} = m² 1_{(0, m⁻³)}` for `m ≥ 1`, and `f_{m,k} = 0` if `k ≥ 1` or `m = 0`. These
functions are bounded. Their supremum is at most `x^{-2/3}`, and `f_{m,k} → 0` almost everywhere and
in `L²` as `m, k → ∞`, but the average has norm `√m / n` in `L²`, which is `1` for `m = n²`. Without
the condition that every `f_{m,k}` is in `L²`, the constant first column `x^{-1/2}` would do. For
the statement with this bound see
`Kallenberg.tendsto_eLpNorm_inv_mul_sum_varying_sub_condExp_invariants`. -/
theorem exists_tendsto_eLpNorm_not_tendsto_eLpNorm_average :
    ∃ F : ℕ → ℕ → ℝ → ℝ, (∀ m k, Measurable (F m k)) ∧
      (∀ m k, MemLp (F m k) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) ∧
      (∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1), Tendsto (fun q : ℕ × ℕ ↦ F q.1 q.2 x) (atTop ×ˢ atTop) (𝓝 0)) ∧
      (∫⁻ x in Set.Ioo (0 : ℝ) 1, (⨆ (m : ℕ) (k : ℕ), ‖F m k x‖ₑ)) < ∞ ∧
      Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (F q.1 q.2) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) (atTop ×ˢ atTop) (𝓝 0) ∧
      ¬ Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (fun x ↦ (q.2 : ℝ)⁻¹ * ∑ k ∈ Finset.range q.2, F q.1 k (id^[k] x)) 2
        (volume.restrict (Set.Ioo (0 : ℝ) 1))) (atTop ×ˢ atTop) (𝓝 0) := by
  classical
  let F : ℕ → ℕ → ℝ → ℝ := fun m k =>
    if k = 0 then
      (Set.Ioo (0 : ℝ) (1 / (m : ℝ) ^ 3)).indicator (fun _ => (m : ℝ) ^ 2)
    else fun _ => 0
  have hFm : ∀ m k, Measurable (F m k) := by
    intro m k
    by_cases hk : k = 0
    · dsimp only [F]
      rw [ite_eq_left hk]
      exact measurable_const.indicator measurableSet_Ioo
    · dsimp only [F]
      rw [ite_eq_right hk]
      exact measurable_const
  have hFmem : ∀ m k, MemLp (F m k) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro m k
    refine MemLp.of_bound (hFm m k).aestronglyMeasurable ((m : ℝ) ^ 2) ?_
    filter_upwards with x
    by_cases hk : k = 0
    · dsimp only [F]
      rw [ite_eq_left hk]
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) (1 / (m : ℝ) ^ 3)
      · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)]
      · rw [Set.indicator_of_notMem hx]
        simp
    · dsimp only [F]
      rw [ite_eq_right hk]
      simp
  have hFlim : ∀ x : ℝ, Tendsto (fun q : ℕ × ℕ ↦ F q.1 q.2 x) (atTop ×ˢ atTop) (𝓝 0) := by
    intro x
    have hev : ∀ᶠ q : ℕ × ℕ in atTop ×ˢ atTop, F q.1 q.2 x = 0 := by
      filter_upwards [Filter.Eventually.prod_inr (eventually_ge_atTop 1) atTop] with q hq
      have hq0 : q.2 ≠ 0 := by omega
      dsimp only [F]
      rw [ite_eq_right hq0]
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [hev] with q hq
    exact hq.symm
  have hEnv : (∫⁻ x in Set.Ioo (0 : ℝ) 1, (⨆ (m : ℕ) (k : ℕ), ‖F m k x‖ₑ)) < ∞ := by
    have hpoint : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        (⨆ (m : ℕ) (k : ℕ), ‖F m k x‖ₑ) ≤ ENNReal.ofReal (x ^ (-(2 : ℝ) / 3)) := by
      intro x hx
      refine iSup₂_le fun m k => ?_
      by_cases hk : k = 0
      · dsimp only [F]
        rw [ite_eq_left hk]
        by_cases hxm : x ∈ Set.Ioo (0 : ℝ) (1 / (m : ℝ) ^ 3)
        · rw [Set.indicator_of_mem hxm, Real.enorm_eq_ofReal (sq_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          by_cases hm0 : m = 0
          · subst m
            simpa using Real.rpow_nonneg hx.1.le (-(2 : ℝ) / 3)
          · have hmpos : (0 : ℝ) < (m : ℝ) := by
              exact_mod_cast Nat.pos_of_ne_zero hm0
            have hm3pos : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
            have hxlt : x < 1 / (m : ℝ) ^ 3 := hxm.2
            have hprod : x * (m : ℝ) ^ 3 < 1 := by
              rwa [lt_div_iff₀ hm3pos] at hxlt
            have hm3le : (m : ℝ) ^ 3 ≤ x⁻¹ := by
              rw [mul_comm] at hprod
              rw [← one_div, le_div_iff₀ hx.1]
              linarith
            have hpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 3) hm3le
              (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 3)
            have hleft_pow : ((m : ℝ) ^ 3) ^ ((2 : ℝ) / 3) = (m : ℝ) ^ 2 := by
              rw [← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_mul hmpos.le]
              norm_num [Real.rpow_two]
            have hright : (x⁻¹) ^ ((2 : ℝ) / 3) = x ^ (-(2 : ℝ) / 3) := by
              rw [← Real.rpow_neg_one x, ← Real.rpow_mul hx.1.le]
              congr 1
              norm_num
            simpa [hleft_pow, hright] using hpow
        · rw [Set.indicator_of_notMem hxm]
          simp
      · dsimp only [F]
        rw [ite_eq_right hk]
        simp
    have hint : Integrable (fun x : ℝ => x ^ (-(2 : ℝ) / 3))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by norm_num)
    exact lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo hpoint) hint.lintegral_lt_top
  have hLpLim : Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (F q.1 q.2) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1))) (atTop ×ˢ atTop) (𝓝 0) := by
    have htail : ∀ᶠ q : ℕ × ℕ in atTop ×ˢ atTop, q.2 ≠ 0 := by
      filter_upwards [Filter.Eventually.prod_inr (eventually_ge_atTop 1) atTop] with q hq
      omega
    have hev : ∀ᶠ q : ℕ × ℕ in atTop ×ˢ atTop,
        eLpNorm (F q.1 q.2) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) = 0 := by
      filter_upwards [htail] with q hq
      have hzero : F q.1 q.2 = 0 := by
        funext x
        dsimp only [F]
        rw [ite_eq_right hq]
        rfl
      rw [hzero]
      exact eLpNorm_zero
    refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr' ?_
    filter_upwards [hev] with q hq
    exact hq.symm
  refine ⟨F, hFm, hFmem, Eventually.of_forall hFlim, hEnv, hLpLim, ?_⟩
  intro hAvgLim
  have hcomp : Tendsto (fun n : ℕ ↦ (n ^ 2, n)) atTop (atTop ×ˢ atTop) :=
    (tendsto_pow_atTop (n := 2) (by norm_num)).prodMk tendsto_id
  have hAvgComp : Tendsto (fun n : ℕ ↦ eLpNorm (fun x ↦ (n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, F (n ^ 2) k (id^[k] x)) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using hAvgLim.comp hcomp
  have hev : ∀ᶠ n : ℕ in atTop,
      eLpNorm (fun x : ℝ ↦ (n : ℝ)⁻¹ *
        ∑ k ∈ Finset.range n, F (n ^ 2) k (id^[k] x)) 2
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) = 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : 0 < n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
    have hsum : ∀ x : ℝ, ∑ k ∈ Finset.range n, F (n ^ 2) k (id^[k] x) = F (n ^ 2) 0 x := by
      intro x
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0
        simp [F, hk0]
      · intro h0
        exact absurd (Finset.mem_range.mpr hn0) h0
    let s : Set ℝ := Set.Ioo (0 : ℝ) (1 / (((n ^ 2 : ℕ) : ℝ) ^ 3))
    let c : ℝ := (n : ℝ)⁻¹ * (((n ^ 2 : ℕ) : ℝ) ^ 2)
    have havg : (fun x : ℝ ↦ (n : ℝ)⁻¹ *
        ∑ k ∈ Finset.range n, F (n ^ 2) k (id^[k] x)) = s.indicator (fun _ => c) := by
      funext x
      rw [hsum x]
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) (1 / (((n ^ 2 : ℕ) : ℝ) ^ 3))
      · have hxs : x ∈ s := hx
        dsimp only [F]
        rw [ite_eq_left rfl, Set.indicator_of_mem hx, Set.indicator_of_mem hxs]
      · have hxs : x ∉ s := hx
        dsimp only [F]
        rw [ite_eq_left rfl, Set.indicator_of_notMem hx, Set.indicator_of_notMem hxs]
        simp
    rw [havg]
    have hmeas_s : MeasurableSet s := by
      dsimp [s]
      exact measurableSet_Ioo
    rw [eLpNorm_indicator_const hmeas_s.nullMeasurableSet (by norm_num) (by norm_num)]
    have hc_nonneg : 0 ≤ c := by
      dsimp [c]
      exact mul_nonneg (inv_nonneg.mpr hnpos.le) (sq_nonneg _)
    have hc_enorm : ‖c‖ₑ = ENNReal.ofReal c := Real.enorm_eq_ofReal hc_nonneg
    have hbase : (1 : ℝ) ≤ (((n ^ 2 : ℕ) : ℝ) ^ 3) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast
      exact one_le_pow₀ (n := 3) (one_le_pow₀ (n := 2) hn1)
    have hbase_pos : (0 : ℝ) < (((n ^ 2 : ℕ) : ℝ) ^ 3) := lt_of_lt_of_le zero_lt_one hbase
    have hsubset : s ⊆ Set.Ioo (0 : ℝ) 1 := by
      intro x hx
      dsimp only [s] at hx
      refine ⟨hx.1, ?_⟩
      have hxle : 1 / (((n ^ 2 : ℕ) : ℝ) ^ 3) ≤ 1 := by
        rw [div_le_one hbase_pos]
        exact hbase
      exact lt_of_lt_of_le hx.2 hxle
    have hμs : (volume.restrict (Set.Ioo (0 : ℝ) 1)) s =
        ENNReal.ofReal (1 / (((n ^ 2 : ℕ) : ℝ) ^ 3)) := by
      rw [Measure.restrict_apply hmeas_s, Set.inter_eq_left.mpr hsubset]
      dsimp only [s]
      rw [Real.volume_Ioo]
      simp
    rw [hμs, hc_enorm]
    let b : ℝ := 1 / (n : ℝ) ^ 3
    have hb_nonneg : 0 ≤ b := by
      dsimp [b]
      rw [one_div]
      exact inv_nonneg.mpr (pow_nonneg hnpos.le 3)
    have ha_eq : 1 / (((n ^ 2 : ℕ) : ℝ) ^ 3) = b ^ 2 := by
      dsimp [b]
      push_cast
      field_simp [hnpos.ne']
    have hμs_pow : ENNReal.ofReal (1 / (((n ^ 2 : ℕ) : ℝ) ^ 3)) =
        (ENNReal.ofReal b) ^ 2 := by
      rw [ha_eq, ENNReal.ofReal_pow hb_nonneg]
    rw [hμs_pow]
    have hexp : 1 / (2 : ℝ≥0∞).toReal = ((2 : ℕ)⁻¹ : ℝ) := by
      simp only [ENNReal.toReal_ofNat, one_div]
      norm_num
    rw [hexp, ENNReal.pow_rpow_inv_natCast (by norm_num : (2 : ℕ) ≠ 0)]
    rw [← ENNReal.ofReal_mul hc_nonneg]
    have hcb : c * b = 1 := by
      dsimp [c, b]
      push_cast
      field_simp [hnpos.ne']
    rw [hcb, ENNReal.ofReal_one]
  have hConst : Tendsto (fun n : ℕ ↦ eLpNorm (fun x ↦ (n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, F (n ^ 2) k (id^[k] x)) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1))) atTop (𝓝 1) := by
    refine (tendsto_const_nhds (x := (1 : ℝ≥0∞))).congr' ?_
    filter_upwards [hev] with n hn
    exact hn.symm
  have hzero : (0 : ℝ≥0∞) = 1 := tendsto_nhds_unique hAvgComp hConst
  exact zero_ne_one hzero

end Kallenberg.Internal.ErgodicTheory
