/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
import Kallenberg.Internal.JumpProcess.Points

/-! # Auxiliary results: Change of variables for an integrated rate

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.DriftlessEquations`.

* `RateSubstitution.sub`: a change of variables for the integral against a rate `v` over an interval
  `(0, t]`, where the new variable is the cumulative integral of `v` from `0`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

namespace RateSubstitution

/-- The weighted mass of `(0, r]`. -/
private noncomputable def prefixMass (v : ℝ≥0 → ℝ≥0∞) (r : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioc 0 r, v s ∂lebesgueNNReal

/-- The cumulative rate, extended constantly after `t`. -/
private noncomputable def prefixClock (v : ℝ≥0 → ℝ≥0∞) (t r : ℝ≥0) : ℝ≥0 :=
  (prefixMass v (min r t)).toNNReal

/-- The weighted mass of `(0, r]` is nondecreasing in `r`. -/
private theorem monotone_prefixMass (v : ℝ≥0 → ℝ≥0∞) : Monotone (prefixMass v) := by
  intro a b hab
  exact lintegral_mono_set (Set.Ioc_subset_Ioc_right hab)

/-- On a prefix with finite weighted mass, the weighted mass is continuous. -/
private theorem continuousOn_prefixMass {v : ℝ≥0 → ℝ≥0∞} (hv : Measurable v) {t : ℝ≥0}
    (ht : prefixMass v t ≠ ∞) : ContinuousOn (prefixMass v) (Set.Icc 0 t) := by
  intro r _
  rw [ContinuousWithinAt]
  have h_ind : ∀ r' : ℝ≥0, (∫⁻ s, (Set.Ioc 0 r').indicator v s ∂lebesgueNNReal) = prefixMass v r' :=
    fun r' => lintegral_indicator measurableSet_Ioc v
  have hlim : Tendsto (fun r' : ℝ≥0 => ∫⁻ s, (Set.Ioc 0 r').indicator v s ∂lebesgueNNReal)
      (𝓝[Set.Icc 0 t] r) (𝓝 (∫⁻ s, (Set.Ioc 0 r).indicator v s ∂lebesgueNNReal)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence
      (μ := lebesgueNNReal) (l := 𝓝[Set.Icc 0 t] r)
      (F := fun r' s => (Set.Ioc 0 r').indicator v s)
      (f := fun s => (Set.Ioc 0 r).indicator v s)
      (bound := (Set.Ioc 0 t).indicator v) ?_ ?_ ?_ ?_
    · filter_upwards with r'
      exact hv.indicator measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with r' hr'
      filter_upwards with s
      by_cases hs : s ∈ Set.Ioc 0 r'
      · have hs' : s ∈ Set.Ioc 0 t := ⟨hs.1, hs.2.trans hr'.2⟩
        rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs']
      · rw [Set.indicator_of_notMem hs]
        exact zero_le
    · rw [lintegral_indicator measurableSet_Ioc v]
      exact ht
    · filter_upwards [show ∀ᵐ s ∂lebesgueNNReal, s ≠ r from by
        rw [ae_iff]
        simpa using Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton r] with s hs
      have hev : (fun _ : ℝ≥0 => (Set.Ioc 0 r).indicator v s) =ᶠ[𝓝[Set.Icc 0 t] r]
          (fun r' : ℝ≥0 => (Set.Ioc 0 r').indicator v s) := by
        by_cases hsr : s ∈ Set.Ioc 0 r
        · have hsr_lt : s < r := lt_of_le_of_ne hsr.2 hs
          filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hsr_lt)] with r' hr'
          rw [Set.indicator_of_mem (show s ∈ Set.Ioc 0 r' from ⟨hsr.1, hr'.le⟩),
            Set.indicator_of_mem hsr]
        · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with h0 | hs0
          · subst h0
            filter_upwards with r'
            rw [Set.indicator_of_notMem (by simp), Set.indicator_of_notMem (by simp)]
          · have hrs : r < s := by
              by_contra hle
              exact hsr ⟨hs0, le_of_not_gt hle⟩
            filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hrs)] with r' hr'
            have hr'' : r' < s := hr'
            rw [Set.indicator_of_notMem hsr,
              Set.indicator_of_notMem (show s ∉ Set.Ioc 0 r' from fun h => (not_le.mpr hr'') h.2)]
      exact (tendsto_const_nhds (x := (Set.Ioc 0 r).indicator v s)).congr' hev
  simpa only [h_ind] using hlim

/-- The cumulative rate, extended constantly after `t`, is continuous. -/
private theorem continuous_prefixClock {v : ℝ≥0 → ℝ≥0∞} (hv : Measurable v) {t : ℝ≥0}
    (ht : prefixMass v t ≠ ∞) : Continuous (prefixClock v t) := by
  refine ContinuousOn.comp_continuous ENNReal.continuousOn_toNNReal ?_ ?_
  · refine (continuousOn_prefixMass hv ht).comp_continuous ?_ ?_
    · fun_prop
    · intro r
      exact ⟨zero_le, min_le_right r t⟩
  · intro r
    exact ne_top_of_le_ne_top ht (monotone_prefixMass v (min_le_right r t))

/-- The cumulative rate, extended constantly after `t`, is nondecreasing on a finite prefix. -/
private theorem monotone_prefixClock {v : ℝ≥0 → ℝ≥0∞} (t : ℝ≥0)
    (ht : prefixMass v t ≠ ∞) : Monotone (prefixClock v t) := by
  intro a b hab
  have hmin : min a t ≤ min b t := min_le_min hab le_rfl
  have hle : prefixMass v (min a t) ≤ prefixMass v (min b t) := monotone_prefixMass v hmin
  have hfin : prefixMass v (min b t) ≠ ∞ :=
    ne_top_of_le_ne_top ht (monotone_prefixMass v (min_le_right b t))
  exact ENNReal.toNNReal_mono hfin hle

/-- The pushforward of the weighted restricted measure under the cumulative rate is the Lebesgue
measure on `(0, c t]`. -/
private theorem map_prefixClock_eq_restrict {v : ℝ≥0 → ℝ≥0∞} (hv : Measurable v) {t : ℝ≥0}
    (ht : prefixMass v t < ∞) :
    ((lebesgueNNReal.withDensity v).restrict (Set.Ioc 0 t)).map (prefixClock v t) =
      lebesgueNNReal.restrict (Set.Ioc 0 (prefixMass v t).toNNReal) := by
  have hFt : prefixMass v t ≠ ∞ := ne_of_lt ht
  have hρfin : (lebesgueNNReal.withDensity v) (Set.Ioc 0 t) ≠ ∞ := by
    rw [withDensity_apply v measurableSet_Ioc]
    exact hFt
  have hfin_restrict : IsFiniteMeasure ((lebesgueNNReal.withDensity v).restrict (Set.Ioc 0 t)) :=
    isFiniteMeasure_restrict.2 hρfin
  have hcg_cont : Continuous (prefixClock v t) := continuous_prefixClock hv hFt
  have hcg_meas : Measurable (prefixClock v t) := hcg_cont.measurable
  have hcg_mono : Monotone (prefixClock v t) := monotone_prefixClock t hFt
  have hfin_map : IsFiniteMeasure (((lebesgueNNReal.withDensity v).restrict (Set.Ioc 0 t)).map (prefixClock v t)) :=
    Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_Iic _ _ fun y => ?_
  have hL : (((lebesgueNNReal.withDensity v).restrict (Set.Ioc 0 t)).map (prefixClock v t)) (Set.Iic y) =
      (lebesgueNNReal.withDensity v) ((prefixClock v t) ⁻¹' Set.Iic y ∩ Set.Ioc 0 t) := by
    rw [Measure.map_apply hcg_meas measurableSet_Iic, Measure.restrict_apply' measurableSet_Ioc]
  rw [hL]
  by_cases hy : (prefixMass v t).toNNReal ≤ y
  · have hpre : (prefixClock v t) ⁻¹' Set.Iic y ∩ Set.Ioc 0 t = Set.Ioc 0 t := by
      refine Set.inter_eq_right.2 ?_
      intro r hr
      rw [Set.mem_preimage, Set.mem_Iic, prefixClock, min_eq_left hr.2]
      exact (ENNReal.toNNReal_mono hFt (monotone_prefixMass v hr.2)).trans hy
    have hR : lebesgueNNReal.restrict (Set.Ioc 0 (prefixMass v t).toNNReal) (Set.Iic y) =
        ((prefixMass v t).toNNReal : ℝ≥0∞) := by
      have hset_c : Set.Iic y ∩ Set.Ioc 0 (prefixMass v t).toNNReal = Set.Ioc 0 (prefixMass v t).toNNReal := by
        refine Set.inter_eq_right.2 ?_
        intro r hr
        exact hr.2.trans hy
      rw [Measure.restrict_apply' measurableSet_Ioc, hset_c, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      simp
    have hLval : (lebesgueNNReal.withDensity v) ((prefixClock v t) ⁻¹' Set.Iic y ∩ Set.Ioc 0 t) =
        ((prefixMass v t).toNNReal : ℝ≥0∞) := by
      rw [hpre, withDensity_apply v measurableSet_Ioc]
      exact (ENNReal.coe_toNNReal hFt).symm
    rw [hLval, hR]
  · have hy' : y < (prefixMass v t).toNNReal := not_le.mp hy
    let S : Set ℝ≥0 := {r : ℝ≥0 | prefixClock v t r ≤ y}
    have hS_le_t : ∀ r ∈ S, r ≤ t := by
      intro r hr
      by_contra hrt
      have hrt' : t < r := not_le.mp hrt
      have hval : prefixClock v t r = (prefixMass v t).toNNReal := by
        simp only [prefixClock, min_eq_right hrt'.le]
      change prefixClock v t r ≤ y at hr
      rw [hval] at hr
      exact hy hr
    have hSne : S.Nonempty := ⟨0, by simp [S, prefixClock, prefixMass]⟩
    have hSbdd : BddAbove S := ⟨t, hS_le_t⟩
    have hSclosed : IsClosed S := isClosed_le hcg_cont continuous_const
    let s₀ : ℝ≥0 := sSup S
    have hs₀S : s₀ ∈ S := hSclosed.csSup_mem hSne hSbdd
    have hs₀_le_t : s₀ ≤ t := csSup_le hSne hS_le_t
    have hs₀_lt_t : s₀ < t := by
      refine lt_of_le_of_ne hs₀_le_t fun h => ?_
      have hval : prefixClock v t s₀ = (prefixMass v t).toNNReal := by
        rw [prefixClock, h, min_self]
      change prefixClock v t s₀ ≤ y at hs₀S
      rw [hval] at hs₀S
      exact hy hs₀S
    have hs₀_eq : prefixClock v t s₀ = y := by
      refine le_antisymm hs₀S ?_
      by_contra hlt
      have hlt' : prefixClock v t s₀ < y := not_le.mp hlt
      have hmem : {r : ℝ≥0 | prefixClock v t r < y} ∈ 𝓝 s₀ :=
        (hcg_cont.tendsto s₀).eventually (isOpen_Iio.mem_nhds hlt')
      have hmem' : {r : ℝ≥0 | prefixClock v t r < y} ∩ Set.Iio t ∈ 𝓝 s₀ :=
        inter_mem hmem (isOpen_Iio.mem_nhds hs₀_lt_t)
      have hU : ({r : ℝ≥0 | prefixClock v t r < y} ∩ Set.Ioo s₀ t) ∈ 𝓝[>] s₀ := by
        have h1 : ({r : ℝ≥0 | prefixClock v t r < y} ∩ Set.Iio t) ∈ 𝓝[>] s₀ :=
          mem_nhdsWithin_of_mem_nhds hmem'
        have h2 : Set.Ioi s₀ ∈ 𝓝[>] s₀ := self_mem_nhdsWithin
        have h3 := inter_mem h1 h2
        convert h3 using 1
        ext r
        simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
        tauto
      have hneBot : NeBot (𝓝[>] s₀) := nhdsGT_neBot_of_exists_gt ⟨t, hs₀_lt_t⟩
      obtain ⟨r, hr⟩ := Filter.nonempty_of_mem hU
      have hrS : r ∈ S := hr.1.le
      have hrle : r ≤ s₀ := le_csSup hSbdd hrS
      exact (not_lt_of_ge hrle) hr.2.1
    have hpre : (prefixClock v t) ⁻¹' Set.Iic y = Set.Iic s₀ := by
      ext r
      rw [Set.mem_preimage, Set.mem_Iic]
      constructor
      · intro hr
        by_contra hgt
        have hrgt : s₀ < r := not_le.mp hgt
        have hge : y ≤ prefixClock v t r := hs₀_eq ▸ hcg_mono hrgt.le
        have heq : prefixClock v t r = y := le_antisymm hr hge
        exact (not_le_of_gt hrgt) (le_csSup hSbdd (show r ∈ S from heq.le))
      · intro hr
        exact (hcg_mono hr).trans_eq hs₀_eq
    have hset : (prefixClock v t) ⁻¹' Set.Iic y ∩ Set.Ioc 0 t = Set.Ioc 0 s₀ := by
      rw [hpre]
      ext r
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      constructor
      · rintro ⟨hr1, hr2, _⟩
        exact ⟨hr2, hr1⟩
      · rintro ⟨hr2, hr1⟩
        exact ⟨hr1, hr2, hr1.trans hs₀_le_t⟩
    have hLval : (lebesgueNNReal.withDensity v) ((prefixClock v t) ⁻¹' Set.Iic y ∩ Set.Ioc 0 t) =
        (y : ℝ≥0∞) := by
      rw [hset, withDensity_apply v measurableSet_Ioc]
      change prefixMass v s₀ = (y : ℝ≥0∞)
      have hcg_c : prefixClock v t s₀ = (prefixMass v s₀).toNNReal := by
        simp only [prefixClock, min_eq_left hs₀_le_t]
      have hfin : prefixMass v s₀ ≠ ∞ :=
        ne_top_of_le_ne_top hFt (monotone_prefixMass v hs₀_le_t)
      have hcoe : prefixMass v s₀ = ((prefixMass v s₀).toNNReal : ℝ≥0∞) :=
        (ENNReal.coe_toNNReal hfin).symm
      rw [hcoe, ← hcg_c, hs₀_eq]
    have hR : lebesgueNNReal.restrict (Set.Ioc 0 (prefixMass v t).toNNReal) (Set.Iic y) =
        (y : ℝ≥0∞) := by
      rw [Measure.restrict_apply' measurableSet_Ioc]
      have hset2 : Set.Iic y ∩ Set.Ioc 0 (prefixMass v t).toNNReal = Set.Ioc 0 y := by
        ext r
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
        constructor
        · rintro ⟨hr1, hr2, _⟩
          exact ⟨hr2, hr1⟩
        · rintro ⟨hr2, hr1⟩
          exact ⟨hr1, hr2, hr1.trans hy'.le⟩
      rw [hset2, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      simp
    rw [hLval, hR]

/-- Change of variables for an integrated rate: for a measurable rate `v` with finite integral on
`(0, t]`, the pushforward of `v s ds` by the cumulative rate `s ↦ ∫⁻ r in (0, s], v r` is Lebesgue
measure on `(0, ∫⁻ r in (0, t], v r]`. -/
theorem sub (v : ℝ≥0 → ℝ≥0∞) (hv : Measurable v) (t : ℝ≥0)
    (ht : (∫⁻ s in Set.Ioc 0 t, v s ∂lebesgueNNReal) < ∞)
    (f : ℝ≥0 → ℝ≥0∞) (hf : Measurable f) :
    let c := fun r ↦ (∫⁻ s in Set.Ioc 0 r, v s ∂lebesgueNNReal).toNNReal
    (∫⁻ s in Set.Ioc 0 t, f (c s) * v s ∂lebesgueNNReal) =
      ∫⁻ u in Set.Ioc 0 (c t), f u ∂lebesgueNNReal := by
  change (∫⁻ s in Set.Ioc 0 t, f ((prefixMass v s).toNNReal) * v s ∂lebesgueNNReal) =
      ∫⁻ u in Set.Ioc 0 ((prefixMass v t).toNNReal), f u ∂lebesgueNNReal
  have hFt : prefixMass v t ≠ ∞ := ne_of_lt ht
  have hcg_meas : Measurable (prefixClock v t) := (continuous_prefixClock hv hFt).measurable
  have hμeq := map_prefixClock_eq_restrict hv ht
  have hcg_eq : ∀ r ∈ Set.Ioc 0 t, prefixClock v t r = (prefixMass v r).toNNReal := by
    intro r hr
    simp only [prefixClock, min_eq_left hr.2]
  have hf_cg : Measurable (fun s => f (prefixClock v t s)) := hf.comp hcg_meas
  calc
    ∫⁻ s in Set.Ioc 0 t, f ((prefixMass v s).toNNReal) * v s ∂lebesgueNNReal
        = ∫⁻ s in Set.Ioc 0 t, f (prefixClock v t s) * v s ∂lebesgueNNReal := by
          refine setLIntegral_congr_fun measurableSet_Ioc ?_
          intro s hs
          dsimp only
          rw [hcg_eq s hs]
    _ = ∫⁻ s in Set.Ioc 0 t, v s * f (prefixClock v t s) ∂lebesgueNNReal := by
          refine setLIntegral_congr_fun measurableSet_Ioc ?_
          intro s _
          dsimp only
          rw [mul_comm]
    _ = ∫⁻ s in Set.Ioc 0 t, f (prefixClock v t s) ∂(lebesgueNNReal.withDensity v) := by
          rw [setLIntegral_withDensity_eq_setLIntegral_mul lebesgueNNReal hv hf_cg measurableSet_Ioc]
          rfl
    _ = ∫⁻ u, f u ∂((lebesgueNNReal.withDensity v).restrict (Set.Ioc 0 t)).map (prefixClock v t) := by
          rw [lintegral_map hf hcg_meas]
    _ = ∫⁻ u, f u ∂(lebesgueNNReal.restrict (Set.Ioc 0 ((prefixMass v t).toNNReal))) := by
          rw [hμeq]
    _ = ∫⁻ u in Set.Ioc 0 ((prefixMass v t).toNNReal), f u ∂lebesgueNNReal := rfl

end RateSubstitution

end Kallenberg.Internal.OneDimensionalDiffusions
