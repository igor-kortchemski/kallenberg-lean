/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.EdgeBehavior
public import Kallenberg.Internal.OneDimensionalDiffusions.EntranceTail
public import Kallenberg.Internal.OneDimensionalDiffusions.ExitOccupation
import Kallenberg.Internal.OneDimensionalDiffusions.IntervalEnds
import Kallenberg.Internal.OneDimensionalDiffusions.NoHolding
import Kallenberg.Internal.OneDimensionalDiffusions.TraceContinuity
import Kallenberg.Internal.OneDimensionalDiffusions.NaturalClock
import Kallenberg.Internal.OneDimensionalDiffusions.SpeedSupport
import Kallenberg.Internal.OneDimensionalDiffusions.ClockGrowth
import Kallenberg.Internal.Feller.MeanEscapeTime
import Kallenberg.Internal.LocalTime.BrownianOccupationDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Auxiliary results: Right endpoint moments

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.BoundaryTests`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {ν : Measure ℝ}

namespace RightTests

/-- The right endpoint of `I` given by `IntervalEnds.ends` is the least upper bound of the image of
`I`. -/
private lemma right_endpoint_data (hP : IsRegularDiffusion I P) {b : EReal}
    (hb : IsLUB ((↑) '' I : Set EReal) b) :
    ∃ a : EReal, a < b ∧
      closure ((↑) '' I : Set EReal) = Set.Icc a b ∧
      ((↑) '' interior I : Set EReal) = Set.Ioo a b ∧
      closure I = {x : ℝ | (x : EReal) ∈ Set.Icc a b} ∧
      intervalEndpoints I = {a, b} := by
  obtain ⟨a, c, hac, hcl, himg, hclR, hends⟩ :=
    IntervalEnds.ends hP.ordConnected hP.nonempty_interior
  have hle : c ≤ b := by
    have hsub : ((↑) '' I : Set EReal) ⊆ Set.Iic b := fun x hx => hb.1 hx
    have hclosure := closure_minimal hsub isClosed_Iic
    have hc_mem : c ∈ closure ((↑) '' I : Set EReal) := by
      rw [hcl]; exact Set.right_mem_Icc.mpr hac.le
    exact hclosure hc_mem
  have hge : b ≤ c := by
    refine hb.2 ?_
    intro x hx
    have hsub : ((↑) '' I : Set EReal) ⊆ Set.Icc a c := by rw [← hcl]; exact subset_closure
    exact (hsub hx).2
  have hbc : b = c := le_antisymm hge hle
  subst hbc
  exact ⟨a, hac, hcl, himg, hclR, hends⟩

/-- A real number whose image in the extension line lies in the open interval between the endpoints
of `I` belongs to the interior of `I`. -/
private lemma mem_interior_of_image_eq_Ioo {a b : EReal}
    (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a b) {x : ℝ}
    (hx : (x : EReal) ∈ Set.Ioo a b) : x ∈ interior I := by
  have h : (x : EReal) ∈ ((↑) '' interior I : Set EReal) := by rwa [himg]
  obtain ⟨y, hy, hyx⟩ := h
  have hyx' : y = x := EReal.coe_injective hyx
  rwa [hyx'] at hy

/-- At an infinite right endpoint of `I`, no interior start reaches the endpoint in finite time. -/
private lemma not_isAccessiblePoint_top (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν) :
    ¬ IsAccessiblePoint I P ⊤ := by
  rintro ⟨x, hx, hne⟩
  have hbase : SpeedSupport.Base I ν :=
    ⟨hP.ordConnected, hP.nonempty_interior, hν.measure_compl_closure, hν.measure_Icc⟩
  obtain ⟨W, hw⟩ := Internal.LocalTime.exists_isRealBrownianFamily
  have hx_cl : x ∈ closure I := subset_closure (interior_subset hx)
  have hlaw := NaturalClock.law hν hbase hw hx_cl
  have hWae : ∀ᵐ w ∂W x,
      firstHitTime (⊤ : EReal) (TraceContinuity.changed ν w).1 = ⊤ := by
    filter_upwards [Internal.LocalTime.ae_isOccGood hw x,
      ClockGrowth.finite hw (SpeedSupport.facts hbase).2.1 x] with w hgood hfin
    have hreal : ∀ t : ℝ≥0, (TraceContinuity.changed ν w).1 t ≠ ⊤ := by
      intro t
      rw [TraceContinuity.changed_apply hbase hgood hfin t]
      exact EReal.coe_ne_top _
    unfold firstHitTime
    have hset : {t : ℝ≥0 | (TraceContinuity.changed ν w).1 t = (⊤ : EReal)} = ∅ := by
      ext t
      simp [hreal t]
    rw [hset, Set.image_empty, sInf_empty]
  have hzeroW : (W x) {w | firstHitTime (⊤ : EReal) (TraceContinuity.changed ν w).1 < ⊤} = 0 := by
    refine measure_mono_null (fun w hw' => ?_) (ae_iff.mp hWae)
    exact ne_of_lt hw'
  have hmeas : MeasurableSet
      {ω : ContinuousPath EReal | firstHitTime (⊤ : EReal) ω.1 < ⊤} :=
    (HitEvents.hit (⊤ : EReal)).measurable' measurableSet_Iio
  have hzeroP : P (x : EReal) {ω : ContinuousPath EReal | firstHitTime (⊤ : EReal) ω.1 < ⊤} = 0 := by
    rw [hlaw, Measure.map_apply (TraceContinuity.meas ν) hmeas]
    exact hzeroW
  exact hne hzeroP

/-- The time-change measure gives no mass to the right of a right endpoint of `I`. -/
private lemma measure_Ioi_right_endpoint_eq_zero (hν : IsTimeChangeMeasure I P ν)
    {a : EReal} {e : ℝ}
    (hclR : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc a (e : EReal)}) :
    ν (Set.Ioi e) = 0 := by
  have hcl_sub : closure I ⊆ Set.Iic e := by
    intro x hx
    have hx' : (x : EReal) ∈ Set.Icc a (e : EReal) := by rwa [hclR] at hx
    exact EReal.coe_le_coe_iff.1 hx'.2
  refine measure_mono_null (fun y hy => ?_) hν.measure_compl_closure
  intro hmem
  exact not_le_of_gt hy (hcl_sub hmem)

/-- For a finite right endpoint `e` of `I`, a finite `‖· - e‖ₑ`-moment in a neighbourhood of `e` is
equivalent to a finite `(e - ·)`-moment on the whole tail above an interior point `u < e`. -/
private lemma finite_norm_integral_iff_moment (hν : IsTimeChangeMeasure I P ν)
    {a : EReal} {e : ℝ}
    (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a (e : EReal))
    (hclR : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc a (e : EReal)})
    {u : ℝ} (hu : u ∈ interior I) (hue : u < e) :
    (∃ U ∈ 𝓝 e, ∫⁻ y in U, ‖y - e‖ₑ ∂ν < ∞) ↔
      ∫⁻ y in Set.Ioi u, ENNReal.ofReal (e - y) ∂ν < ∞ := by
  have hν_Ioi : ν (Set.Ioi e) = 0 := measure_Ioi_right_endpoint_eq_zero hν hclR
  have hnorm_eq : ∀ y : ℝ, y ≤ e → ‖y - e‖ₑ = ENNReal.ofReal (e - y) := by
    intro y hy
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonpos (by linarith), neg_sub]
  have hae_notIoi : ∀ᵐ y ∂ν, y ∉ Set.Ioi e := measure_eq_zero_iff_ae_notMem.1 hν_Ioi
  have hu_Ioo : (u : EReal) ∈ Set.Ioo a (e : EReal) := by
    have h : (u : EReal) ∈ ((↑) '' interior I : Set EReal) := ⟨u, hu, rfl⟩
    rwa [himg] at h
  constructor
  · rintro ⟨U, hU, hUfin⟩
    obtain ⟨t, htU, htopen, het⟩ := mem_nhds_iff.1 hU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 htopen e het
    set M : ℝ := max u (e - ε)
    have hMe : M < e := max_lt hue (by linarith)
    set c : ℝ := (M + e) / 2
    have hMc : M < c := by simp only [c]; linarith
    have hce : c < e := by simp only [c]; linarith
    have huc : u < c := lt_of_le_of_lt (le_max_left u (e - ε)) hMc
    have hceε : e - ε < c := lt_of_le_of_lt (le_max_right u (e - ε)) hMc
    have hc_int : c ∈ interior I := by
      refine mem_interior_of_image_eq_Ioo himg ⟨?_, EReal.coe_lt_coe_iff.2 hce⟩
      exact lt_trans hu_Ioo.1 (EReal.coe_lt_coe_iff.2 huc)
    have hsub_t : Set.Ioc c e ⊆ t := by
      intro y hy
      have hballmem : y ∈ Metric.ball e ε := by
        rw [Metric.mem_ball, Real.dist_eq]
        exact abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact hball hballmem
    set f : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (e - y)
    have hzero_Ioi : ∫⁻ y in Set.Ioi e, f y ∂ν = 0 := by
      have hcongr : ∫⁻ y in Set.Ioi e, f y ∂ν = ∫⁻ y in Set.Ioi e, (0 : ℝ≥0∞) ∂ν := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
        exact ENNReal.ofReal_eq_zero.2 (by linarith [show e < y from hy])
      rw [hcongr, setLIntegral_const, zero_mul]
    have hle_union : ∫⁻ y in Set.Ioi u, f y ∂ν ≤
        ∫⁻ y in Set.Ioc u c, f y ∂ν + ∫⁻ y in Set.Ioc c e, f y ∂ν := by
      have hsub_union : Set.Ioi u ⊆ (Set.Ioc u c ∪ Set.Ioc c e) ∪ Set.Ioi e := by
        intro y hy
        by_cases hyc : y ≤ c
        · exact Or.inl (Or.inl ⟨hy, hyc⟩)
        · push Not at hyc
          by_cases hye : y ≤ e
          · exact Or.inl (Or.inr ⟨hyc, hye⟩)
          · push Not at hye
            exact Or.inr hye
      calc ∫⁻ y in Set.Ioi u, f y ∂ν
          ≤ ∫⁻ y in (Set.Ioc u c ∪ Set.Ioc c e) ∪ Set.Ioi e, f y ∂ν :=
              lintegral_mono_set hsub_union
        _ ≤ ∫⁻ y in Set.Ioc u c ∪ Set.Ioc c e, f y ∂ν + ∫⁻ y in Set.Ioi e, f y ∂ν :=
              lintegral_union_le _ _ _
        _ ≤ (∫⁻ y in Set.Ioc u c, f y ∂ν + ∫⁻ y in Set.Ioc c e, f y ∂ν) +
              ∫⁻ y in Set.Ioi e, f y ∂ν :=
              add_le_add (lintegral_union_le _ _ _) le_rfl
        _ = ∫⁻ y in Set.Ioc u c, f y ∂ν + ∫⁻ y in Set.Ioc c e, f y ∂ν := by
              rw [hzero_Ioi, add_zero]
    have hfin1 : ∫⁻ y in Set.Ioc u c, f y ∂ν < ∞ := by
      have hbound : ∫⁻ y in Set.Ioc u c, f y ∂ν ≤
          ENNReal.ofReal (e - u) * ν (Set.Ioc u c) := by
        rw [← lintegral_indicator measurableSet_Ioc]
        calc ∫⁻ y, (Set.Ioc u c).indicator f y ∂ν
            ≤ ∫⁻ y, (Set.Ioc u c).indicator (fun _ => ENNReal.ofReal (e - u)) y ∂ν := by
              refine lintegral_mono fun y => ?_
              by_cases hy : y ∈ Set.Ioc u c
              · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
                exact ENNReal.ofReal_le_ofReal (by linarith [hy.1, hy.2])
              · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
          _ = ENNReal.ofReal (e - u) * ν (Set.Ioc u c) := by
              rw [lintegral_indicator_const measurableSet_Ioc]
      refine hbound.trans_lt ?_
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      exact lt_of_le_of_lt (measure_mono Set.Ioc_subset_Icc_self)
        (hν.measure_Icc u hu c hc_int huc).2
    have hfin2 : ∫⁻ y in Set.Ioc c e, f y ∂ν < ∞ := by
      have h1 : ∫⁻ y in Set.Ioc c e, f y ∂ν ≤ ∫⁻ y in t, f y ∂ν := lintegral_mono_set hsub_t
      have ht_eq : ∫⁻ y in t, f y ∂ν = ∫⁻ y in t, ‖y - e‖ₑ ∂ν := by
        rw [← lintegral_indicator htopen.measurableSet,
          ← lintegral_indicator htopen.measurableSet]
        refine lintegral_congr_ae ?_
        filter_upwards [hae_notIoi] with y hy
        have hye : y ≤ e := le_of_not_gt hy
        by_cases hmem : y ∈ t
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hnorm_eq y hye]
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
      have h2 : ∫⁻ y in t, ‖y - e‖ₑ ∂ν < ∞ :=
        lt_of_le_of_lt (lintegral_mono_set htU) hUfin
      exact lt_of_le_of_lt h1 (by rwa [ht_eq])
    refine hle_union.trans_lt ?_
    exact ENNReal.add_lt_top.2 ⟨hfin1, hfin2⟩
  · intro hmom
    let U : Set ℝ := Set.Ioo ((u + e) / 2) (e + 1)
    have hU_nhds : U ∈ 𝓝 e := Ioo_mem_nhds (by linarith) (by linarith)
    have hU_meas : MeasurableSet U := measurableSet_Ioo
    have hU_sub : U ⊆ Set.Ioi u := by
      intro y hy
      exact lt_trans (by linarith : u < (u + e) / 2) hy.1
    have hnormU : ∫⁻ y in U, ‖y - e‖ₑ ∂ν =
        ∫⁻ y in U, ENNReal.ofReal (e - y) ∂ν := by
      rw [← lintegral_indicator hU_meas, ← lintegral_indicator hU_meas]
      refine lintegral_congr_ae ?_
      filter_upwards [hae_notIoi] with y hy
      have hye : y ≤ e := le_of_not_gt hy
      by_cases hmem : y ∈ U
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hnorm_eq y hye]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
    refine ⟨U, hU_nhds, ?_⟩
    rw [hnormU]
    exact lt_of_le_of_lt (lintegral_mono_set hU_sub) hmom

/-- For a finite right endpoint `e` of `I`, the endpoint is not singular for `ν` exactly when the
tail mass above an interior point `u < e` is finite. -/
private lemma not_mem_singularitySet_iff_tail_lt_top (hν : IsTimeChangeMeasure I P ν)
    {a : EReal} {e : ℝ}
    (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a (e : EReal))
    (hclR : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc a (e : EReal)})
    {u : ℝ} (hu : u ∈ interior I) (hue : u < e) :
    e ∉ ν.singularitySet ↔ ν (Set.Ioi u) < ∞ := by
  have hν_Ioi : ν (Set.Ioi e) = 0 := measure_Ioi_right_endpoint_eq_zero hν hclR
  have hu_Ioo : (u : EReal) ∈ Set.Ioo a (e : EReal) := by
    have h : (u : EReal) ∈ ((↑) '' interior I : Set EReal) := ⟨u, hu, rfl⟩
    rwa [himg] at h
  constructor
  · intro hns
    have hnotall : ∃ U ∈ 𝓝 e, ν U ≠ ∞ := by
      by_contra h
      apply hns
      push Not at h
      exact h
    obtain ⟨U, hU, hUne⟩ := hnotall
    have hUfin : ν U < ∞ := lt_top_iff_ne_top.2 hUne
    obtain ⟨t, htU, htopen, het⟩ := mem_nhds_iff.1 hU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 htopen e het
    set M : ℝ := max u (e - ε)
    have hMe : M < e := max_lt hue (by linarith)
    set c : ℝ := (M + e) / 2
    have hMc : M < c := by simp only [c]; linarith
    have hce : c < e := by simp only [c]; linarith
    have huc : u < c := lt_of_le_of_lt (le_max_left u (e - ε)) hMc
    have hceε : e - ε < c := lt_of_le_of_lt (le_max_right u (e - ε)) hMc
    have hc_int : c ∈ interior I := by
      refine mem_interior_of_image_eq_Ioo himg ⟨?_, EReal.coe_lt_coe_iff.2 hce⟩
      exact lt_trans hu_Ioo.1 (EReal.coe_lt_coe_iff.2 huc)
    have hsub_U : Set.Ioc c e ⊆ U := by
      intro y hy
      have hballmem : y ∈ Metric.ball e ε := by
        rw [Metric.mem_ball, Real.dist_eq]
        exact abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact htU (hball hballmem)
    have hsub_union : Set.Ioi u ⊆ (Set.Ioc u c ∪ Set.Ioc c e) ∪ Set.Ioi e := by
      intro y hy
      by_cases hyc : y ≤ c
      · exact Or.inl (Or.inl ⟨hy, hyc⟩)
      · push Not at hyc
        by_cases hye : y ≤ e
        · exact Or.inl (Or.inr ⟨hyc, hye⟩)
        · push Not at hye
          exact Or.inr hye
    have hle : ν (Set.Ioi u) ≤ ν (Set.Ioc u c) + ν (Set.Ioc c e) := by
      calc ν (Set.Ioi u) ≤ ν ((Set.Ioc u c ∪ Set.Ioc c e) ∪ Set.Ioi e) := measure_mono hsub_union
        _ ≤ ν (Set.Ioc u c ∪ Set.Ioc c e) + ν (Set.Ioi e) := measure_union_le _ _
        _ ≤ (ν (Set.Ioc u c) + ν (Set.Ioc c e)) + ν (Set.Ioi e) :=
            add_le_add (measure_union_le _ _) le_rfl
        _ = ν (Set.Ioc u c) + ν (Set.Ioc c e) := by rw [hν_Ioi, add_zero]
    have h1 : ν (Set.Ioc u c) < ∞ :=
      lt_of_le_of_lt (measure_mono Set.Ioc_subset_Icc_self)
        (hν.measure_Icc u hu c hc_int huc).2
    have h2 : ν (Set.Ioc c e) < ∞ := lt_of_le_of_lt (measure_mono hsub_U) hUfin
    exact hle.trans_lt (ENNReal.add_lt_top.2 ⟨h1, h2⟩)
  · intro hfin hsing
    have hU : Set.Ioi u ∈ 𝓝 e := isOpen_Ioi.mem_nhds hue
    exact hfin.ne (hsing (Set.Ioi u) hU)

/-- A finite tail mass at `u < e` bounds the moment `∫_u^∞ (e - y) ν(dy)` by a constant times the
tail mass. -/
private lemma moment_lt_top_of_tail_lt_top {e u : ℝ}
    (hfin : ν (Set.Ioi u) < ∞) :
    ∫⁻ y in Set.Ioi u, ENNReal.ofReal (e - y) ∂ν < ∞ := by
  have hbound : ∫⁻ y in Set.Ioi u, ENNReal.ofReal (e - y) ∂ν ≤
      ENNReal.ofReal (e - u) * ν (Set.Ioi u) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    calc ∫⁻ y, (Set.Ioi u).indicator (fun y => ENNReal.ofReal (e - y)) y ∂ν
        ≤ ∫⁻ y, (Set.Ioi u).indicator (fun _ => ENNReal.ofReal (e - u)) y ∂ν := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ Set.Ioi u
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
            exact ENNReal.ofReal_le_ofReal (by linarith [show u < y from hy])
          · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
      _ = ENNReal.ofReal (e - u) * ν (Set.Ioi u) := by
          rw [lintegral_indicator_const measurableSet_Ioi]
  exact hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

/-- If an endpoint `b` is not accessible, then the exit time of the pair `(x, b)` is almost surely
the hitting time of `x` from an interior start `y`. -/
private lemma meanExitTime_eq_lintegral_firstHitTime {b : EReal} {x y : ℝ} (hy : y ∈ interior I)
    (hnotacc : ¬ IsAccessiblePoint I P b) :
    meanExitTime P (x : EReal) b y =
      ∫⁻ ω, timeToENNReal (firstHitTime (x : EReal) ω.1) ∂P (y : EReal) := by
  have hzero : P (y : EReal) {ω | firstHitTime b ω.1 < ⊤} = 0 := by
    by_contra h
    exact hnotacc ⟨y, hy, h⟩
  have hae : ∀ᵐ ω ∂P (y : EReal), firstHitTime b ω.1 = ⊤ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with ω hω
    exact eq_top_iff.mpr (not_lt.mp hω)
  rw [meanExitTime]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with ω hω
  rw [firstHitTimePair, hω, min_eq_left le_top]

/-- At an inaccessible infinite right endpoint, the mean hitting time of an interior point `x` from
`y ≥ x` is the Green integral with integrand `2 min(y, z) - 2 x`. -/
private lemma lintegral_firstHitTime_eq_green_top (hP : IsRegularDiffusion I P)
    (hν : IsTimeChangeMeasure I P ν) {a : EReal}
    (hcl : closure ((↑) '' I : Set EReal) = Set.Icc a ⊤)
    {x y : ℝ} (hx : x ∈ interior I) (hy : y ∈ interior I) (hxy : x ≤ y)
    (hnotacc : ¬ IsAccessiblePoint I P ⊤) :
    ∫⁻ ω, timeToENNReal (firstHitTime (x : EReal) ω.1) ∂P (y : EReal) =
      ∫⁻ z, ENNReal.ofReal (2 * (min y z - x)) ∂ν := by
  have hgreen : meanExitTime P (x : EReal) ⊤ y =
      ∫⁻ z, intervalGreenFunction (x : EReal) ⊤ y z ∂ν := by
    refine meanExitTime_eq_lintegral_intervalGreenFunction hP hν (a := (x : EReal)) (b := ⊤)
      (x := y) ?_ ?_ ?_ ?_
    · left
      refine ⟨subset_closure ⟨x, interior_subset hx, rfl⟩, ?_⟩
      rw [hcl]
      exact Set.right_mem_Icc.mpr le_top
    · exact subset_closure (interior_subset hy)
    · exact EReal.coe_le_coe_iff.2 hxy
    · exact le_top
  have hmean := meanExitTime_eq_lintegral_firstHitTime (b := ⊤) (x := x) hy hnotacc
  have hg : ∫⁻ z, intervalGreenFunction (x : EReal) ⊤ y z ∂ν =
      ∫⁻ z, ENNReal.ofReal (2 * (min y z - x)) ∂ν := by
    refine lintegral_congr fun z => ?_
    simp [intervalGreenFunction]
  rw [← hmean, hgreen, hg]

/-- At an inaccessible finite right endpoint `e`, the mean hitting time of an interior point `x`
from `y ≥ x` is the Green integral on `(x, e)`. -/
private lemma lintegral_firstHitTime_eq_green_finite (hP : IsRegularDiffusion I P)
    (hν : IsTimeChangeMeasure I P ν) {a : EReal} {e : ℝ}
    (hcl : closure ((↑) '' I : Set EReal) = Set.Icc a (e : EReal)) (hae : a ≤ (e : EReal))
    {x y : ℝ} (hx : x ∈ interior I) (hy : y ∈ interior I) (hxy : x ≤ y) (hye : y ≤ e)
    (hnotacc : ¬ IsAccessiblePoint I P (e : EReal)) :
    ∫⁻ ω, timeToENNReal (firstHitTime (x : EReal) ω.1) ∂P (y : EReal) =
      ∫⁻ z, intervalGreenFunction (x : EReal) (e : EReal) y z ∂ν := by
  have hgreen : meanExitTime P (x : EReal) (e : EReal) y =
      ∫⁻ z, intervalGreenFunction (x : EReal) (e : EReal) y z ∂ν := by
    refine meanExitTime_eq_lintegral_intervalGreenFunction hP hν (a := (x : EReal)) (b := (e : EReal))
      (x := y) ?_ ?_ ?_ ?_
    · left
      refine ⟨subset_closure ⟨x, interior_subset hx, rfl⟩, ?_⟩
      rw [hcl]
      exact Set.mem_Icc.mpr ⟨hae, le_rfl⟩
    · exact subset_closure (interior_subset hy)
    · exact EReal.coe_le_coe_iff.2 hxy
    · exact EReal.coe_le_coe_iff.2 hye
  have hmean := meanExitTime_eq_lintegral_firstHitTime (b := (e : EReal)) (x := x) hy hnotacc
  rw [← hmean, hgreen]

/-- A finite measure of a compact interval bounds the `(e - ·)`-moment on the corresponding
half-open interval. -/
private lemma lintegral_ofReal_sub_Ioc_lt_top {u c e : ℝ}
    (hfin : ν (Set.Icc u c) < ∞) :
    ∫⁻ z in Set.Ioc u c, ENNReal.ofReal (e - z) ∂ν < ∞ := by
  have hbound : ∫⁻ z in Set.Ioc u c, ENNReal.ofReal (e - z) ∂ν ≤
      ENNReal.ofReal (e - u) * ν (Set.Ioc u c) := by
    rw [← lintegral_indicator measurableSet_Ioc]
    calc ∫⁻ z, (Set.Ioc u c).indicator (fun z => ENNReal.ofReal (e - z)) z ∂ν
        ≤ ∫⁻ z, (Set.Ioc u c).indicator (fun _ => ENNReal.ofReal (e - u)) z ∂ν := by
          refine lintegral_mono fun z => ?_
          by_cases hz : z ∈ Set.Ioc u c
          · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
            exact ENNReal.ofReal_le_ofReal (by linarith [show u < z from hz.1])
          · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
      _ = ENNReal.ofReal (e - u) * ν (Set.Ioc u c) := by
          rw [lintegral_indicator_const measurableSet_Ioc]
  refine hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  exact lt_of_le_of_lt (measure_mono Set.Ioc_subset_Icc_self) hfin

/-- At a finite right endpoint `e` of `I`, accessibility is equivalent to a finite first moment of
the measure above an interior point `u < e`. -/
private lemma finite_accessible_iff (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν)
    {a : EReal} {e : ℝ}
    (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a (e : EReal))
    (hclR : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc a (e : EReal)})
    (he_mem : e ∈ closure I \ interior I)
    {u : ℝ} (hu : u ∈ interior I) (hue : u < e) :
    IsAccessiblePoint I P (e : EReal) ↔
      ∫⁻ y in Set.Ioi u, ENNReal.ofReal (e - y) ∂ν < ∞ := by
  have hbeh := (EdgeBehavior.behavior (e := e) hP hν he_mem).2
  rw [hbeh]
  exact finite_norm_integral_iff_moment hν himg hclR hu hue

/-- At a finite right endpoint `e` of `I`, being accessible and reflecting is equivalent to a finite
tail mass above an interior point `u < e`. -/
private lemma finite_reflecting_iff (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν)
    {a : EReal} {e : ℝ}
    (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a (e : EReal))
    (hclR : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc a (e : EReal)})
    (he_mem : e ∈ closure I \ interior I)
    {u : ℝ} (hu : u ∈ interior I) (hue : u < e) :
    IsAccessiblePoint I P (e : EReal) ∧ IsReflectingPoint P (e : EReal) ↔
      ν (Set.Ioi u) < ∞ := by
  have hacc := finite_accessible_iff hP hν himg hclR he_mem hu hue
  have hbeh := EdgeBehavior.behavior (e := e) hP hν he_mem
  have hrefl : IsReflectingPoint P (e : EReal) ↔ e ∉ ν.singularitySet := by
    rw [(isReflectingPoint_iff_not_isAbsorbingPoint hP (e : EReal)).1]
    exact not_congr hbeh.1
  have hsing := not_mem_singularitySet_iff_tail_lt_top hν himg hclR hu hue
  constructor
  · rintro ⟨hacc', hrefl'⟩
    exact hsing.mp (hrefl.mp hrefl')
  · intro htail
    refine ⟨hacc.mpr (moment_lt_top_of_tail_lt_top htail), hrefl.mpr (hsing.mpr htail)⟩

/-- A finite right endpoint of `I` is never an entrance boundary. -/
private lemma not_isEntranceBoundary_finite (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν)
    {b : EReal} (hb : IsLUB ((↑) '' I : Set EReal) b) (hne_top : b ≠ ⊤)
    {u : ℝ} (hu : u ∈ interior I) :
    ¬ IsEntranceBoundary I P b := by
  obtain ⟨a, hab, hcl, himg, hclR, hends⟩ := right_endpoint_data hP hb
  have hb_ne_bot : b ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hab)
  set e : ℝ := b.toReal with he_def
  have hb_coe : (e : EReal) = b := EReal.coe_toReal hne_top hb_ne_bot
  rw [← hb_coe] at hab hcl himg hclR hends ⊢
  have he_mem : e ∈ closure I \ interior I := by
    constructor
    · have h : (e : EReal) ∈ Set.Icc a (e : EReal) := ⟨hab.le, le_rfl⟩
      have h' : e ∈ {x : ℝ | (x : EReal) ∈ Set.Icc a (e : EReal)} := h
      rw [hclR]
      exact h'
    · intro he_int
      have hmem : (e : EReal) ∈ ((↑) '' interior I : Set EReal) := ⟨e, he_int, rfl⟩
      rw [himg] at hmem
      exact lt_irrefl _ hmem.2
  have hu_Ioo : (u : EReal) ∈ Set.Ioo a (e : EReal) := by
    have h : (u : EReal) ∈ ((↑) '' interior I : Set EReal) := ⟨u, hu, rfl⟩
    rwa [himg] at h
  have hue : u < e := EReal.coe_lt_coe_iff.1 hu_Ioo.2
  intro he
  have hnotacc : ¬ IsAccessiblePoint I P (e : EReal) := he.not_isAccessiblePoint
  have hmom : ¬ (∫⁻ y in Set.Ioi u, ENNReal.ofReal (e - y) ∂ν < ∞) := by
    rw [← finite_accessible_iff hP hν himg hclR he_mem hu hue]
    exact hnotacc
  have hmom_top : ∫⁻ y in Set.Ioi u, ENNReal.ofReal (e - y) ∂ν = ∞ :=
    le_antisymm le_top (not_lt.mp hmom)
  have hIoo_top : ∫⁻ y in Set.Ioo u e, ENNReal.ofReal (e - y) ∂ν = ∞ := by
    have hpt : ∀ y : ℝ, (Set.Ioi u).indicator (fun y => ENNReal.ofReal (e - y)) y =
        (Set.Ioo u e).indicator (fun y => ENNReal.ofReal (e - y)) y := by
      intro y
      by_cases hy : y ∈ Set.Ioi u
      · by_cases hye : y < e
        · have hy' : y ∈ Set.Ioo u e := ⟨hy, hye⟩
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
        · rw [Set.indicator_of_mem hy,
            Set.indicator_of_notMem (by rintro ⟨-, hlt⟩; exact not_lt_of_ge (le_of_not_gt hye) hlt)]
          exact ENNReal.ofReal_eq_zero.2 (by linarith [le_of_not_gt hye])
      · rw [Set.indicator_of_notMem hy,
          Set.indicator_of_notMem (fun h => hy h.1)]
    have hcongr : ∫⁻ y in Set.Ioi u, ENNReal.ofReal (e - y) ∂ν =
        ∫⁻ y in Set.Ioo u e, ENNReal.ofReal (e - y) ∂ν := by
      calc ∫⁻ y in Set.Ioi u, ENNReal.ofReal (e - y) ∂ν
          = ∫⁻ y, (Set.Ioi u).indicator (fun y => ENNReal.ofReal (e - y)) y ∂ν :=
              (lintegral_indicator measurableSet_Ioi _).symm
        _ = ∫⁻ y, (Set.Ioo u e).indicator (fun y => ENNReal.ofReal (e - y)) y ∂ν :=
              lintegral_congr hpt
        _ = ∫⁻ y in Set.Ioo u e, ENNReal.ofReal (e - y) ∂ν :=
              lintegral_indicator measurableSet_Ioo _
    rw [← hcongr]
    exact hmom_top
  set y : ℝ := (u + e) / 2 with hy_def
  have huy : u < y := by simp only [y]; linarith
  have hye : y < e := by simp only [y]; linarith
  have hy_int : y ∈ interior I := by
    refine mem_interior_of_image_eq_Ioo himg ⟨?_, EReal.coe_lt_coe_iff.2 hye⟩
    exact lt_trans hu_Ioo.1 (EReal.coe_lt_coe_iff.2 huy)
  have hgreen := lintegral_firstHitTime_eq_green_finite hP hν hcl (e := e) hab.le
    (x := u) (y := y) hu hy_int huy.le hye.le hnotacc
  have hdiff : 0 < e - u := by linarith
  set κ : ℝ := 2 * (y - u) / (e - u) with hκ_def
  have hκ_pos : 0 < κ := by rw [hκ_def]; positivity
  have hgreen_eq : ∀ z ∈ Set.Ioo y e,
      intervalGreenFunction (u : EReal) (e : EReal) y z =
        ENNReal.ofReal κ * ENNReal.ofReal (e - z) := by
    intro z hz
    have hmin : min y z = y := min_eq_left hz.1.le
    have hmax : max y z = z := max_eq_right hz.1.le
    have hg : intervalGreenFunction (u : EReal) (e : EReal) y z =
        ENNReal.ofReal (2 * (min y z - u) * (e - max y z) / (e - u)) := by
      simp only [intervalGreenFunction, ite_eq_right (EReal.coe_ne_bot u),
        ite_eq_right (EReal.coe_ne_top e), EReal.toReal_coe]
    rw [hg, hmin, hmax]
    have harg : 2 * (y - u) * (e - z) / (e - u) = κ * (e - z) := by
      rw [hκ_def]
      field_simp [ne_of_gt hdiff]
    rw [harg, ENNReal.ofReal_mul (le_of_lt hκ_pos)]
  have hleft : ∫⁻ z in Set.Ioo y e, intervalGreenFunction (u : EReal) (e : EReal) y z ∂ν =
      ENNReal.ofReal κ * ∫⁻ z in Set.Ioo y e, ENNReal.ofReal (e - z) ∂ν := by
    rw [setLIntegral_congr_fun measurableSet_Ioo hgreen_eq,
      lintegral_const_mul' (ENNReal.ofReal κ) (fun z => ENNReal.ofReal (e - z))
        ENNReal.ofReal_ne_top]
  have hIoc_fin : ∫⁻ z in Set.Ioc u y, ENNReal.ofReal (e - z) ∂ν < ∞ :=
    lintegral_ofReal_sub_Ioc_lt_top (hν.measure_Icc u hu y hy_int huy).2
  have hIoo_y_e_top : ∫⁻ z in Set.Ioo y e, ENNReal.ofReal (e - z) ∂ν = ∞ := by
    have hsub : Set.Ioo u e ⊆ Set.Ioc u y ∪ Set.Ioo y e := by
      intro z hz
      by_cases hzy : z ≤ y
      · exact Or.inl ⟨hz.1, hzy⟩
      · push Not at hzy
        exact Or.inr ⟨hzy, hz.2⟩
    have hle : ∫⁻ z in Set.Ioo u e, ENNReal.ofReal (e - z) ∂ν ≤
        ∫⁻ z in Set.Ioc u y, ENNReal.ofReal (e - z) ∂ν +
          ∫⁻ z in Set.Ioo y e, ENNReal.ofReal (e - z) ∂ν := by
      calc ∫⁻ z in Set.Ioo u e, ENNReal.ofReal (e - z) ∂ν
          ≤ ∫⁻ z in Set.Ioc u y ∪ Set.Ioo y e, ENNReal.ofReal (e - z) ∂ν :=
              lintegral_mono_set hsub
        _ ≤ _ := lintegral_union_le _ _ _
    rw [hIoo_top] at hle
    have hsum_top : ∫⁻ z in Set.Ioc u y, ENNReal.ofReal (e - z) ∂ν +
        ∫⁻ z in Set.Ioo y e, ENNReal.ofReal (e - z) ∂ν = ∞ :=
      le_antisymm le_top hle
    by_contra hne
    have h2fin : ∫⁻ z in Set.Ioo y e, ENNReal.ofReal (e - z) ∂ν < ∞ :=
      lt_top_iff_ne_top.mpr hne
    have hsum_fin : ∫⁻ z in Set.Ioc u y, ENNReal.ofReal (e - z) ∂ν +
        ∫⁻ z in Set.Ioo y e, ENNReal.ofReal (e - z) ∂ν < ∞ :=
      ENNReal.add_lt_top.2 ⟨hIoc_fin, h2fin⟩
    rw [hsum_top] at hsum_fin
    exact lt_irrefl ∞ hsum_fin
  have hgreen_top : ∫⁻ z, intervalGreenFunction (u : EReal) (e : EReal) y z ∂ν = ∞ := by
    have h1 : ∫⁻ z in Set.Ioo y e, intervalGreenFunction (u : EReal) (e : EReal) y z ∂ν = ∞ := by
      rw [hleft, hIoo_y_e_top]
      exact ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hκ_pos)
    have h2 : ∫⁻ z in Set.Ioo y e, intervalGreenFunction (u : EReal) (e : EReal) y z ∂ν ≤
        ∫⁻ z, intervalGreenFunction (u : EReal) (e : EReal) y z ∂ν := by
      simpa using lintegral_mono_set (Set.subset_univ (Set.Ioo y e))
    rw [h1] at h2
    exact le_antisymm le_top h2
  obtain ⟨C, hC⟩ := EntranceTail.means hP he hu
  have hy_mem : (y : EReal) ∈ Set.uIoo (u : EReal) (e : EReal) := by
    rw [Set.uIoo_of_le (EReal.coe_le_coe_iff.2 hue.le)]
    exact ⟨EReal.coe_lt_coe_iff.2 huy, EReal.coe_lt_coe_iff.2 hye⟩
  have hbound := hC y hy_int hy_mem
  rw [hgreen, hgreen_top] at hbound
  exact ENNReal.coe_ne_top (le_antisymm le_top hbound)

/-- If `I` has right endpoint `⊤`, every point to the right of an interior point is interior. -/
private lemma mem_interior_of_ge_of_top {a : EReal}
    (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a ⊤)
    {u t : ℝ} (hu : u ∈ interior I) (hut : u ≤ t) : t ∈ interior I := by
  have hu_Ioo : (u : EReal) ∈ Set.Ioo a ⊤ := by
    have h : (u : EReal) ∈ ((↑) '' interior I : Set EReal) := ⟨u, hu, rfl⟩
    rwa [himg] at h
  refine mem_interior_of_image_eq_Ioo himg
    ⟨lt_of_lt_of_le hu_Ioo.1 (EReal.coe_le_coe_iff.2 hut), EReal.coe_lt_top t⟩

/-- A finite measure of a compact interval bounds the `y`-moment on the corresponding half-open
interval. -/
private lemma lintegral_ofReal_Ioc_lt_top {c d : ℝ}
    (hfin : ν (Set.Icc c d) < ∞) :
    ∫⁻ y in Set.Ioc c d, ENNReal.ofReal y ∂ν < ∞ := by
  have hbound : ∫⁻ y in Set.Ioc c d, ENNReal.ofReal y ∂ν ≤
      ENNReal.ofReal d * ν (Set.Ioc c d) := by
    rw [← lintegral_indicator measurableSet_Ioc]
    calc ∫⁻ y, (Set.Ioc c d).indicator (fun y => ENNReal.ofReal y) y ∂ν
        ≤ ∫⁻ y, (Set.Ioc c d).indicator (fun _ => ENNReal.ofReal d) y ∂ν := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ Set.Ioc c d
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
            exact ENNReal.ofReal_le_ofReal hy.2
          · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
      _ = ENNReal.ofReal d * ν (Set.Ioc c d) := by
          rw [lintegral_indicator_const measurableSet_Ioc]
  refine hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  exact lt_of_le_of_lt (measure_mono Set.Ioc_subset_Icc_self) hfin

/-- If the tail `∫_u^∞ y ν(dy)` is finite, then `∫_z^∞ (z - x) ν(dz)` is finite uniformly over
interior `x`. -/
private lemma integral_sub_lt_top_of_tail_lt_top (hν : IsTimeChangeMeasure I P ν)
    {a : EReal} (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a ⊤)
    {u : ℝ} (hu : u ∈ interior I) (htail : ∫⁻ y in Set.Ioi u, ENNReal.ofReal y ∂ν < ∞)
    {x : ℝ} (hx : x ∈ interior I) :
    ∫⁻ z, ENNReal.ofReal (2 * (z - x)) ∂ν < ∞ := by
  have hν_tail : ν (Set.Ioi u) < ∞ := by
    have hsub : Set.Ioi u ⊆ Set.Ioc u (max u 1) ∪ Set.Ioi (max u 1) := by
      intro y hy
      by_cases hy1 : y ≤ max u 1
      · exact Or.inl ⟨hy, hy1⟩
      · exact Or.inr (lt_of_not_ge hy1)
    have hle : ν (Set.Ioi u) ≤ ν (Set.Ioc u (max u 1)) + ν (Set.Ioi (max u 1)) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have h1 : ν (Set.Ioc u (max u 1)) < ∞ := by
      by_cases hlt : u < max u 1
      · have hmax_int : max u 1 ∈ interior I := mem_interior_of_ge_of_top himg hu (le_max_left _ _)
        exact lt_of_le_of_lt (measure_mono Set.Ioc_subset_Icc_self)
          (hν.measure_Icc u hu (max u 1) hmax_int hlt).2
      · have heq : max u 1 = u := le_antisymm (le_of_not_gt hlt) (le_max_left _ _)
        have hemp : Set.Ioc u (max u 1) = ∅ := by rw [heq, Set.Ioc_self]
        rw [hemp, measure_empty]
        exact ENNReal.zero_lt_top
    have h2 : ν (Set.Ioi (max u 1)) < ∞ := by
      have hconst : ν (Set.Ioi (max u 1)) =
          ∫⁻ y in Set.Ioi (max u 1), (1 : ℝ≥0∞) ∂ν := by
        rw [setLIntegral_const, one_mul]
      have hle' : ∫⁻ y in Set.Ioi (max u 1), (1 : ℝ≥0∞) ∂ν ≤
          ∫⁻ y in Set.Ioi (max u 1), ENNReal.ofReal y ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have h1y : 1 ≤ y := le_trans (le_max_right u 1) (le_of_lt hy)
        simpa using ENNReal.ofReal_le_ofReal h1y
      have hsub_tail : Set.Ioi (max u 1) ⊆ Set.Ioi u := by
        intro y hy; exact lt_of_le_of_lt (le_max_left u 1) hy
      have h3 : ∫⁻ y in Set.Ioi (max u 1), ENNReal.ofReal y ∂ν ≤
          ∫⁻ y in Set.Ioi u, ENNReal.ofReal y ∂ν := lintegral_mono_set hsub_tail
      rw [hconst]
      exact lt_of_le_of_lt (hle'.trans h3) htail
    exact hle.trans_lt (ENNReal.add_lt_top.2 ⟨h1, h2⟩)
  set R : ℝ := max (max x u) (|x| + 1)
  have hR_int : R ∈ interior I := mem_interior_of_ge_of_top himg hu
    (le_trans (le_max_right x u) (le_max_left _ _))
  have hRx : x < R := by
    have h1 : x ≤ |x| := le_abs_self x
    have h2 : |x| + 1 ≤ R := le_max_right _ _
    simp only [R]
    linarith
  have hle_4z : ∀ z ∈ Set.Ioi R, ENNReal.ofReal (2 * (z - x)) ≤
      ENNReal.ofReal 4 * ENNReal.ofReal z := by
    intro z hz
    have hzR : R < z := hz
    have hz_abs : |x| < z := by
      have h2 : |x| + 1 ≤ R := le_max_right _ _
      linarith
    have hz_x : z - x ≤ z + |x| := by
      have hneg : -x ≤ |x| := neg_le_abs x
      linarith
    have hz2 : 2 * (z - x) ≤ 4 * z := by
      have h1 : z + |x| < z + z := by linarith
      linarith
    calc ENNReal.ofReal (2 * (z - x)) ≤ ENNReal.ofReal (4 * z) := ENNReal.ofReal_le_ofReal hz2
      _ = ENNReal.ofReal 4 * ENNReal.ofReal z := by
          rw [ENNReal.ofReal_mul (by norm_num)]
  have htail_R : ∫⁻ z in Set.Ioi R, ENNReal.ofReal z ∂ν < ∞ := by
    have hsub : Set.Ioi R ⊆ Set.Ioi u := by
      intro z hz
      exact lt_of_le_of_lt (le_trans (le_max_right x u) (le_max_left _ _)) hz
    exact lt_of_le_of_lt (lintegral_mono_set hsub) htail
  have hIoi_fin : ∫⁻ z in Set.Ioi R, ENNReal.ofReal (2 * (z - x)) ∂ν < ∞ := by
    have hle : ∫⁻ z in Set.Ioi R, ENNReal.ofReal (2 * (z - x)) ∂ν ≤
        ENNReal.ofReal 4 * ∫⁻ z in Set.Ioi R, ENNReal.ofReal z ∂ν := by
      calc ∫⁻ z in Set.Ioi R, ENNReal.ofReal (2 * (z - x)) ∂ν
          ≤ ∫⁻ z in Set.Ioi R, ENNReal.ofReal 4 * ENNReal.ofReal z ∂ν := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
            exact hle_4z z hz
        _ = ENNReal.ofReal 4 * ∫⁻ z in Set.Ioi R, ENNReal.ofReal z ∂ν := by
            exact lintegral_const_mul' (ENNReal.ofReal 4) _ ENNReal.ofReal_ne_top
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail_R)
  have hIic_eq : ∫⁻ z in Set.Iic R, ENNReal.ofReal (2 * (z - x)) ∂ν =
      ∫⁻ z in Set.Ioc x R, ENNReal.ofReal (2 * (z - x)) ∂ν := by
    have hpt : ∀ z : ℝ, (Set.Iic R).indicator (fun z => ENNReal.ofReal (2 * (z - x))) z =
        (Set.Ioc x R).indicator (fun z => ENNReal.ofReal (2 * (z - x))) z := by
      intro z
      by_cases hzR : z ≤ R
      · by_cases hzx : x < z
        · rw [Set.indicator_of_mem (s := Set.Iic R) (show z ∈ Set.Iic R from hzR),
            Set.indicator_of_mem (s := Set.Ioc x R) (show z ∈ Set.Ioc x R from ⟨hzx, hzR⟩)]
        · rw [Set.indicator_of_mem (s := Set.Iic R) (show z ∈ Set.Iic R from hzR),
            Set.indicator_of_notMem (s := Set.Ioc x R) (fun h => hzx h.1)]
          exact ENNReal.ofReal_eq_zero.2 (by linarith [le_of_not_gt hzx])
      · rw [Set.indicator_of_notMem (s := Set.Iic R) hzR,
          Set.indicator_of_notMem (s := Set.Ioc x R) (fun h => hzR h.2)]
    calc ∫⁻ z in Set.Iic R, ENNReal.ofReal (2 * (z - x)) ∂ν
        = ∫⁻ z, (Set.Iic R).indicator (fun z => ENNReal.ofReal (2 * (z - x))) z ∂ν :=
            (lintegral_indicator measurableSet_Iic _).symm
      _ = ∫⁻ z, (Set.Ioc x R).indicator (fun z => ENNReal.ofReal (2 * (z - x))) z ∂ν :=
            lintegral_congr hpt
      _ = ∫⁻ z in Set.Ioc x R, ENNReal.ofReal (2 * (z - x)) ∂ν :=
            lintegral_indicator measurableSet_Ioc _
  have hIoc_fin : ∫⁻ z in Set.Ioc x R, ENNReal.ofReal (2 * (z - x)) ∂ν < ∞ := by
    have hbound : ∫⁻ z in Set.Ioc x R, ENNReal.ofReal (2 * (z - x)) ∂ν ≤
        ENNReal.ofReal (2 * (R - x)) * ν (Set.Ioc x R) := by
      rw [← lintegral_indicator measurableSet_Ioc]
      calc ∫⁻ z, (Set.Ioc x R).indicator (fun z => ENNReal.ofReal (2 * (z - x))) z ∂ν
          ≤ ∫⁻ z, (Set.Ioc x R).indicator (fun _ => ENNReal.ofReal (2 * (R - x))) z ∂ν := by
            refine lintegral_mono fun z => ?_
            by_cases hz : z ∈ Set.Ioc x R
            · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
              exact ENNReal.ofReal_le_ofReal (by linarith [hz.2])
            · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
        _ = ENNReal.ofReal (2 * (R - x)) * ν (Set.Ioc x R) := by
            rw [lintegral_indicator_const measurableSet_Ioc]
    refine hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact lt_of_le_of_lt (measure_mono Set.Ioc_subset_Icc_self)
      (hν.measure_Icc x hx R hR_int hRx).2
  have hIic_fin : ∫⁻ z in Set.Iic R, ENNReal.ofReal (2 * (z - x)) ∂ν < ∞ := by
    rw [hIic_eq]
    exact hIoc_fin
  have hle_union : ∫⁻ z, ENNReal.ofReal (2 * (z - x)) ∂ν ≤
      ∫⁻ z in Set.Iic R, ENNReal.ofReal (2 * (z - x)) ∂ν +
        ∫⁻ z in Set.Ioi R, ENNReal.ofReal (2 * (z - x)) ∂ν := by
    have hunion : Set.Iic R ∪ Set.Ioi R = (Set.univ : Set ℝ) := by
      ext z
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, iff_true]
      by_cases hz : z ≤ R
      · exact Or.inl hz
      · exact Or.inr (lt_of_not_ge hz)
    calc ∫⁻ z, ENNReal.ofReal (2 * (z - x)) ∂ν
        = ∫⁻ z in Set.Iic R ∪ Set.Ioi R, ENNReal.ofReal (2 * (z - x)) ∂ν := by
          rw [hunion, setLIntegral_univ]
      _ ≤ _ := lintegral_union_le _ _ _
  exact hle_union.trans_lt (ENNReal.add_lt_top.2 ⟨hIic_fin, hIoi_fin⟩)

/-- If `∫_z^∞ (2 (z - x)) ν(dz)` is finite for some interior `x > max u 0`, then the tail moment
`∫_u^∞ y ν(dy)` is finite. -/
private lemma tail_lt_top_of_integral_sub_lt_top (hν : IsTimeChangeMeasure I P ν)
    {a : EReal} (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a ⊤)
    {u x : ℝ} (hu : u ∈ interior I) (hx : x ∈ interior I) (hux : u < x) (hxpos : 0 < x)
    (hfin : ∫⁻ z, ENNReal.ofReal (2 * (z - x)) ∂ν < ∞) :
    ∫⁻ y in Set.Ioi u, ENNReal.ofReal y ∂ν < ∞ := by
  have h2x_int : 2 * x ∈ interior I :=
    mem_interior_of_ge_of_top himg hu (le_trans hux.le (by linarith))
  have h1 : ∫⁻ y in Set.Ioc u x, ENNReal.ofReal y ∂ν < ∞ :=
    lintegral_ofReal_Ioc_lt_top (hν.measure_Icc u hu x hx hux).2
  have h2 : ∫⁻ y in Set.Ioc x (2 * x), ENNReal.ofReal y ∂ν < ∞ :=
    lintegral_ofReal_Ioc_lt_top (hν.measure_Icc x hx (2 * x) h2x_int (by linarith)).2
  have h3 : ∫⁻ y in Set.Ioi (2 * x), ENNReal.ofReal y ∂ν < ∞ := by
    have hle : ∫⁻ y in Set.Ioi (2 * x), ENNReal.ofReal y ∂ν ≤
        ∫⁻ y in Set.Ioi (2 * x), ENNReal.ofReal (2 * (y - x)) ∂ν := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      apply ENNReal.ofReal_le_ofReal
      have h2xy : 2 * x < y := hy
      linarith
    have hsub : ∫⁻ y in Set.Ioi (2 * x), ENNReal.ofReal (2 * (y - x)) ∂ν ≤
        ∫⁻ z, ENNReal.ofReal (2 * (z - x)) ∂ν := by
      simpa using lintegral_mono_set (Set.subset_univ (Set.Ioi (2 * x)))
    exact hle.trans_lt (hsub.trans_lt hfin)
  have hsub_union : Set.Ioi u ⊆ Set.Ioc u x ∪ (Set.Ioc x (2 * x) ∪ Set.Ioi (2 * x)) := by
    intro y hy
    by_cases hyx : y ≤ x
    · exact Or.inl ⟨hy, hyx⟩
    · push Not at hyx
      by_cases hy2x : y ≤ 2 * x
      · exact Or.inr (Or.inl ⟨hyx, hy2x⟩)
      · push Not at hy2x
        exact Or.inr (Or.inr hy2x)
  have hle_union : ∫⁻ y in Set.Ioi u, ENNReal.ofReal y ∂ν ≤
      ∫⁻ y in Set.Ioc u x, ENNReal.ofReal y ∂ν +
        (∫⁻ y in Set.Ioc x (2 * x), ENNReal.ofReal y ∂ν +
          ∫⁻ y in Set.Ioi (2 * x), ENNReal.ofReal y ∂ν) := by
    calc ∫⁻ y in Set.Ioi u, ENNReal.ofReal y ∂ν
        ≤ ∫⁻ y in Set.Ioc u x ∪ (Set.Ioc x (2 * x) ∪ Set.Ioi (2 * x)),
            ENNReal.ofReal y ∂ν := lintegral_mono_set hsub_union
      _ ≤ ∫⁻ y in Set.Ioc u x, ENNReal.ofReal y ∂ν +
            ∫⁻ y in Set.Ioc x (2 * x) ∪ Set.Ioi (2 * x), ENNReal.ofReal y ∂ν :=
            lintegral_union_le _ _ _
      _ ≤ _ := add_le_add le_rfl (lintegral_union_le _ _ _)
  exact hle_union.trans_lt
    (ENNReal.add_lt_top.2 ⟨h1, ENNReal.add_lt_top.2 ⟨h2, h3⟩⟩)

/-- Under a finite positive tail moment, the mean hitting time of every interior `x` from any
interior `y > x` is uniformly bounded. -/
private lemma top_mean_bound_of_tail_finite (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν)
    {a : EReal} (hcl : closure ((↑) '' I : Set EReal) = Set.Icc a ⊤)
    (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a ⊤)
    {u : ℝ} (hu : u ∈ interior I)
    (htail : ∫⁻ y in Set.Ioi u, ENNReal.ofReal y ∂ν < ∞)
    {x : ℝ} (hx : x ∈ interior I) :
    ∃ C : ℝ≥0, ∀ y ∈ interior I, x < y →
      ∫⁻ ω, timeToENNReal (firstHitTime (x : EReal) ω.1) ∂P (y : EReal) ≤ C := by
  have hnotacc : ¬ IsAccessiblePoint I P ⊤ := not_isAccessiblePoint_top hP hν
  have hB : ∫⁻ z, ENNReal.ofReal (2 * (z - x)) ∂ν < ∞ :=
    integral_sub_lt_top_of_tail_lt_top hν himg hu htail hx
  have hBne : (∫⁻ z, ENNReal.ofReal (2 * (z - x)) ∂ν) ≠ ∞ := ne_of_lt hB
  refine ⟨(∫⁻ z, ENNReal.ofReal (2 * (z - x)) ∂ν).toNNReal, fun y hy hyx => ?_⟩
  rw [ENNReal.coe_toNNReal hBne]
  have hgreen := lintegral_firstHitTime_eq_green_top hP hν hcl hx hy hyx.le hnotacc
  rw [hgreen]
  refine lintegral_mono fun z => ?_
  exact ENNReal.ofReal_le_ofReal (by
    have hmin : min y z ≤ z := min_le_right _ _
    linarith)

/-- An infinite right endpoint with finite positive tail moment is an entrance boundary. -/
private lemma top_entrance_of_tail_finite (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν)
    {a : EReal} (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a ⊤)
    (hcl : closure ((↑) '' I : Set EReal) = Set.Icc a ⊤)
    (hends : intervalEndpoints I = {a, ⊤})
    {u : ℝ} (hu : u ∈ interior I)
    (htail : ∫⁻ y in Set.Ioi u, ENNReal.ofReal y ∂ν < ∞) :
    IsEntranceBoundary I P ⊤ := by
  have := hP.isMarkovKernel
  have hnotacc : ¬ IsAccessiblePoint I P ⊤ := not_isAccessiblePoint_top hP hν
  have hmem_end : (⊤ : EReal) ∈ intervalEndpoints I := by
    rw [hends]
    exact Set.mem_insert_of_mem _ rfl
  refine ⟨hmem_end, hnotacc, ?_⟩
  intro x hx
  obtain ⟨C, hC⟩ := top_mean_bound_of_tail_finite hP hν hcl himg hu htail hx
  let r : ℝ≥0 := C + 1
  have hr_pos : (0 : ℝ≥0) < r := by positivity
  have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr_pos.ne'
  have hle_one : (1 : ℝ≥0∞) - (C : ℝ≥0∞) / (r : ℝ≥0∞) ≤
      ⨅ y ∈ {y ∈ interior I | (y : EReal) ∈ Set.Ioo (min (x : EReal) ⊤) (max (x : EReal) ⊤)},
        P (y : EReal) {ω : ContinuousPath EReal | firstHitTime (x : EReal) ω.1 ≤ r} := by
    refine le_iInf fun y => le_iInf fun hy => ?_
    have hxy : x < y := by
      have hmem := hy.2
      rw [min_eq_left le_top, max_eq_right le_top, Set.mem_Ioo] at hmem
      exact EReal.coe_lt_coe_iff.1 hmem.1
    have hbound : ∫⁻ ω, timeToENNReal (firstHitTime (x : EReal) ω.1) ∂P (y : EReal) ≤ C :=
      hC y hy.1 hxy
    have hτ : Measurable fun ω : ContinuousPath EReal =>
        timeToENNReal (firstHitTime (x : EReal) ω.1) :=
      Internal.Feller.measurable_timeToENNReal_comp fun t =>
        (HitEvents.hit (x : EReal)).measurable' measurableSet_Ioi
    have hge : P (y : EReal) {ω | (r : WithTop ℝ≥0) < firstHitTime (x : EReal) ω.1} ≤
        (C : ℝ≥0∞) / (r : ℝ≥0∞) := by
      refine le_trans (measure_mono fun ω hω => ?_)
        (le_trans (meas_ge_le_lintegral_div hτ.aemeasurable hr0 ENNReal.coe_ne_top) ?_)
      · exact ((Internal.Feller.coe_lt_timeToENNReal_iff r _).2 hω).le
      · gcongr
    have hmeas : MeasurableSet
        {ω : ContinuousPath EReal | firstHitTime (x : EReal) ω.1 ≤ r} :=
      (HitEvents.hit (x : EReal)).measurable' measurableSet_Iic
    have hcompl : {ω : ContinuousPath EReal | firstHitTime (x : EReal) ω.1 ≤ r}ᶜ =
        {ω | (r : WithTop ℝ≥0) < firstHitTime (x : EReal) ω.1} := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    have hq : (1 : ℝ≥0∞) ≤
        P (y : EReal) {ω | firstHitTime (x : EReal) ω.1 ≤ r} +
          (C : ℝ≥0∞) / (r : ℝ≥0∞) := by
      calc (1 : ℝ≥0∞) = P (y : EReal) {ω | firstHitTime (x : EReal) ω.1 ≤ r} +
            P (y : EReal) {ω | firstHitTime (x : EReal) ω.1 ≤ r}ᶜ :=
            (prob_add_prob_compl (μ := P (y : EReal)) hmeas).symm
        _ = P (y : EReal) {ω | firstHitTime (x : EReal) ω.1 ≤ r} +
            P (y : EReal) {ω | (r : WithTop ℝ≥0) < firstHitTime (x : EReal) ω.1} := by
            rw [hcompl]
        _ ≤ P (y : EReal) {ω | firstHitTime (x : EReal) ω.1 ≤ r} +
            (C : ℝ≥0∞) / (r : ℝ≥0∞) := add_le_add le_rfl hge
    exact tsub_le_iff_right.2 hq
  have hpos : 0 < (1 : ℝ≥0∞) - (C : ℝ≥0∞) / (r : ℝ≥0∞) := by
    have hlt : (C : ℝ≥0∞) / (r : ℝ≥0∞) < 1 := by
      rw [ENNReal.div_lt_iff (Or.inl hr0) (Or.inl ENNReal.coe_ne_top)]
      simpa using (ENNReal.coe_lt_coe.2 (show C < r from lt_add_one C))
    exact tsub_pos_of_lt hlt
  exact ⟨r, lt_of_lt_of_le hpos hle_one⟩

/-- An entrance boundary at `⊤` forces a finite positive tail moment. -/
private lemma tail_finite_of_top_entrance (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν)
    {a : EReal} (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a ⊤)
    (hcl : closure ((↑) '' I : Set EReal) = Set.Icc a ⊤)
    {u : ℝ} (hu : u ∈ interior I)
    (he : IsEntranceBoundary I P ⊤) :
    ∫⁻ y in Set.Ioi u, ENNReal.ofReal y ∂ν < ∞ := by
  let x : ℝ := max u 0 + 1
  have hx_gt_u : u < x := by
    have h1 : u ≤ max u 0 := le_max_left _ _
    simp only [x]
    linarith
  have hx_pos : 0 < x := by
    have h1 : (0 : ℝ) ≤ max u 0 := le_max_right _ _
    simp only [x]
    linarith
  have hx_int : x ∈ interior I := mem_interior_of_ge_of_top himg hu hx_gt_u.le
  obtain ⟨C, hC⟩ := EntranceTail.means hP he hx_int
  let yseq : ℕ → ℝ := fun n => x + (n : ℝ) + 1
  have hseq_bound : ∀ n : ℕ,
      ∫⁻ z, ENNReal.ofReal (2 * (min (yseq n) z - x)) ∂ν ≤ C := by
    intro n
    have hyn_gt : x < yseq n := by
      simp only [yseq]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hyn_int : yseq n ∈ interior I :=
      mem_interior_of_ge_of_top himg hu (le_trans hx_gt_u.le hyn_gt.le)
    have hmem : (yseq n : EReal) ∈ Set.uIoo (x : EReal) ⊤ := by
      rw [Set.uIoo_of_le le_top]
      exact ⟨EReal.coe_lt_coe_iff.2 hyn_gt, EReal.coe_lt_top _⟩
    have hgreen := lintegral_firstHitTime_eq_green_top hP hν hcl hx_int hyn_int hyn_gt.le
      he.not_isAccessiblePoint
    have hbd := hC (yseq n) hyn_int hmem
    rwa [hgreen] at hbd
  let f : ℕ → ℝ → ℝ≥0∞ := fun n z => ENNReal.ofReal (2 * (min (yseq n) z - x))
  have hmono : Monotone f := by
    intro m n hmn z
    have hy_le : yseq m ≤ yseq n := by
      simp only [yseq]
      have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
      linarith
    have hmin : min (yseq m) z ≤ min (yseq n) z := min_le_min hy_le le_rfl
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hsup : (fun z => ⨆ n, f n z) = fun z => ENNReal.ofReal (2 * (z - x)) := by
    funext z
    apply le_antisymm
    · refine iSup_le fun n => ?_
      exact ENNReal.ofReal_le_ofReal (by
        have hmin : min (yseq n) z ≤ z := min_le_right _ _
        linarith)
    · obtain ⟨N, hN⟩ := exists_nat_ge (z - x)
      have hNz : z ≤ yseq N := by
        simp only [yseq]
        linarith
      have hfeq : f N z = ENNReal.ofReal (2 * (z - x)) := by
        simp only [f]
        rw [min_eq_right hNz]
      rw [← hfeq]
      exact le_iSup (fun n => f n z) N
  have hmeas : ∀ n, Measurable (f n) := by
    intro n
    have hmin_cont : Continuous fun z : ℝ => min (yseq n) z :=
      continuous_const.min continuous_id
    have hsub_cont : Continuous fun z : ℝ => min (yseq n) z - x :=
      hmin_cont.sub continuous_const
    have hcont : Continuous fun z : ℝ => 2 * (min (yseq n) z - x) :=
      continuous_const.mul hsub_cont
    exact ENNReal.measurable_ofReal.comp hcont.measurable
  have hmct := lintegral_iSup (μ := ν) hmeas hmono
  have hint_le : ∫⁻ z, ENNReal.ofReal (2 * (z - x)) ∂ν ≤ C := by
    rw [← hsup, hmct]
    exact iSup_le hseq_bound
  exact tail_lt_top_of_integral_sub_lt_top hν himg hu hx_int hx_gt_u hx_pos
    (hint_le.trans_lt ENNReal.coe_lt_top)

end RightTests

/-- [kallenberg2021], Theorem 33.12 (Feller), for the right endpoint of `I`: criteria for
accessibility, reflection and entrance in terms of the speed measure `ν`. -/
theorem isAccessiblePoint_right_iff (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν) {b : EReal}
    (hb : IsLUB ((↑) '' I : Set EReal) b) {u : ℝ} (hu : u ∈ interior I) :
    (IsAccessiblePoint I P b ↔ b ≠ ⊤ ∧ ∫⁻ y in Set.Ioi u, ENNReal.ofReal (b.toReal - y) ∂ν < ∞) ∧
      (IsAccessiblePoint I P b ∧ IsReflectingPoint P b ↔ b ≠ ⊤ ∧ ν (Set.Ioi u) < ∞) ∧
      (IsEntranceBoundary I P b ↔ b = ⊤ ∧ ∫⁻ y in Set.Ioi u, ENNReal.ofReal y ∂ν < ∞) := by
  by_cases htop : b = ⊤
  · subst htop
    have hnotacc := RightTests.not_isAccessiblePoint_top hP hν
    obtain ⟨a, hab, hcl, himg, hclR, hends⟩ := RightTests.right_endpoint_data hP hb
    refine ⟨?_, ?_, ?_⟩
    · simp [hnotacc]
    · simp [hnotacc]
    · constructor
      · intro he
        exact ⟨rfl, RightTests.tail_finite_of_top_entrance hP hν himg hcl hu he⟩
      · rintro ⟨-, htail⟩
        exact RightTests.top_entrance_of_tail_finite hP hν himg hcl hends hu htail
  · obtain ⟨a, hab, hcl, himg, hclR, hends⟩ := RightTests.right_endpoint_data hP hb
    have hb_ne_bot : b ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hab)
    set e : ℝ := b.toReal with he_def
    have hb_coe : (e : EReal) = b := EReal.coe_toReal htop hb_ne_bot
    have hnoent : ¬ IsEntranceBoundary I P b :=
      RightTests.not_isEntranceBoundary_finite hP hν hb htop hu
    rw [← hb_coe] at hab hcl himg hclR hends ⊢
    have he_mem : e ∈ closure I \ interior I := by
      constructor
      · have h : (e : EReal) ∈ Set.Icc a (e : EReal) := ⟨hab.le, le_rfl⟩
        have h' : e ∈ {x : ℝ | (x : EReal) ∈ Set.Icc a (e : EReal)} := h
        rw [hclR]
        exact h'
      · intro he_int
        have hmem : (e : EReal) ∈ ((↑) '' interior I : Set EReal) := ⟨e, he_int, rfl⟩
        rw [himg] at hmem
        exact lt_irrefl _ hmem.2
    have hu_Ioo : (u : EReal) ∈ Set.Ioo a (e : EReal) := by
      have h : (u : EReal) ∈ ((↑) '' interior I : Set EReal) := ⟨u, hu, rfl⟩
      rwa [himg] at h
    have hue : u < e := EReal.coe_lt_coe_iff.1 hu_Ioo.2
    have hnoent' : ¬ IsEntranceBoundary I P (e : EReal) := by
      rwa [hb_coe]
    refine ⟨?_, ?_, ?_⟩
    · have hacc := RightTests.finite_accessible_iff hP hν himg hclR he_mem hu hue
      simpa [EReal.coe_ne_top, EReal.toReal_coe] using hacc
    · have hrefl := RightTests.finite_reflecting_iff hP hν himg hclR he_mem hu hue
      simpa [EReal.coe_ne_top] using hrefl
    · simp [hnoent', EReal.coe_ne_top]

end Kallenberg.Internal.OneDimensionalDiffusions
