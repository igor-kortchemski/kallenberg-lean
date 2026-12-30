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
import Kallenberg.Internal.OneDimensionalDiffusions.NaturalClock
import Kallenberg.Internal.OneDimensionalDiffusions.TraceContinuity
import Kallenberg.Internal.OneDimensionalDiffusions.NoHolding
import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
import Kallenberg.Internal.OneDimensionalDiffusions.SpeedSupport
import Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
import Kallenberg.Internal.Feller.MeanEscapeTime
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Order.MonotoneConvergence

/-! # Auxiliary results: Left endpoint moments

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.BoundaryTests`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.LocalTime
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg
namespace Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {ν : Measure ℝ}

namespace LeftTests

/-- The two endpoints of `I` in the extended line, with the lower one written as a greatest lower
bound of the image of `I`. -/
private lemma ends_of_isGLB (hP : IsRegularDiffusion I P) {a : EReal}
    (ha : IsGLB ((↑) '' I : Set EReal) a) :
    ∃ b : EReal, a < b ∧ closure ((↑) '' I : Set EReal) = Set.Icc a b ∧
      ((↑) '' interior I : Set EReal) = Set.Ioo a b ∧
      closure I = {x : ℝ | (x : EReal) ∈ Set.Icc a b} ∧ intervalEndpoints I = {a, b} := by
  obtain ⟨a₀, b, hab, hcl, himg, hclI, hends⟩ :=
    IntervalEnds.ends hP.ordConnected hP.nonempty_interior
  have hab_le : a ≤ b := by
    obtain ⟨x, hx⟩ := hP.nonempty_interior
    have hxI : x ∈ I := interior_subset hx
    have hxcl : (x : EReal) ∈ closure ((↑) '' I : Set EReal) :=
      subset_closure ⟨x, hxI, rfl⟩
    rw [hcl] at hxcl
    exact (ha.1 ⟨x, hxI, rfl⟩).trans hxcl.2
  have ha₀_le_a : a₀ ≤ a := ha.2 fun y hy => by
    have hy' : y ∈ closure ((↑) '' I : Set EReal) := subset_closure hy
    rw [hcl] at hy'
    exact hy'.1
  have ha_le_a₀ : a ≤ a₀ := by
    by_contra h
    have hlt : a₀ < a := lt_of_not_ge h
    obtain ⟨z, hz₁, hz₂⟩ := exists_between (lt_min hlt (lt_of_lt_of_le hlt hab_le))
    have hzS : z ∈ ((↑) '' I : Set EReal) := by
      have hz : z ∈ Set.Ioo a₀ b := ⟨hz₁, hz₂.trans_le (min_le_right _ _)⟩
      rw [← himg] at hz
      exact Set.image_mono interior_subset hz
    exact absurd (ha.1 hzS) (not_le.2 (lt_of_lt_of_le hz₂ (min_le_left _ _)))
  have haeq : a = a₀ := le_antisymm ha_le_a₀ ha₀_le_a
  subst haeq
  exact ⟨b, hab, hcl, himg, hclI, hends⟩

/-- If `f` vanishes outside `s`, its integral over a larger measurable set `t` equals its integral
over `s`. -/
private lemma setLIntegral_eq_of_subset_of_eq_zero {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f : α → ℝ≥0∞} {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : s ⊆ t) (hzero : ∀ x ∈ t, x ∉ s → f x = 0) :
    ∫⁻ x in t, f x ∂μ = ∫⁻ x in s, f x ∂μ := by
  have h1 : t = s ∪ (t \ s) := (Set.union_sdiff_cancel hst).symm
  rw [h1, lintegral_union (ht.diff hs) Set.disjoint_sdiff_right]
  have hz : ∫⁻ x in t \ s, f x ∂μ = 0 :=
    setLIntegral_eq_zero (ht.diff hs) (fun x hx => hzero x hx.1 hx.2)
  rw [hz, add_zero]

/-- The set of continuous paths in the extended line that avoid `⊥` and `⊤` at all times is
measurable. -/
private lemma measurableSet_real_vals :
    MeasurableSet {ω : ContinuousPath EReal | ∀ t : ℝ≥0, ω.1 t ≠ ⊥ ∧ ω.1 t ≠ ⊤} := by
  have hlt (e : EReal) : MeasurableSet {ω : ContinuousPath EReal | firstHitTime e ω.1 < ⊤} := by
    have hEq : {ω : ContinuousPath EReal | firstHitTime e ω.1 < ⊤} =
        ⋃ n : ℕ, {ω : ContinuousPath EReal | firstHitTime e ω.1 ≤ (n : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (WithTop.lt_top_iff_ne_top.mp h)
        obtain ⟨n, hn⟩ := exists_nat_ge (r : ℝ)
        exact ⟨n, hr.symm.le.trans (WithTop.coe_le_coe.2 (by exact_mod_cast hn))⟩
      · rintro ⟨n, hn⟩
        exact lt_of_le_of_lt hn (by simp)
    rw [hEq]
    exact MeasurableSet.iUnion fun n => (HitEvents.hit e).measurable' measurableSet_Iic
  have heq (e : EReal) :
      {ω : ContinuousPath EReal | ∀ t : ℝ≥0, ω.1 t ≠ e} =
        {ω : ContinuousPath EReal | firstHitTime e ω.1 < ⊤}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    constructor
    · intro h hlt
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (WithTop.lt_top_iff_ne_top.mp hlt)
      exact h r ((firstHitTime_eq_coe_iff ω.2 e r).1 hr.symm).1
    · intro h t hte
      exact h (lt_of_le_of_lt (sInf_le ⟨t, hte, rfl⟩) (WithTop.coe_lt_top t))
  have hreal : {ω : ContinuousPath EReal | ∀ t : ℝ≥0, ω.1 t ≠ ⊥ ∧ ω.1 t ≠ ⊤} =
      {ω : ContinuousPath EReal | ∀ t : ℝ≥0, ω.1 t ≠ ⊥} ∩
        {ω : ContinuousPath EReal | ∀ t : ℝ≥0, ω.1 t ≠ ⊤} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, forall_and]
  rw [hreal, heq (⊥ : EReal), heq (⊤ : EReal)]
  exact ((hlt (⊥ : EReal)).compl).inter ((hlt (⊤ : EReal)).compl)

/-- For a time-changed Brownian motion starting in the closure of `I`, the paths are almost surely
real-valued at all times. -/
private lemma ae_real_of_mem_closure (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν)
    {y : ℝ} (hy : y ∈ closure I) :
    ∀ᵐ ω ∂P (y : EReal), ∀ t : ℝ≥0, ω.1 t ≠ ⊥ ∧ ω.1 t ≠ ⊤ := by
  have hbase : SpeedSupport.Base I ν :=
    ⟨hP.ordConnected, hP.nonempty_interior, hν.measure_compl_closure, hν.measure_Icc⟩
  obtain ⟨W, hw⟩ := exists_isRealBrownianFamily
  have hlaw := NaturalClock.law hν hbase hw hy
  have hgood : ∀ᵐ w ∂W y, ∀ t : ℝ≥0, (TraceContinuity.changed ν w).1 t ≠ ⊥ ∧
      (TraceContinuity.changed ν w).1 t ≠ ⊤ := by
    filter_upwards [TraceContinuity.paths hbase hw hy] with w hw' t
    rw [hw'.2.1 t]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  rw [hlaw, ae_map_iff (TraceContinuity.meas ν).aemeasurable measurableSet_real_vals]
  exact hgood

/-- A lower endpoint of `I` equal to `⊥` is inaccessible: paths started in the interior are
real-valued and never reach `⊥`. -/
private lemma not_isAccessiblePoint_bot (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν) :
    ¬ IsAccessiblePoint I P ⊥ := by
  rintro ⟨x, hx, hne⟩
  have hae : ∀ᵐ ω ∂P (x : EReal), ∀ t : ℝ≥0, ω.1 t ≠ ⊥ := by
    filter_upwards [ae_real_of_mem_closure hP hν (subset_closure (interior_subset hx))] with ω hω t
    exact (hω t).1
  have hzero : P (x : EReal) {ω | firstHitTime (⊥ : EReal) ω.1 < ⊤} = 0 := by
    have hsub : {ω : ContinuousPath EReal | firstHitTime (⊥ : EReal) ω.1 < ⊤} ⊆
        {ω : ContinuousPath EReal | ¬ ∀ t : ℝ≥0, ω.1 t ≠ ⊥} := by
      intro ω hω hreal
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (WithTop.lt_top_iff_ne_top.mp hω)
      exact hreal r ((firstHitTime_eq_coe_iff ω.2 ⊥ r).1 hr.symm).1
    have hcompl : P (x : EReal) {ω : ContinuousPath EReal | ¬ ∀ t : ℝ≥0, ω.1 t ≠ ⊥} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with ω hω hmem
      exact hmem hω
    exact measure_mono_null hsub hcompl
  exact hne hzero

/-- Membership in the interior of `I` from the image description of the interior in the extended
line. -/
private lemma mem_interior_iff_coe_mem {a b : EReal}
    (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a b) (y : ℝ) :
    y ∈ interior I ↔ (y : EReal) ∈ Set.Ioo a b := by
  constructor
  · intro hy
    rw [← himg]
    exact ⟨y, hy, rfl⟩
  · intro hy
    rw [← himg] at hy
    obtain ⟨z, hz, hzy⟩ := hy
    rwa [EReal.coe_injective hzy] at hz

/-- For a finite left endpoint, the measure of the points strictly to its left is zero. -/
private lemma measure_Iio_left_endpoint_eq_zero (hν : IsTimeChangeMeasure I P ν)
    {a b : EReal} (hclI : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc a b})
    (ha_top : a ≠ ⊤) (ha_bot : a ≠ ⊥) :
    ν (Set.Iio a.toReal) = 0 := by
  refine measure_mono_null (fun y hy => ?_) hν.measure_compl_closure
  intro hycl
  have h := hclI ▸ hycl
  have hle : a ≤ (y : EReal) := h.1
  rw [← EReal.coe_toReal ha_top ha_bot, EReal.coe_le_coe_iff] at hle
  exact lt_irrefl y (lt_of_lt_of_le hy hle)

/-- The measure of a finite left endpoint has a finite neighborhood iff the measure of `(-∞, u)` is
finite. -/
private lemma exists_nhds_measure_lt_top_iff_Iio (hν : IsTimeChangeMeasure I P ν)
    {a b : EReal} (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a b)
    (hclI : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc a b})
    (ha_top : a ≠ ⊤) (ha_bot : a ≠ ⊥) {u : ℝ} (hu : u ∈ interior I) (hau : a.toReal < u) :
    (∃ U ∈ 𝓝 a.toReal, ν U < ∞) ↔ ν (Set.Iio u) < ∞ := by
  have hz : ν (Set.Iio a.toReal) = 0 :=
    measure_Iio_left_endpoint_eq_zero hν hclI ha_top ha_bot
  constructor
  · rintro ⟨U, hU, hfin⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
    let δ : ℝ := min (ε / 2) ((u - a.toReal) / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by linarith)
    have hδ1 : δ ≤ ε / 2 := min_le_left _ _
    have hδ2 : δ ≤ (u - a.toReal) / 2 := min_le_right _ _
    have hsub : Set.Ioo (a.toReal - δ) (a.toReal + δ) ⊆ U := by
      intro y hy
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      have h1 : |y - a.toReal| < δ := by
        rw [abs_lt]
        constructor <;> linarith [hy.1, hy.2]
      exact lt_of_lt_of_le h1 (by linarith)
    have hru : a.toReal + δ < u := by linarith
    have hIio_sub : Set.Iio (a.toReal + δ) ⊆ U ∪ Set.Iio a.toReal := by
      intro y hy
      by_cases hmem : y ∈ U
      · exact Or.inl hmem
      · refine Or.inr ?_
        have hnot : ¬ a.toReal - δ < y := fun hlt => hmem (hsub ⟨hlt, hy⟩)
        exact lt_of_le_of_lt (not_lt.1 hnot) (sub_lt_self a.toReal hδ)
    have hIio_fin : ν (Set.Iio (a.toReal + δ)) < ∞ := by
      calc ν (Set.Iio (a.toReal + δ)) ≤ ν (U ∪ Set.Iio a.toReal) := measure_mono hIio_sub
        _ ≤ ν U + ν (Set.Iio a.toReal) := measure_union_le _ _
        _ = ν U := by rw [hz, add_zero]
        _ < ∞ := hfin
    have hband : (a.toReal + δ) ∈ interior I := by
      rw [mem_interior_iff_coe_mem himg]
      have hr : (a.toReal : EReal) = a := EReal.coe_toReal ha_top ha_bot
      constructor
      · exact hr ▸ EReal.coe_lt_coe (by linarith : a.toReal < a.toReal + δ)
      · have huIoo : (u : EReal) ∈ Set.Ioo a b := (mem_interior_iff_coe_mem himg u).1 hu
        exact (EReal.coe_lt_coe hru).trans huIoo.2
    have hband_fin : ν (Set.Icc (a.toReal + δ) u) < ∞ :=
      (hν.measure_Icc (a.toReal + δ) hband u hu hru).2
    have hunion : Set.Iio u = Set.Iio (a.toReal + δ) ∪ Set.Ico (a.toReal + δ) u := by
      ext y
      simp only [Set.mem_Iio, Set.mem_union, Set.mem_Ico]
      constructor
      · intro hy
        by_cases h : y < a.toReal + δ
        · exact Or.inl h
        · exact Or.inr ⟨not_lt.1 h, hy⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact lt_trans h hru
        · exact h2
    rw [hunion]
    calc ν (Set.Iio (a.toReal + δ) ∪ Set.Ico (a.toReal + δ) u)
        ≤ ν (Set.Iio (a.toReal + δ)) + ν (Set.Ico (a.toReal + δ) u) := measure_union_le _ _
      _ ≤ ν (Set.Iio (a.toReal + δ)) + ν (Set.Icc (a.toReal + δ) u) :=
          add_le_add le_rfl (measure_mono Set.Ico_subset_Icc_self)
      _ < ∞ := ENNReal.add_lt_top.2 ⟨hIio_fin, hband_fin⟩
  · intro hfin
    exact ⟨Set.Iio u, isOpen_Iio.mem_nhds hau, hfin⟩

/-- The notion of singularity at a finite left endpoint is equivalent to finiteness of the mass of
`(-∞, u)`. -/
private lemma finite_singularity_iff (hν : IsTimeChangeMeasure I P ν)
    {a b : EReal} (ha_top : a ≠ ⊤) (ha_bot : a ≠ ⊥)
    (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a b)
    (hclI : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc a b})
    {u : ℝ} (hu : u ∈ interior I) :
    a.toReal ∉ ν.singularitySet ↔ ν (Set.Iio u) < ∞ := by
  have ha_lt_u : a.toReal < u := by
    have huIoo : (u : EReal) ∈ Set.Ioo a b := (mem_interior_iff_coe_mem himg u).1 hu
    have hr : (a.toReal : EReal) = a := EReal.coe_toReal ha_top ha_bot
    rw [← hr] at huIoo
    exact EReal.coe_lt_coe_iff.1 huIoo.1
  have h1 : a.toReal ∉ ν.singularitySet ↔ ∃ U ∈ 𝓝 a.toReal, ν U < ∞ := by
    constructor
    · intro hns
      by_contra hno
      push Not at hno
      exact hns (fun U hU => eq_top_iff.mpr (hno U hU))
    · rintro ⟨U, hU, hlt⟩ hmem
      exact (ne_top_of_lt hlt) (hmem U hU)
  rw [h1]
  exact exists_nhds_measure_lt_top_iff_Iio hν himg hclI ha_top ha_bot hu ha_lt_u

/-- At a finite left endpoint, finiteness of the local first moment is equivalent to finiteness of
the integral of `y - a` on `(-∞, u)`. -/
private lemma local_enorm_iff_Iio_ofReal (hν : IsTimeChangeMeasure I P ν)
    {a b : EReal} (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a b)
    (hclI : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc a b})
    (ha_top : a ≠ ⊤) (ha_bot : a ≠ ⊥) {u : ℝ} (hu : u ∈ interior I) (hau : a.toReal < u) :
    (∃ U ∈ 𝓝 a.toReal, ∫⁻ y in U, ‖y - a.toReal‖ₑ ∂ν < ∞) ↔
      ∫⁻ y in Set.Iio u, ENNReal.ofReal (y - a.toReal) ∂ν < ∞ := by
  let r : ℝ := a.toReal
  have hz : ν (Set.Iio r) = 0 :=
    measure_Iio_left_endpoint_eq_zero hν hclI ha_top ha_bot
  constructor
  · rintro ⟨U, hU, hfinU⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
    let δ : ℝ := min (ε / 2) ((u - r) / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by linarith)
    have hδ1 : δ ≤ ε / 2 := min_le_left _ _
    have hδ2 : δ ≤ (u - r) / 2 := min_le_right _ _
    have hsub : Set.Ioo (r - δ) (r + δ) ⊆ U := by
      intro y hy
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      have h1 : |y - r| < δ := by
        rw [abs_lt]
        constructor <;> linarith [hy.1, hy.2]
      exact lt_of_lt_of_le h1 (by linarith)
    have hB_fin : ∫⁻ y in Set.Ioo (r - δ) (r + δ), ‖y - r‖ₑ ∂ν < ∞ :=
      (lintegral_mono_set hsub).trans_lt hfinU
    have hru : r + δ < u := by linarith
    have hunion : Set.Iio u = Set.Iio (r + δ) ∪ Set.Ico (r + δ) u := by
      ext y
      simp only [Set.mem_Iio, Set.mem_union, Set.mem_Ico]
      constructor
      · intro hy
        by_cases h : y < r + δ
        · exact Or.inl h
        · exact Or.inr ⟨not_lt.1 h, hy⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact lt_trans h hru
        · exact h2
    have hdisj : Disjoint (Set.Iio (r + δ)) (Set.Ico (r + δ) u) :=
      Set.disjoint_left.2 fun y hy1 hy2 => (not_lt_of_ge hy2.1) hy1
    have hB_meas : MeasurableSet (Set.Ioo (r - δ) (r + δ)) := measurableSet_Ioo
    have henorm_meas : Measurable fun y : ℝ => ‖y - r‖ₑ := by
      simp_rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
    have hpoint : ∀ y ∈ Set.Iio (r + δ), ENNReal.ofReal (y - r) ≤
        (Set.Ioo (r - δ) (r + δ)).indicator (fun y : ℝ => ‖y - r‖ₑ) y := by
      intro y hy
      by_cases hyr : r < y
      · have hyB : y ∈ Set.Ioo (r - δ) (r + δ) := ⟨by linarith, hy⟩
        rw [Set.indicator_of_mem hyB, Real.enorm_eq_ofReal_abs, abs_of_pos (by linarith)]
      · have hle : y - r ≤ 0 := sub_nonpos.2 (le_of_not_gt hyr)
        rw [ENNReal.ofReal_of_nonpos hle]
        exact zero_le
    have h1 : ∫⁻ y in Set.Iio (r + δ), ENNReal.ofReal (y - r) ∂ν < ∞ := by
      have hm := setLIntegral_mono (μ := ν) (henorm_meas.indicator hB_meas) hpoint
      have hEq : ∫⁻ y in Set.Iio (r + δ),
            (Set.Ioo (r - δ) (r + δ)).indicator (fun y : ℝ => ‖y - r‖ₑ) y ∂ν =
          ∫⁻ y in Set.Ioo (r - δ) (r + δ), ‖y - r‖ₑ ∂ν := by
        rw [setLIntegral_indicator hB_meas]
        have hBI : Set.Ioo (r - δ) (r + δ) ∩ Set.Iio (r + δ) = Set.Ioo (r - δ) (r + δ) :=
          Set.inter_eq_left.2 fun y hy => hy.2
        rw [hBI]
      rw [hEq] at hm
      exact hm.trans_lt hB_fin
    have hband : (r + δ) ∈ interior I := by
      rw [mem_interior_iff_coe_mem himg]
      have hr : (r : EReal) = a := EReal.coe_toReal ha_top ha_bot
      constructor
      · exact hr ▸ EReal.coe_lt_coe (by linarith : r < r + δ)
      · have huIoo : (u : EReal) ∈ Set.Ioo a b := (mem_interior_iff_coe_mem himg u).1 hu
        exact (EReal.coe_lt_coe hru).trans huIoo.2
    have hband_fin : ν (Set.Icc (r + δ) u) < ∞ :=
      (hν.measure_Icc (r + δ) hband u hu hru).2
    have h2 : ∫⁻ y in Set.Ico (r + δ) u, ENNReal.ofReal (y - r) ∂ν < ∞ := by
      have hm := setLIntegral_mono (μ := ν) (s := Set.Ico (r + δ) u)
        (f := fun y => ENNReal.ofReal (y - r))
        (g := fun _ => ENNReal.ofReal (u - r)) measurable_const
        (fun y hy => ENNReal.ofReal_le_ofReal (by linarith [hy.2]))
      rw [setLIntegral_const] at hm
      refine hm.trans_lt ?_
      have hpos : ENNReal.ofReal (u - r) < ∞ := ENNReal.ofReal_lt_top
      have hIco_le : ν (Set.Ico (r + δ) u) ≤ ν (Set.Icc (r + δ) u) :=
        measure_mono Set.Ico_subset_Icc_self
      refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hpos hband_fin)
      gcongr
    rw [hunion, lintegral_union measurableSet_Ico hdisj]
    exact ENNReal.add_lt_top.2 ⟨h1, h2⟩
  · intro hfin
    refine ⟨Set.Iio u, isOpen_Iio.mem_nhds hau, ?_⟩
    have hdecomp : Set.Iio u = Set.Iio r ∪ Set.Ico r u := by
      ext y
      simp only [Set.mem_Iio, Set.mem_union, Set.mem_Ico]
      constructor
      · intro hy
        by_cases h : y < r
        · exact Or.inl h
        · exact Or.inr ⟨not_lt.1 h, hy⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact lt_trans h hau
        · exact h2
    have hdisj : Disjoint (Set.Iio r) (Set.Ico r u) :=
      Set.disjoint_left.2 fun y hy1 hy2 => (not_lt_of_ge hy2.1) hy1
    rw [hdecomp, lintegral_union measurableSet_Ico hdisj, setLIntegral_measure_zero _ _ hz,
      zero_add]
    have hcongr : ∫⁻ y in Set.Ico r u, ‖y - r‖ₑ ∂ν =
        ∫⁻ y in Set.Ico r u, ENNReal.ofReal (y - r) ∂ν := by
      refine setLIntegral_congr_fun measurableSet_Ico (fun y hy => ?_)
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by linarith [hy.1])]
    rw [hcongr]
    exact (lintegral_mono_set (fun y hy => hy.2)).trans_lt hfin

/-- At a finite left endpoint, accessibility is equivalent to finiteness of the integral of `y - a`
on `(-∞, u)`. -/
private lemma finite_accessible_iff (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν)
    {a b : EReal} (ha_top : a ≠ ⊤) (ha_bot : a ≠ ⊥) (hab : a < b)
    (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a b)
    (hclI : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc a b})
    {u : ℝ} (hu : u ∈ interior I) :
    IsAccessiblePoint I P a ↔ ∫⁻ y in Set.Iio u, ENNReal.ofReal (y - a.toReal) ∂ν < ∞ := by
  have hr : (a.toReal : EReal) = a := EReal.coe_toReal ha_top ha_bot
  have ha_lt_u : a.toReal < u := by
    have huIoo : (u : EReal) ∈ Set.Ioo a b := (mem_interior_iff_coe_mem himg u).1 hu
    rw [← hr] at huIoo
    exact EReal.coe_lt_coe_iff.1 huIoo.1
  have he_cl : a.toReal ∈ closure I \ interior I := by
    constructor
    · rw [hclI, Set.mem_ofPred_eq, Set.mem_Icc, hr]
      exact ⟨le_rfl, hab.le⟩
    · intro hint
      have hmem := (mem_interior_iff_coe_mem himg a.toReal).1 hint
      rw [hr] at hmem
      exact absurd hmem.1 (lt_irrefl a)
  have hbeh := (EdgeBehavior.behavior hP hν he_cl).2
  rw [← hr, hbeh]
  exact local_enorm_iff_Iio_ofReal hν himg hclI ha_top ha_bot hu ha_lt_u

/-- A finite mass of `(-∞, u)` bounds the integral of `y - a` at a finite left endpoint. -/
private lemma moment_Iio_ofReal_lt_top_of_measure
    {a : EReal} {u : ℝ} (hmass : ν (Set.Iio u) < ∞) :
    ∫⁻ y in Set.Iio u, ENNReal.ofReal (y - a.toReal) ∂ν < ∞ := by
  calc ∫⁻ y in Set.Iio u, ENNReal.ofReal (y - a.toReal) ∂ν
      ≤ ∫⁻ y in Set.Iio u, ENNReal.ofReal (u - a.toReal) ∂ν := by
        refine setLIntegral_mono measurable_const (fun y hy => ?_)
        have hy' : y < u := hy
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (u - a.toReal) * ν (Set.Iio u) := setLIntegral_const _ _
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmass

/-- A finite left endpoint is never an entrance boundary. -/
private lemma finite_not_isEntranceBoundary (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν)
    {a b : EReal} (ha_top : a ≠ ⊤) (ha_bot : a ≠ ⊥) (hab : a < b)
    (hcl : closure ((↑) '' I : Set EReal) = Set.Icc a b)
    (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a b)
    (hclI : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc a b})
    {u : ℝ} (hu : u ∈ interior I) :
    ¬ IsEntranceBoundary I P a := by
  intro he
  have hr : (a.toReal : EReal) = a := EReal.coe_toReal ha_top ha_bot
  have huIoo : (u : EReal) ∈ Set.Ioo a b := (mem_interior_iff_coe_mem himg u).1 hu
  have he_lt_u : a < (u : EReal) := huIoo.1
  have ha_lt_u : a.toReal < u := by
    rw [← hr] at he_lt_u
    exact EReal.coe_lt_coe_iff.1 he_lt_u
  have hacc := finite_accessible_iff hP hν ha_top ha_bot hab himg hclI hu
  have hmom_inf : ∫⁻ y in Set.Iio u, ENNReal.ofReal (y - a.toReal) ∂ν = ∞ := by
    have hnot : ¬ ∫⁻ y in Set.Iio u, ENNReal.ofReal (y - a.toReal) ∂ν < ∞ :=
      fun h => he.not_isAccessiblePoint (hacc.mpr h)
    exact not_lt_top_iff.1 hnot
  let y : ℝ := (a.toReal + u) / 2
  have hay : a.toReal < y := by dsimp only [y]; linarith
  have hyu : y < u := by dsimp only [y]; linarith
  have hy_int : y ∈ interior I := by
    rw [mem_interior_iff_coe_mem himg]
    refine ⟨?_, ?_⟩
    · exact hr ▸ EReal.coe_lt_coe hay
    · exact (EReal.coe_lt_coe hyu).trans huIoo.2
  have hy_cl : y ∈ closure I := subset_closure (interior_subset hy_int)
  have ha_cl : a ∈ closure ((↑) '' I : Set EReal) := by
    rw [hcl]
    exact ⟨le_rfl, hab.le⟩
  have hu_cl : (u : EReal) ∈ closure ((↑) '' I : Set EReal) := by
    rw [hcl]
    exact ⟨he_lt_u.le, huIoo.2.le⟩
  have hmean_eq := meanExitTime_eq_lintegral_intervalGreenFunction hP hν
    (a := a) (b := (u : EReal)) (x := y) (Or.inl ⟨ha_cl, hu_cl⟩) hy_cl
    (by rw [← hr]; exact EReal.coe_le_coe_iff.2 hay.le) (EReal.coe_le_coe_iff.2 hyu.le)
  have hmean_inf : meanExitTime P a (u : EReal) y = ∞ := by
    rw [hmean_eq]
    let k : ℝ := 2 * (u - y) / (u - a.toReal)
    have hk_pos : 0 < k := by
      have h1 : 0 < u - a.toReal := by linarith
      have h2 : 0 < u - y := by linarith
      exact div_pos (by positivity) h1
    have hpt : ∀ z ∈ Set.Ioo a.toReal y,
        intervalGreenFunction a (u : EReal) y z =
          ENNReal.ofReal k * ENNReal.ofReal (z - a.toReal) := by
      intro z hz
      have hzy : z < y := hz.2
      have hg : intervalGreenFunction a (u : EReal) y z =
          ENNReal.ofReal (2 * (min y z - a.toReal) * (u - max y z) / (u - a.toReal)) := by
        rw [intervalGreenFunction, ite_eq_right ha_bot, ite_eq_right (EReal.coe_ne_top u),
          EReal.toReal_coe]
      rw [hg, min_eq_right hzy.le, max_eq_left hzy.le]
      have hreal : 2 * (z - a.toReal) * (u - y) / (u - a.toReal) = k * (z - a.toReal) := by
        simp only [k]
        ring
      rw [hreal, ENNReal.ofReal_mul hk_pos.le]
    have hy_mom_inf : ∫⁻ z in Set.Iio y, ENNReal.ofReal (z - a.toReal) ∂ν = ∞ := by
      have hiff := finite_accessible_iff hP hν ha_top ha_bot hab himg hclI hy_int
      have hnot : ¬ ∫⁻ z in Set.Iio y, ENNReal.ofReal (z - a.toReal) ∂ν < ∞ :=
        fun h => he.not_isAccessiblePoint (hiff.mpr h)
      exact not_lt_top_iff.1 hnot
    have hbase : ∫⁻ z in Set.Ioo a.toReal y, ENNReal.ofReal (z - a.toReal) ∂ν = ∞ := by
      have hEq := setLIntegral_eq_of_subset_of_eq_zero (μ := ν)
        (f := fun z : ℝ => ENNReal.ofReal (z - a.toReal))
        (s := Set.Ioo a.toReal y) (t := Set.Iio y)
        measurableSet_Ioo measurableSet_Iio (fun z hz => hz.2) (fun z hz hznot => by
          have hza : ¬ a.toReal < z := fun hlt => hznot ⟨hlt, hz⟩
          exact ENNReal.ofReal_of_nonpos (by linarith [not_lt.1 hza]))
      rw [← hEq]
      exact hy_mom_inf
    have hinside : ∫⁻ z in Set.Ioo a.toReal y,
        intervalGreenFunction a (u : EReal) y z ∂ν = ∞ := by
      rw [setLIntegral_congr_fun measurableSet_Ioo hpt]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
      rw [hbase, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.2 hk_pos)]
    have hIoo_le : ∫⁻ z in Set.Ioo a.toReal y,
        intervalGreenFunction a (u : EReal) y z ∂ν ≤
          ∫⁻ z, intervalGreenFunction a (u : EReal) y z ∂ν :=
      setLIntegral_le_lintegral _ _
    exact top_le_iff.1 (hinside ▸ hIoo_le)
  obtain ⟨C, hC⟩ := EntranceTail.means hP he hu
  have hy_uIoo : (y : EReal) ∈ Set.uIoo (u : EReal) a := by
    rw [Set.uIoo_of_gt he_lt_u]
    exact ⟨hr ▸ EReal.coe_lt_coe hay, EReal.coe_lt_coe hyu⟩
  have hbound := hC y hy_int hy_uIoo
  have hzero_a : P (y : EReal) {w | firstHitTime a w.1 < ⊤} = 0 := by
    by_contra h
    exact he.not_isAccessiblePoint ⟨y, hy_int, h⟩
  have hae_eq : ∀ᵐ w ∂P (y : EReal),
      firstHitTimePair a (u : EReal) w.1 = firstHitTime (u : EReal) w.1 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero_a] with w hw
    have htop : firstHitTime a w.1 = ⊤ := eq_top_iff.mpr (not_lt.mp hw)
    rw [firstHitTimePair, htop, min_eq_right le_top]
  have hmean_le : meanExitTime P a (u : EReal) y ≤ (C : ℝ≥0∞) := by
    rw [meanExitTime]
    have hcongr : ∫⁻ w, timeToENNReal (firstHitTimePair a (u : EReal) w.1) ∂P (y : EReal) =
        ∫⁻ w, timeToENNReal (firstHitTime (u : EReal) w.1) ∂P (y : EReal) :=
      lintegral_congr_ae (hae_eq.mono fun w hw => congrArg timeToENNReal hw)
    rw [hcongr]
    exact hbound
  rw [hmean_inf] at hmean_le
  exact ENNReal.coe_ne_top (top_le_iff.1 hmean_le)

/-- For a continuous real-valued path started at `y`, the exit times of the intervals
`(y - (n+1), x)` increase to the exit time of `(-∞, x)`. -/
private lemma iSup_firstHitTimePair_bot (w : ContinuousPath EReal)
    (hw : ∀ t : ℝ≥0, w.1 t ≠ ⊥ ∧ w.1 t ≠ ⊤) {y x : ℝ} :
    ⨆ n : ℕ, firstHitTimePair ((y - ((n : ℝ) + 1) : ℝ) : EReal) (x : EReal) w.1 =
      firstHitTimePair (⊥ : EReal) (x : EReal) w.1 := by
  have hfin := TimeValues.finite w.1 w.2 hw
  have hbot_top : firstHitTime (⊥ : EReal) w.1 = ⊤ := by
    unfold firstHitTime
    have hset : {t : ℝ≥0 | w.1 t = ⊥} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun t ht => (hw t).1 ht
    rw [hset, Set.image_empty, sInf_empty]
  have hbot_pair : firstHitTimePair (⊥ : EReal) (x : EReal) w.1 = firstHitTime (x : EReal) w.1 := by
    rw [firstHitTimePair, hbot_top, min_eq_right le_top]
  rw [hbot_pair]
  refine le_antisymm (iSup_le fun n => min_le_right _ _) ?_
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1
    (WithTop.lt_top_iff_ne_top.mp (lt_of_lt_of_le hc le_top))
  rw [← hs] at hc ⊢
  have hne : (Set.Icc (0 : ℝ≥0) s).Nonempty := ⟨0, ⟨le_rfl, zero_le⟩⟩
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn hne hfin.1.continuousOn
  let B : ℝ := (w.1 t0).toReal
  have hB : ∀ t ∈ Set.Icc (0 : ℝ≥0) s, B ≤ (w.1 t).toReal := fun t ht => hmin ht
  obtain ⟨n, hn⟩ := exists_nat_gt (y - B)
  have hmn : y - ((n : ℝ) + 1) < B := by
    have hn' : y - B < (n : ℝ) := hn
    linarith
  have hgt : (s : WithTop ℝ≥0) < firstHitTime ((y - ((n : ℝ) + 1) : ℝ) : EReal) w.1 := by
    by_contra hle
    have hle' : firstHitTime ((y - ((n : ℝ) + 1) : ℝ) : EReal) w.1 ≤ (s : WithTop ℝ≥0) :=
      not_lt.1 hle
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1
      (WithTop.lt_top_iff_ne_top.mp (lt_of_le_of_lt hle' (WithTop.coe_lt_top s)))
    have hrτ : firstHitTime ((y - ((n : ℝ) + 1) : ℝ) : EReal) w.1 = (r : WithTop ℝ≥0) := hr.symm
    have hrs : r ≤ s := WithTop.coe_le_coe.1 (hrτ.symm ▸ hle')
    have hval : w.1 r = ((y - ((n : ℝ) + 1) : ℝ) : EReal) :=
      ((firstHitTime_eq_coe_iff w.2 _ r).1 hrτ).1
    have hmem : r ∈ Set.Icc (0 : ℝ≥0) s := ⟨zero_le, hrs⟩
    have hlt : ((y - ((n : ℝ) + 1) : ℝ) : EReal) < w.1 r := by
      rw [← hfin.2 r]
      exact EReal.coe_lt_coe (lt_of_lt_of_le hmn (hB r hmem))
    exact (lt_irrefl _ (hval ▸ hlt))
  have hmin_gt : (s : WithTop ℝ≥0) <
      firstHitTimePair ((y - ((n : ℝ) + 1) : ℝ) : EReal) (x : EReal) w.1 :=
    lt_min hgt hc
  exact hmin_gt.trans_le (le_iSup (fun n : ℕ =>
    firstHitTimePair ((y - ((n : ℝ) + 1) : ℝ) : EReal) (x : EReal) w.1) n)

/-- The Green function of an interval with finite real endpoints. -/
private lemma intervalGreenFunction_coe_left (m x y z : ℝ) :
    intervalGreenFunction (m : EReal) (x : EReal) y z =
      ENNReal.ofReal (2 * (min y z - m) * (x - max y z) / (x - m)) := by
  rw [intervalGreenFunction, ite_eq_right (EReal.coe_ne_bot m),
    ite_eq_right (EReal.coe_ne_top x), EReal.toReal_coe, EReal.toReal_coe]

/-- The Green function of the interval `(-∞, x)`. -/
private lemma intervalGreenFunction_coe_bot (x y z : ℝ) :
    intervalGreenFunction (⊥ : EReal) (x : EReal) y z =
      ENNReal.ofReal (2 * (x - max y z)) := by
  simp [intervalGreenFunction]

/-- The Green function of `(m, x)` decreases with `m`. -/
private lemma intervalGreenFunction_coe_mono {m₁ m₂ x y z : ℝ} (hm : m₂ ≤ m₁) (hm₁y : m₁ < y)
    (hxy : y < x) :
    intervalGreenFunction (m₁ : EReal) (x : EReal) y z ≤
      intervalGreenFunction (m₂ : EReal) (x : EReal) y z := by
  rw [intervalGreenFunction_coe_left, intervalGreenFunction_coe_left]
  let c : ℝ := min y z
  let d : ℝ := max y z
  have hc : c < x := lt_of_le_of_lt (min_le_left y z) hxy
  have hden1 : 0 < x - m₁ := by linarith
  have hden2 : 0 < x - m₂ := by linarith
  by_cases hz : z < x
  · refine ENNReal.ofReal_le_ofReal ?_
    have hd : d < x := max_lt hxy hz
    have hpos : 0 < x - d := by linarith
    have hfrac : (c - m₁) / (x - m₁) ≤ (c - m₂) / (x - m₂) := by
      rw [div_le_div_iff₀ hden1 hden2]
      have hdiff : (c - m₂) * (x - m₁) - (c - m₁) * (x - m₂) = (m₁ - m₂) * (x - c) := by ring
      have h1 : 0 ≤ (m₁ - m₂) * (x - c) := by
        have h1' : 0 ≤ m₁ - m₂ := by linarith
        have h2' : 0 ≤ x - c := by linarith
        positivity
      linarith
    calc 2 * (c - m₁) * (x - d) / (x - m₁)
        = (2 * (x - d)) * ((c - m₁) / (x - m₁)) := by
          field_simp [hden1.ne']
      _ ≤ (2 * (x - d)) * ((c - m₂) / (x - m₂)) := by
          exact mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 2 * (c - m₂) * (x - d) / (x - m₂) := by
          field_simp [hden2.ne']
  · have hzx : x ≤ z := le_of_not_gt hz
    have hd_eq : d = z := max_eq_right (by linarith : y ≤ z)
    have hc_eq : c = y := min_eq_left (lt_of_lt_of_le hxy hzx).le
    have hnonpos1 : 2 * (c - m₁) * (x - d) / (x - m₁) ≤ 0 := by
      have hxd : x - d ≤ 0 := by linarith
      have hpos : 0 ≤ 2 * (c - m₁) := by
        rw [hc_eq]; linarith
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hpos hxd) hden1.le
    have hnonpos2 : 2 * (c - m₂) * (x - d) / (x - m₂) ≤ 0 := by
      have hxd : x - d ≤ 0 := by linarith
      have hpos : 0 ≤ 2 * (c - m₂) := by
        rw [hc_eq]; linarith
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hpos hxd) hden2.le
    rw [ENNReal.ofReal_of_nonpos hnonpos1, ENNReal.ofReal_of_nonpos hnonpos2]

/-- The Green functions of `(y - (n+1), x)` tend to that of `(-∞, x)`. -/
private lemma intervalGreenFunction_coe_tendsto {x y z : ℝ} (hyx : y < x) :
    Tendsto (fun n : ℕ => intervalGreenFunction ((y - ((n : ℝ) + 1) : ℝ) : EReal) (x : EReal) y z)
      atTop (𝓝 (intervalGreenFunction (⊥ : EReal) (x : EReal) y z)) := by
  have hEq : (fun n : ℕ => intervalGreenFunction ((y - ((n : ℝ) + 1) : ℝ) : EReal) (x : EReal) y z) =
      fun n : ℕ => ENNReal.ofReal
        (2 * (min y z - (y - ((n : ℝ) + 1))) * (x - max y z) / (x - (y - ((n : ℝ) + 1)))) := by
    funext n
    rw [intervalGreenFunction_coe_left]
  rw [hEq, intervalGreenFunction_coe_bot]
  refine ENNReal.tendsto_ofReal ?_
  have hshift : Tendsto (fun n : ℕ => (n : ℝ) + 1 + (x - y)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hden : Tendsto (fun n : ℕ => x - (y - ((n : ℝ) + 1))) atTop atTop := by
    refine hshift.congr fun n => ?_
    ring
  have hne : ∀ n : ℕ, x - (y - ((n : ℝ) + 1)) ≠ 0 := by
    intro n
    have := n.cast_nonneg (α := ℝ)
    linarith
  have hratio : Tendsto (fun n : ℕ =>
      (min y z - (y - ((n : ℝ) + 1))) / (x - (y - ((n : ℝ) + 1)))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ =>
        (min y z - x) / (x - (y - ((n : ℝ) + 1)))) atTop (𝓝 0) :=
      hden.const_div_atTop (min y z - x)
    have h1 : Tendsto (fun n : ℕ =>
        1 + (min y z - x) / (x - (y - ((n : ℝ) + 1)))) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add h0
    rw [add_zero] at h1
    refine h1.congr fun n => ?_
    field_simp [hne n]
    ring
  have hmul := hratio.const_mul (2 * (x - max y z))
  rw [mul_one] at hmul
  refine hmul.congr fun n => ?_
  field_simp [hne n]

/-- The mean exit time from `(⊥, x)` started at `y` is the integral of the Green function of
`(-∞, x)`. -/
private lemma meanExitTime_bot_eq_lintegral_intervalGreenFunction (hP : IsRegularDiffusion I P)
    (hν : IsTimeChangeMeasure I P ν) {b : EReal}
    (himg : ((↑) '' interior I : Set EReal) = Set.Ioo (⊥ : EReal) b)
    {x y : ℝ} (hx : x ∈ interior I) (hyx : y < x) :
    meanExitTime P (⊥ : EReal) (x : EReal) y =
      ∫⁻ z, intervalGreenFunction (⊥ : EReal) (x : EReal) y z ∂ν := by
  obtain ⟨e, he⟩ := TimeValues.time_iso
  have hmono_time : Monotone timeToENNReal := fun a b hab => by
    rw [← he a, ← he b]
    exact e.monotone hab
  have hmap_sup (f : ℕ → WithTop ℝ≥0) :
      timeToENNReal (⨆ n, f n) = ⨆ n, timeToENNReal (f n) := by
    rw [← he (⨆ n, f n)]
    exact (e.map_iSup f).trans (iSup_congr fun n => he (f n))
  have hy_int : y ∈ interior I := by
    rw [mem_interior_iff_coe_mem himg]
    have hxIoo : (x : EReal) ∈ Set.Ioo (⊥ : EReal) b := (mem_interior_iff_coe_mem himg x).1 hx
    exact ⟨EReal.bot_lt_coe y, (EReal.coe_lt_coe hyx).trans hxIoo.2⟩
  have hy_cl : y ∈ closure I := subset_closure (interior_subset hy_int)
  have hreal_ae : ∀ᵐ ω ∂P (y : EReal), ∀ t : ℝ≥0, ω.1 t ≠ ⊥ ∧ ω.1 t ≠ ⊤ :=
    ae_real_of_mem_closure hP hν hy_cl
  have h0_ae : ∀ᵐ ω ∂P (y : EReal), ω.1 0 = (y : EReal) := hP.ae_eval_zero (y : EReal)
  have hsup_ae : ∀ᵐ ω ∂P (y : EReal),
      timeToENNReal (firstHitTimePair (⊥ : EReal) (x : EReal) ω.1) =
        ⨆ n : ℕ, timeToENNReal (firstHitTimePair ((y - ((n : ℝ) + 1) : ℝ) : EReal) (x : EReal) ω.1) := by
    filter_upwards [hreal_ae] with ω hω
    rw [← hmap_sup]
    congr 1
    exact (iSup_firstHitTimePair_bot ω hω).symm
  have hmono_ae : ∀ᵐ ω ∂P (y : EReal), Monotone fun n : ℕ =>
      timeToENNReal (firstHitTimePair ((y - ((n : ℝ) + 1) : ℝ) : EReal) (x : EReal) ω.1) := by
    filter_upwards [h0_ae, hreal_ae] with ω h0 hω n k hnk
    apply hmono_time
    have hnk' : (n : ℝ) ≤ k := Nat.cast_le.2 hnk
    have hmk_le : y - ((k : ℝ) + 1) ≤ y - ((n : ℝ) + 1) := by linarith
    have hmn_le_y : y - ((n : ℝ) + 1) ≤ y := by linarith
    have hmk_le_y : y - ((k : ℝ) + 1) ≤ y := by linarith
    have hmem : ((y - ((n : ℝ) + 1) : ℝ) : EReal) ∈
        Set.uIcc (ω.1 0) ((y - ((k : ℝ) + 1) : ℝ) : EReal) := by
      rw [h0, Set.uIcc_of_ge (EReal.coe_le_coe_iff.2 hmk_le_y), Set.mem_Icc]
      exact ⟨EReal.coe_le_coe_iff.2 hmk_le, EReal.coe_le_coe_iff.2 hmn_le_y⟩
    have hcross := HitEvents.cross ω hmem
    exact min_le_min hcross le_rfl
  have hmeas : ∀ n : ℕ, AEMeasurable (fun ω : ContinuousPath EReal =>
      timeToENNReal (firstHitTimePair ((y - ((n : ℝ) + 1) : ℝ) : EReal) (x : EReal) ω.1))
      (P (y : EReal)) :=
    fun n => (Internal.Feller.measurable_timeToENNReal_comp fun t =>
      (HitEvents.hit_pair ((y - ((n : ℝ) + 1) : ℝ) : EReal) (x : EReal)).measurable'
        measurableSet_Ioi).aemeasurable
  have hgreen : ∀ n : ℕ, meanExitTime P ((y - ((n : ℝ) + 1) : ℝ) : EReal) (x : EReal) y =
      ∫⁻ z, intervalGreenFunction ((y - ((n : ℝ) + 1) : ℝ) : EReal) (x : EReal) y z ∂ν := by
    intro n
    let m : ℝ := y - ((n : ℝ) + 1)
    have hm_int : m ∈ interior I := by
      rw [mem_interior_iff_coe_mem himg]
      have hxIoo : (x : EReal) ∈ Set.Ioo (⊥ : EReal) b := (mem_interior_iff_coe_mem himg x).1 hx
      exact ⟨EReal.bot_lt_coe m, (EReal.coe_lt_coe (by dsimp only [m]; linarith)).trans hxIoo.2⟩
    have hm_cl : (m : EReal) ∈ closure ((↑) '' I : Set EReal) :=
      subset_closure ⟨m, interior_subset hm_int, rfl⟩
    have hx_cl : (x : EReal) ∈ closure ((↑) '' I : Set EReal) :=
      subset_closure ⟨x, interior_subset hx, rfl⟩
    have hm_le_y : (m : EReal) ≤ (y : EReal) :=
      EReal.coe_le_coe_iff.2 (by dsimp only [m]; linarith)
    have hy_le_x : (y : EReal) ≤ (x : EReal) := EReal.coe_le_coe_iff.2 hyx.le
    exact meanExitTime_eq_lintegral_intervalGreenFunction hP hν (Or.inl ⟨hm_cl, hx_cl⟩)
      (subset_closure (interior_subset hy_int)) hm_le_y hy_le_x
  have hGmeas : ∀ n : ℕ, Measurable fun z : ℝ =>
      intervalGreenFunction ((y - ((n : ℝ) + 1) : ℝ) : EReal) (x : EReal) y z := by
    intro n
    have hcont : Continuous fun z : ℝ =>
        2 * (min y z - (y - ((n : ℝ) + 1))) * (x - max y z) / (x - (y - ((n : ℝ) + 1))) := by
      fun_prop
    have hEq : (fun z : ℝ => intervalGreenFunction ((y - ((n : ℝ) + 1) : ℝ) : EReal) (x : EReal) y z) =
        fun z => ENNReal.ofReal
          (2 * (min y z - (y - ((n : ℝ) + 1))) * (x - max y z) / (x - (y - ((n : ℝ) + 1)))) := by
      funext z
      rw [intervalGreenFunction_coe_left]
    rw [hEq]
    exact (ENNReal.continuous_ofReal.comp hcont).measurable
  have hGmono : Monotone fun n : ℕ => fun z : ℝ =>
      intervalGreenFunction ((y - ((n : ℝ) + 1) : ℝ) : EReal) (x : EReal) y z := by
    intro n k hnk z
    have hnk' : (n : ℝ) ≤ k := Nat.cast_le.2 hnk
    have hmk_le : y - ((k : ℝ) + 1) ≤ y - ((n : ℝ) + 1) := by linarith
    have hmn_lt : y - ((n : ℝ) + 1) < y := by linarith
    exact intervalGreenFunction_coe_mono hmk_le hmn_lt hyx
  have hGlim : ∀ z : ℝ,
      (⨆ n : ℕ, intervalGreenFunction ((y - ((n : ℝ) + 1) : ℝ) : EReal) (x : EReal) y z) =
        intervalGreenFunction (⊥ : EReal) (x : EReal) y z := by
    intro z
    have hmono_z : Monotone fun n : ℕ =>
        intervalGreenFunction ((y - ((n : ℝ) + 1) : ℝ) : EReal) (x : EReal) y z :=
      fun n k hnk => hGmono hnk z
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_z) (intervalGreenFunction_coe_tendsto hyx)
  calc meanExitTime P (⊥ : EReal) (x : EReal) y
      = ∫⁻ ω, timeToENNReal (firstHitTimePair (⊥ : EReal) (x : EReal) ω.1) ∂P (y : EReal) := rfl
    _ = ∫⁻ ω, ⨆ n : ℕ,
          timeToENNReal (firstHitTimePair ((y - ((n : ℝ) + 1) : ℝ) : EReal) (x : EReal) ω.1)
          ∂P (y : EReal) := lintegral_congr_ae hsup_ae
    _ = ⨆ n : ℕ, ∫⁻ ω,
          timeToENNReal (firstHitTimePair ((y - ((n : ℝ) + 1) : ℝ) : EReal) (x : EReal) ω.1)
          ∂P (y : EReal) := lintegral_iSup' hmeas hmono_ae
    _ = ⨆ n : ℕ, ∫⁻ z,
          intervalGreenFunction ((y - ((n : ℝ) + 1) : ℝ) : EReal) (x : EReal) y z ∂ν :=
        iSup_congr fun n => hgreen n
    _ = ∫⁻ z, ⨆ n : ℕ,
          intervalGreenFunction ((y - ((n : ℝ) + 1) : ℝ) : EReal) (x : EReal) y z ∂ν :=
        (lintegral_iSup hGmeas hGmono).symm
    _ = ∫⁻ z, intervalGreenFunction (⊥ : EReal) (x : EReal) y z ∂ν :=
        lintegral_congr hGlim

/-- At the bottom endpoint, finiteness of the integral of `-z` and of `u - z` on `(-∞, u)` are
equivalent. -/
private lemma lintegral_neg_iff_sub (hν : IsTimeChangeMeasure I P ν) {b : EReal}
    (himg : ((↑) '' interior I : Set EReal) = Set.Ioo (⊥ : EReal) b)
    {u : ℝ} (hu : u ∈ interior I) :
    (∫⁻ z in Set.Iio u, ENNReal.ofReal (-z) ∂ν < ∞) ↔
      (∫⁻ z in Set.Iio u, ENNReal.ofReal (u - z) ∂ν < ∞) := by
  have hu_b : (u : EReal) < b := ((mem_interior_iff_coe_mem himg u).1 hu).2
  have mem_int : ∀ t : ℝ, t < u → t ∈ interior I := fun t ht =>
    (mem_interior_iff_coe_mem himg t).2
      ⟨EReal.bot_lt_coe t, (EReal.coe_lt_coe ht).trans hu_b⟩
  rcases le_total u 0 with hu0 | hu0
  · -- `u ≤ 0`
    constructor
    · intro hneg
      refine (setLIntegral_mono' (μ := ν) measurableSet_Iio (fun z hz => ?_)).trans_lt hneg
      exact ENNReal.ofReal_le_ofReal (by linarith [show z < u from hz])
    · intro hsub
      let v : ℝ := 2 * u - 1
      have hvu : v < u := by dsimp only [v]; linarith
      have hv : v ∈ interior I := mem_int v hvu
      have hsplit : Set.Iio u = Set.Iio v ∪ Set.Ico v u := by
        ext z
        simp only [Set.mem_Iio, Set.mem_union, Set.mem_Ico]
        constructor
        · intro hz
          by_cases h : z < v
          · exact Or.inl h
          · exact Or.inr ⟨not_lt.1 h, hz⟩
        · rintro (h | ⟨h1, h2⟩)
          · exact lt_trans h hvu
          · exact h2
      have hdisj : Disjoint (Set.Iio v) (Set.Ico v u) :=
        Set.disjoint_left.2 fun z hz1 hz2 => (not_lt_of_ge hz2.1) hz1
      rw [hsplit, lintegral_union measurableSet_Ico hdisj]
      refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
      · have hmono : ∀ z ∈ Set.Iio v,
            ENNReal.ofReal (-z) ≤ ENNReal.ofReal 2 * ENNReal.ofReal (u - z) := by
          intro z hz
          have hz' : z < 2 * u - 1 := hz
          have hle : -z ≤ 2 * (u - z) := by linarith
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          exact ENNReal.ofReal_le_ofReal hle
        have hm := setLIntegral_mono' (μ := ν) measurableSet_Iio hmono
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne] at hm
        refine hm.trans_lt ?_
        have hle : ∫⁻ z in Set.Iio v, ENNReal.ofReal (u - z) ∂ν ≤
            ∫⁻ z in Set.Iio u, ENNReal.ofReal (u - z) ∂ν :=
          lintegral_mono_set (fun z hz => lt_trans hz hvu)
        exact lt_of_le_of_lt (by gcongr) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsub)
      · have hmono : ∀ z ∈ Set.Ico v u,
            ENNReal.ofReal (-z) ≤ ENNReal.ofReal (-v) := by
          intro z hz
          exact ENNReal.ofReal_le_ofReal (by linarith [hz.1])
        have hm := setLIntegral_mono' (μ := ν) measurableSet_Ico hmono
        rw [setLIntegral_const] at hm
        have hIcc_fin : ν (Set.Icc v u) < ∞ := (hν.measure_Icc v hv u hu hvu).2
        have hIco_le : ν (Set.Ico v u) ≤ ν (Set.Icc v u) :=
          measure_mono Set.Ico_subset_Icc_self
        exact lt_of_le_of_lt (hm.trans (mul_le_mul_right hIco_le _))
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIcc_fin)
  · -- `0 < u`
    let v : ℝ := -1
    have hvu : v < u := by dsimp only [v]; linarith
    have hv : v ∈ interior I := mem_int v hvu
    have hsplit : Set.Iio u = Set.Iio v ∪ Set.Ico v u := by
      ext z
      simp only [Set.mem_Iio, Set.mem_union, Set.mem_Ico]
      constructor
      · intro hz
        by_cases h : z < v
        · exact Or.inl h
        · exact Or.inr ⟨not_lt.1 h, hz⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact lt_trans h hvu
        · exact h2
    have hdisj : Disjoint (Set.Iio v) (Set.Ico v u) :=
      Set.disjoint_left.2 fun z hz1 hz2 => (not_lt_of_ge hz2.1) hz1
    have hIcc_fin : ν (Set.Icc v u) < ∞ := (hν.measure_Icc v hv u hu hvu).2
    constructor
    · intro hneg
      rw [hsplit, lintegral_union measurableSet_Ico hdisj] at hneg
      rw [hsplit, lintegral_union measurableSet_Ico hdisj]
      refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
      · have hmono : ∀ z ∈ Set.Iio v,
            ENNReal.ofReal (u - z) ≤ ENNReal.ofReal (u + 1) * ENNReal.ofReal (-z) := by
          intro z hz
          have hz' : z < -1 := hz
          have hle : u - z ≤ (u + 1) * (-z) := by nlinarith [show (0 : ℝ) < -z by linarith]
          rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ u + 1)]
          exact ENNReal.ofReal_le_ofReal hle
        have hm := setLIntegral_mono' (μ := ν) measurableSet_Iio hmono
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne] at hm
        have hfin_v : ∫⁻ z in Set.Iio v, ENNReal.ofReal (-z) ∂ν < ∞ :=
          (ENNReal.add_lt_top.1 hneg).1
        refine hm.trans_lt ?_
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_v
      · have hmono : ∀ z ∈ Set.Ico v u,
            ENNReal.ofReal (u - z) ≤ ENNReal.ofReal (u + 1) := by
          intro z hz
          exact ENNReal.ofReal_le_ofReal (by linarith [hz.1])
        have hm := setLIntegral_mono' (μ := ν) measurableSet_Ico hmono
        rw [setLIntegral_const] at hm
        have hIco_le : ν (Set.Ico v u) ≤ ν (Set.Icc v u) :=
          measure_mono Set.Ico_subset_Icc_self
        exact lt_of_le_of_lt (hm.trans (mul_le_mul_right hIco_le _))
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIcc_fin)
    · intro hsub
      rw [hsplit, lintegral_union measurableSet_Ico hdisj] at hsub
      rw [hsplit, lintegral_union measurableSet_Ico hdisj]
      refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
      · refine lt_of_le_of_lt (setLIntegral_mono' (μ := ν) (s := Set.Iio v)
          (f := fun z : ℝ => ENNReal.ofReal (-z))
          (g := fun z : ℝ => ENNReal.ofReal (u - z)) measurableSet_Iio (fun z hz => ?_)) ?_
        · have hz' : z < -1 := hz
          exact ENNReal.ofReal_le_ofReal (by linarith : -z ≤ u - z)
        · have hsub_u : ∫⁻ z in Set.Iio u, ENNReal.ofReal (u - z) ∂ν < ∞ := by
            rw [hsplit, lintegral_union measurableSet_Ico hdisj]
            exact hsub
          exact lt_of_le_of_lt (lintegral_mono_set (fun z hz => lt_trans hz hvu)) hsub_u
      · have hmono : ∀ z ∈ Set.Ico v u,
            ENNReal.ofReal (-z) ≤ ENNReal.ofReal 1 := by
          intro z hz
          dsimp only [v] at hz
          exact ENNReal.ofReal_le_ofReal (by linarith [hz.1])
        have hm := setLIntegral_mono' (μ := ν) measurableSet_Ico hmono
        rw [setLIntegral_const, ENNReal.ofReal_one, one_mul] at hm
        have hIco_le : ν (Set.Ico v u) ≤ ν (Set.Icc v u) :=
          measure_mono Set.Ico_subset_Icc_self
        exact lt_of_le_of_lt (hm.trans hIco_le) hIcc_fin

/-- If `u ≤ v`, finiteness of the integral of `-z` on `Iio u` implies finiteness on `Iio v`. -/
private lemma lintegral_neg_lt_top_of_le (hν : IsTimeChangeMeasure I P ν) {u v : ℝ}
    (hu : u ∈ interior I) (hv : v ∈ interior I) (huv : u ≤ v)
    (hfin : ∫⁻ z in Set.Iio u, ENNReal.ofReal (-z) ∂ν < ∞) :
    ∫⁻ z in Set.Iio v, ENNReal.ofReal (-z) ∂ν < ∞ := by
  have hsplit : Set.Iio v = Set.Iio u ∪ Set.Ico u v := by
    ext z
    simp only [Set.mem_Iio, Set.mem_union, Set.mem_Ico]
    constructor
    · intro hz
      by_cases h : z < u
      · exact Or.inl h
      · exact Or.inr ⟨not_lt.1 h, hz⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact lt_of_lt_of_le h huv
      · exact h2
  have hdisj : Disjoint (Set.Iio u) (Set.Ico u v) :=
    Set.disjoint_left.2 fun z hz1 hz2 => (not_lt_of_ge hz2.1) hz1
  rw [hsplit, lintegral_union measurableSet_Ico hdisj]
  refine ENNReal.add_lt_top.2 ⟨hfin, ?_⟩
  by_cases huv' : u < v
  · have hIcc_fin : ν (Set.Icc u v) < ∞ := (hν.measure_Icc u hu v hv huv').2
    have hmono : ∀ z ∈ Set.Ico u v, ENNReal.ofReal (-z) ≤ ENNReal.ofReal (-u) := by
      intro z hz
      exact ENNReal.ofReal_le_ofReal (by linarith [hz.1])
    have hm := setLIntegral_mono' (μ := ν) measurableSet_Ico hmono
    rw [setLIntegral_const] at hm
    have hIco_le : ν (Set.Ico u v) ≤ ν (Set.Icc u v) :=
      measure_mono Set.Ico_subset_Icc_self
    exact lt_of_le_of_lt (hm.trans (mul_le_mul_right hIco_le _))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIcc_fin)
  · have huv_eq : u = v := le_antisymm huv (le_of_not_gt huv')
    subst huv_eq
    have hempty : Set.Ico u u = ∅ := by
      ext z
      simp only [Set.mem_Ico, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      exact fun h => h
    rw [hempty, setLIntegral_empty]
    exact ENNReal.zero_lt_top

/-- Finiteness of the integral of `-z` on `(-∞, u)` does not depend on the interior point `u`. -/
private lemma lintegral_neg_congr (hν : IsTimeChangeMeasure I P ν) {u v : ℝ}
    (hu : u ∈ interior I) (hv : v ∈ interior I) :
    (∫⁻ z in Set.Iio u, ENNReal.ofReal (-z) ∂ν < ∞) ↔
      (∫⁻ z in Set.Iio v, ENNReal.ofReal (-z) ∂ν < ∞) := by
  rcases le_total u v with huv | hvu
  · exact ⟨lintegral_neg_lt_top_of_le hν hu hv huv,
      fun h => lt_of_le_of_lt (lintegral_mono_set (fun z hz => lt_of_lt_of_le hz huv)) h⟩
  · exact ⟨fun h => lt_of_le_of_lt (lintegral_mono_set (fun z hz => lt_of_lt_of_le hz hvu)) h,
      lintegral_neg_lt_top_of_le hν hv hu hvu⟩

/-- An entrance boundary at `⊥` has a finite integral of `-z` on `(-∞, u)`. -/
private lemma bottom_entrance_moment_finite (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν)
    {b : EReal} (himg : ((↑) '' interior I : Set EReal) = Set.Ioo (⊥ : EReal) b)
    {u : ℝ} (hu : u ∈ interior I) (he : IsEntranceBoundary I P (⊥ : EReal)) :
    ∫⁻ z in Set.Iio u, ENNReal.ofReal (-z) ∂ν < ∞ := by
  have hu_b : (u : EReal) < b := ((mem_interior_iff_coe_mem himg u).1 hu).2
  obtain ⟨C, hC⟩ := EntranceTail.means hP he hu
  let y : ℕ → ℝ := fun n => u - ((n : ℝ) + 1)
  have hyn_lt : ∀ n, y n < u := fun n => by dsimp only [y]; linarith
  have hyn_int : ∀ n, y n ∈ interior I := fun n =>
    (mem_interior_iff_coe_mem himg (y n)).2
      ⟨EReal.bot_lt_coe (y n), (EReal.coe_lt_coe (hyn_lt n)).trans hu_b⟩
  have huy : ∀ n, (y n : EReal) ∈ Set.uIoo (u : EReal) (⊥ : EReal) := by
    intro n
    rw [Set.uIoo_of_gt (EReal.bot_lt_coe u)]
    exact ⟨EReal.bot_lt_coe (y n), EReal.coe_lt_coe (hyn_lt n)⟩
  have hmean_le : ∀ n, meanExitTime P (⊥ : EReal) (u : EReal) (y n) ≤ (C : ℝ≥0∞) := by
    intro n
    have hzero_a : P (y n : EReal) {ω | firstHitTime (⊥ : EReal) ω.1 < ⊤} = 0 := by
      by_contra h
      exact he.not_isAccessiblePoint ⟨y n, hyn_int n, h⟩
    have hae : ∀ᵐ ω ∂P (y n : EReal),
        firstHitTimePair (⊥ : EReal) (u : EReal) ω.1 = firstHitTime (u : EReal) ω.1 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero_a] with ω hω
      have htop : firstHitTime (⊥ : EReal) ω.1 = ⊤ := eq_top_iff.mpr (not_lt.mp hω)
      rw [firstHitTimePair, htop, min_eq_right le_top]
    rw [meanExitTime]
    have hcongr : ∫⁻ ω, timeToENNReal (firstHitTimePair (⊥ : EReal) (u : EReal) ω.1)
          ∂P (y n : EReal) =
        ∫⁻ ω, timeToENNReal (firstHitTime (u : EReal) ω.1) ∂P (y n : EReal) :=
      lintegral_congr_ae (hae.mono fun ω hω => congrArg timeToENNReal hω)
    rw [hcongr]
    exact hC (y n) (hyn_int n) (huy n)
  have hgreen_le : ∀ n, ∫⁻ z, intervalGreenFunction (⊥ : EReal) (u : EReal) (y n) z ∂ν ≤
      (C : ℝ≥0∞) := by
    intro n
    rw [← meanExitTime_bot_eq_lintegral_intervalGreenFunction hP hν himg hu (hyn_lt n)]
    exact hmean_le n
  have hpart : ∀ n, ∫⁻ z in Set.Ioo (y n) u, ENNReal.ofReal (2 * (u - z)) ∂ν ≤
      (C : ℝ≥0∞) := by
    intro n
    have heq : ∫⁻ z in Set.Ioo (y n) u, ENNReal.ofReal (2 * (u - z)) ∂ν =
        ∫⁻ z in Set.Ioo (y n) u, intervalGreenFunction (⊥ : EReal) (u : EReal) (y n) z ∂ν := by
      refine setLIntegral_congr_fun measurableSet_Ioo (fun z hz => ?_)
      rw [intervalGreenFunction_coe_bot]
      have hmax : max (y n) z = z := max_eq_right hz.1.le
      rw [hmax]
    rw [heq]
    exact le_trans (setLIntegral_le_lintegral _ _) (hgreen_le n)
  have hS_mono : Monotone fun n : ℕ => Set.Ioo (y n) u := by
    intro m n hmn z hz
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    refine ⟨?_, hz.2⟩
    have : u - ((n : ℝ) + 1) ≤ u - ((m : ℝ) + 1) := by linarith
    linarith [hz.1]
  have hdir : Directed (· ⊆ ·) fun n : ℕ => Set.Ioo (y n) u := by
    intro m n
    exact ⟨max m n, hS_mono (le_max_left m n), hS_mono (le_max_right m n)⟩
  have huniv : (⋃ n : ℕ, Set.Ioo (y n) u) = Set.Iio u := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_Iio]
    constructor
    · rintro ⟨n, hzn, hzu⟩
      exact hzu
    · intro hzu
      obtain ⟨n, hn⟩ := exists_nat_gt (u - z)
      refine ⟨n, ?_, hzu⟩
      have hn' : u - z < (n : ℝ) := hn
      dsimp only [y]
      linarith
  have hmom2 : ∫⁻ z in Set.Iio u, ENNReal.ofReal (2 * (u - z)) ∂ν ≤ (C : ℝ≥0∞) := by
    rw [← huniv]
    rw [setLIntegral_iUnion_of_directed (fun z : ℝ => ENNReal.ofReal (2 * (u - z))) hdir]
    exact iSup_le hpart
  have heq2 : ∫⁻ z in Set.Iio u, ENNReal.ofReal (2 * (u - z)) ∂ν =
      ENNReal.ofReal 2 * ∫⁻ z in Set.Iio u, ENNReal.ofReal (u - z) ∂ν := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
    exact setLIntegral_congr_fun measurableSet_Iio (fun z hz => by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)])
  have hprod_fin : ENNReal.ofReal 2 * ∫⁻ z in Set.Iio u, ENNReal.ofReal (u - z) ∂ν < ∞ := by
    rw [← heq2]
    exact lt_of_le_of_lt hmom2 ENNReal.coe_lt_top
  have hsub_fin : ∫⁻ z in Set.Iio u, ENNReal.ofReal (u - z) ∂ν < ∞ := by
    rcases ENNReal.mul_lt_top_iff.1 hprod_fin with ⟨_, h⟩ | h0 | htop
    · exact h
    · exact absurd h0 (ENNReal.ofReal_ne_zero_iff.2 (by norm_num))
    · rw [htop]
      exact ENNReal.zero_lt_top
  exact (lintegral_neg_iff_sub hν himg hu).2 hsub_fin

/-- A finite integral of `-z` on `(-∞, u)` makes `⊥` an entrance boundary. -/
private lemma bottom_moment_finite_entrance (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν)
    {b : EReal} (himg : ((↑) '' interior I : Set EReal) = Set.Ioo (⊥ : EReal) b)
    (hends : intervalEndpoints I = {(⊥ : EReal), b})
    {u : ℝ} (hu : u ∈ interior I)
    (hmom : ∫⁻ z in Set.Iio u, ENNReal.ofReal (-z) ∂ν < ∞) :
    IsEntranceBoundary I P (⊥ : EReal) := by
  have := hP.isMarkovKernel
  refine ⟨?_, not_isAccessiblePoint_bot hP hν, ?_⟩
  · rw [hends]
    simp
  · intro x hx
    have hx_b : (x : EReal) < b := ((mem_interior_iff_coe_mem himg x).1 hx).2
    have hx_mom : ∫⁻ z in Set.Iio x, ENNReal.ofReal (-z) ∂ν < ∞ :=
      (lintegral_neg_congr hν hu hx).1 hmom
    have hx_sub : ∫⁻ z in Set.Iio x, ENNReal.ofReal (x - z) ∂ν < ∞ :=
      (lintegral_neg_iff_sub hν himg hx).1 hx_mom
    let K : ℝ≥0∞ := ENNReal.ofReal 2 * ∫⁻ z in Set.Iio x, ENNReal.ofReal (x - z) ∂ν
    have hK_fin : K < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx_sub
    let c : ℝ≥0 := K.toNNReal
    have hK_eq : (c : ℝ≥0∞) = K := ENNReal.coe_toNNReal hK_fin.ne
    let r : ℝ≥0 := 2 * (c + 1)
    have hr_pos : 0 < r := by dsimp only [r]; positivity
    have hK_div_le : K / (r : ℝ≥0∞) ≤ 1 / 2 := by
      rw [← hK_eq]
      have hmul : (c : ℝ≥0∞) ≤ (1 / 2 : ℝ≥0∞) * (r : ℝ≥0∞) := by
        have hr_cast : (r : ℝ≥0∞) = 2 * ((c : ℝ≥0∞) + 1) := by
          dsimp only [r]
          push_cast
          ring
        have hhalf : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
          rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
        rw [hr_cast, ← mul_assoc, hhalf, one_mul]
        exact le_add_right le_rfl
      exact ENNReal.div_le_of_le_mul hmul
    have hpos : (0 : ℝ≥0∞) < 1 - K / (r : ℝ≥0∞) := by
      have hle : (1 / 2 : ℝ≥0∞) ≤ 1 - K / (r : ℝ≥0∞) := by
        have := tsub_le_tsub_left hK_div_le (1 : ℝ≥0∞)
        simpa using this
      exact lt_of_lt_of_le (by norm_num) hle
    have mem_int : ∀ y : ℝ, y < x → y ∈ interior I := fun y hyx =>
      (mem_interior_iff_coe_mem himg y).2
        ⟨EReal.bot_lt_coe y, (EReal.coe_lt_coe hyx).trans hx_b⟩
    have hmean_bound : ∀ y : ℝ, y < x → meanExitTime P (⊥ : EReal) (x : EReal) y ≤ K := by
      intro y hyx
      rw [meanExitTime_bot_eq_lintegral_intervalGreenFunction hP hν himg hx hyx]
      have hpt : ∀ z : ℝ, intervalGreenFunction (⊥ : EReal) (x : EReal) y z ≤
          ENNReal.ofReal 2 * ENNReal.ofReal (x - z) := by
        intro z
        rw [intervalGreenFunction_coe_bot]
        by_cases hz : z < x
        · have hmax : z ≤ max y z := le_max_right y z
          have hle : 2 * (x - max y z) ≤ 2 * (x - z) := by linarith
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          exact ENNReal.ofReal_le_ofReal hle
        · have hzx : x ≤ z := le_of_not_gt hz
          have hmax : x ≤ max y z := hzx.trans (le_max_right y z)
          rw [ENNReal.ofReal_of_nonpos (by linarith : 2 * (x - max y z) ≤ 0),
            ENNReal.ofReal_of_nonpos (by linarith : x - z ≤ 0), mul_zero]
      have hsupp : (fun z : ℝ => ENNReal.ofReal (x - z)).support ⊆ Set.Iio x := by
        intro z hz
        change ENNReal.ofReal (x - z) ≠ 0 at hz
        exact sub_pos.1 (ENNReal.ofReal_ne_zero_iff.1 hz)
      have hint : ∫⁻ z, ENNReal.ofReal (x - z) ∂ν =
          ∫⁻ z in Set.Iio x, ENNReal.ofReal (x - z) ∂ν :=
        (setLIntegral_eq_of_support_subset hsupp).symm
      calc ∫⁻ z, intervalGreenFunction (⊥ : EReal) (x : EReal) y z ∂ν
          ≤ ∫⁻ z, ENNReal.ofReal 2 * ENNReal.ofReal (x - z) ∂ν := lintegral_mono hpt
        _ = ENNReal.ofReal 2 * ∫⁻ z, ENNReal.ofReal (x - z) ∂ν :=
            lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne
        _ = K := by rw [hint]
    have hmean_eq : ∀ y : ℝ, y < x →
        meanExitTime P (⊥ : EReal) (x : EReal) y =
          ∫⁻ ω, timeToENNReal (firstHitTime (x : EReal) ω.1) ∂P (y : EReal) := by
      intro y hyx
      have hzero_a : P (y : EReal) {ω | firstHitTime (⊥ : EReal) ω.1 < ⊤} = 0 := by
        by_contra h
        exact not_isAccessiblePoint_bot hP hν ⟨y, mem_int y hyx, h⟩
      have hae : ∀ᵐ ω ∂P (y : EReal),
          firstHitTimePair (⊥ : EReal) (x : EReal) ω.1 = firstHitTime (x : EReal) ω.1 := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero_a] with ω hω
        have htop : firstHitTime (⊥ : EReal) ω.1 = ⊤ := eq_top_iff.mpr (not_lt.mp hω)
        rw [firstHitTimePair, htop, min_eq_right le_top]
      rw [meanExitTime]
      exact lintegral_congr_ae (hae.mono fun ω hω => congrArg timeToENNReal hω)
    have hmarkov : ∀ y : ℝ, y < x →
        (1 : ℝ≥0∞) ≤ P (y : EReal) {ω | firstHitTime (x : EReal) ω.1 ≤ r}
          + K / (r : ℝ≥0∞) := by
      intro y hyx
      have hmean_y : ∫⁻ ω, timeToENNReal (firstHitTime (x : EReal) ω.1) ∂P (y : EReal) ≤ K := by
        rw [← hmean_eq y hyx]
        exact hmean_bound y hyx
      have hτ : Measurable fun ω : ContinuousPath EReal =>
          timeToENNReal (firstHitTime (x : EReal) ω.1) :=
        Internal.Feller.measurable_timeToENNReal_comp fun t =>
          (HitEvents.hit (x : EReal)).measurable' measurableSet_Ioi
      have hr0 : ((r : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
        have : (r : ℝ≥0) ≠ 0 := hr_pos.ne'
        exact_mod_cast this
      have hge : P (y : EReal) {ω | (r : WithTop ℝ≥0) < firstHitTime (x : EReal) ω.1}
          ≤ K / (r : ℝ≥0∞) := by
        have hm1 : P (y : EReal) {ω | (r : WithTop ℝ≥0) < firstHitTime (x : EReal) ω.1}
            ≤ P (y : EReal) {ω | (r : ℝ≥0∞) ≤ timeToENNReal (firstHitTime (x : EReal) ω.1)} := by
          refine measure_mono fun ω hω => ?_
          exact ((Internal.Feller.coe_lt_timeToENNReal_iff r _).2 hω).le
        have hm2 : P (y : EReal) {ω | (r : ℝ≥0∞) ≤ timeToENNReal (firstHitTime (x : EReal) ω.1)}
            ≤ K / (r : ℝ≥0∞) := by
          refine le_trans (meas_ge_le_lintegral_div hτ.aemeasurable hr0 ENNReal.coe_ne_top) ?_
          gcongr
        exact hm1.trans hm2
      have hmeas_le : MeasurableSet {ω : ContinuousPath EReal | firstHitTime (x : EReal) ω.1 ≤ r} :=
        (HitEvents.hit (x : EReal)).measurable' measurableSet_Iic
      have hcompl : {ω : ContinuousPath EReal | firstHitTime (x : EReal) ω.1 ≤ r}ᶜ
          = {ω | (r : WithTop ℝ≥0) < firstHitTime (x : EReal) ω.1} := by
        ext ω
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      calc (1 : ℝ≥0∞) = P (y : EReal) {ω | firstHitTime (x : EReal) ω.1 ≤ r}
            + P (y : EReal) {ω | firstHitTime (x : EReal) ω.1 ≤ r}ᶜ :=
            (prob_add_prob_compl (μ := P (y : EReal)) hmeas_le).symm
        _ = P (y : EReal) {ω | firstHitTime (x : EReal) ω.1 ≤ r}
            + P (y : EReal) {ω | (r : WithTop ℝ≥0) < firstHitTime (x : EReal) ω.1} := by rw [hcompl]
        _ ≤ P (y : EReal) {ω | firstHitTime (x : EReal) ω.1 ≤ r} + K / (r : ℝ≥0∞) :=
            add_le_add le_rfl hge
    have hset : {y ∈ interior I | (y : EReal) ∈
        Set.Ioo (min (x : EReal) (⊥ : EReal)) (max (x : EReal) (⊥ : EReal))} =
        {y : ℝ | y < x} := by
      ext y
      have hmin : min (x : EReal) (⊥ : EReal) = ⊥ := min_eq_right bot_le
      have hmax : max (x : EReal) (⊥ : EReal) = (x : EReal) := max_eq_left bot_le
      rw [hmin, hmax]
      simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
      constructor
      · rintro ⟨-, -, hyx⟩
        exact EReal.coe_lt_coe_iff.1 hyx
      · intro hyx
        exact ⟨mem_int y hyx, EReal.bot_lt_coe y, EReal.coe_lt_coe hyx⟩
    refine ⟨r, ?_⟩
    refine lt_of_lt_of_le hpos ?_
    refine le_iInf fun y => le_iInf fun hy => ?_
    rw [hset] at hy
    exact tsub_le_iff_right.2 (hmarkov y hy)

end LeftTests

open LeftTests

/-- [kallenberg2021], Theorem 33.12 (Feller), for the left endpoint `a` of an interval `I` carrying
a regular diffusion given by a Brownian time change based on `ν`. Fix `u` in the interior of `I`.
The endpoint is accessible exactly when `a` is finite and `∫_{y < u} (y - a)⁺ ν(dy) < ∞`. It is
accessible and reflecting exactly when `a` is finite and `ν(-∞, u) < ∞`. It is an entrance boundary
exactly when `a = -∞` and `∫_{y < u} (-y)⁺ ν(dy) < ∞`. Reflection by `x ↦ -x` exchanges these tests
with the right-endpoint tests in `isAccessiblePoint_right_iff`. -/
theorem isAccessiblePoint_left_iff (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν) {a : EReal}
    (ha : IsGLB ((↑) '' I : Set EReal) a) {u : ℝ} (hu : u ∈ interior I) :
    (IsAccessiblePoint I P a ↔ a ≠ ⊥ ∧ ∫⁻ y in Set.Iio u, ENNReal.ofReal (y - a.toReal) ∂ν < ∞) ∧
      (IsAccessiblePoint I P a ∧ IsReflectingPoint P a ↔ a ≠ ⊥ ∧ ν (Set.Iio u) < ∞) ∧
      (IsEntranceBoundary I P a ↔ a = ⊥ ∧ ∫⁻ y in Set.Iio u, ENNReal.ofReal (-y) ∂ν < ∞) := by
  obtain ⟨b, hab, hcl, himg, hclI, hends⟩ := ends_of_isGLB hP ha
  by_cases ha_bot : a = ⊥
  · subst ha_bot
    have hnot := not_isAccessiblePoint_bot hP hν
    have hent_fin := bottom_entrance_moment_finite hP hν himg hu
    have hfin_ent := bottom_moment_finite_entrance hP hν himg hends hu
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro hacc
        exact absurd hacc hnot
      · rintro ⟨h, -⟩
        exact absurd rfl h
    · constructor
      · rintro ⟨hacc, -⟩
        exact absurd hacc hnot
      · rintro ⟨h, -⟩
        exact absurd rfl h
    · constructor
      · intro he
        exact ⟨rfl, hent_fin he⟩
      · rintro ⟨-, hmom⟩
        exact hfin_ent hmom
  · have ha_top : a ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hab le_top)
    have hr : (a.toReal : EReal) = a := EReal.coe_toReal ha_top ha_bot
    have ha_lt_u : a.toReal < u := by
      have huIoo : (u : EReal) ∈ Set.Ioo a b := (mem_interior_iff_coe_mem himg u).1 hu
      have hlt : (a.toReal : EReal) < (u : EReal) := by
        rw [EReal.coe_toReal ha_top ha_bot]
        exact huIoo.1
      exact EReal.coe_lt_coe_iff.1 hlt
    have he_cl : a.toReal ∈ closure I \ interior I := by
      constructor
      · rw [hclI, Set.mem_ofPred_eq, Set.mem_Icc, EReal.coe_toReal ha_top ha_bot]
        exact ⟨le_rfl, hab.le⟩
      · intro hint
        have hmem := (mem_interior_iff_coe_mem himg a.toReal).1 hint
        rw [EReal.coe_toReal ha_top ha_bot] at hmem
        exact absurd hmem.1 (lt_irrefl a)
    have hbeh := EdgeBehavior.behavior hP hν he_cl
    have hacc_iff := finite_accessible_iff hP hν ha_top ha_bot hab himg hclI hu
    have hsing_iff := finite_singularity_iff hν ha_top ha_bot himg hclI hu
    have hrefl := (isReflectingPoint_iff_not_isAbsorbingPoint hP a).1
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro hacc
        exact ⟨ha_bot, hacc_iff.mp hacc⟩
      · rintro ⟨-, hmom⟩
        exact hacc_iff.mpr hmom
    · constructor
      · rintro ⟨hacc, hrefl_a⟩
        refine ⟨ha_bot, ?_⟩
        have hns : a.toReal ∉ ν.singularitySet := by
          intro hsing
          exact (hrefl.mp hrefl_a) (hr ▸ hbeh.1.mpr hsing)
        exact hsing_iff.mp hns
      · rintro ⟨-, hmass⟩
        have hmom := moment_Iio_ofReal_lt_top_of_measure (a := a) (u := u) hmass
        refine ⟨hacc_iff.mpr hmom, ?_⟩
        apply hrefl.mpr
        intro habs
        have habs' : IsAbsorbingPoint P (a.toReal : EReal) := hr.symm ▸ habs
        have hsing : a.toReal ∈ ν.singularitySet := hbeh.1.mp habs'
        exact (hsing_iff.mpr hmass) hsing
    · constructor
      · intro he
        exact absurd he (finite_not_isEntranceBoundary hP hν ha_top ha_bot hab hcl himg hclI hu)
      · rintro ⟨h, -⟩
        exact absurd h ha_bot

end Internal.OneDimensionalDiffusions
end Kallenberg
