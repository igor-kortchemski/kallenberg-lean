/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.Definitions
import Kallenberg.Internal.JumpProcess.Paths
import Kallenberg.Internal.Markov.MarkovProperty
public import Mathlib.Probability.Process.Stopping

/-! # Auxiliary results: A process with a hidden coordinate that flips at a fixed time

Lemmas for the proofs of the statements of `Kallenberg.Counterexamples.HiddenCoordinate`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 1700

universe v

namespace Kallenberg.Internal.PureJump

/-! ### The state space, the exponential time and the process -/

private structure State where
  visible : Bool
  hidden : Bool
  deriving DecidableEq

private instance nodeStateMeasurableSpace : MeasurableSpace State :=
  MeasurableSpace.comap State.visible ⊤

private lemma measurable_visible : Measurable (State.visible : State → Bool) :=
  comap_measurable State.visible

private lemma measurableSet_visible (a : Bool) : MeasurableSet {x : State | x.visible = a} :=
  measurable_visible (measurableSet_singleton a)

private lemma mem_of_measurable_iff_visible {B : Set State} (hB : MeasurableSet B) (a b b' : Bool) :
    (⟨a, b⟩ : State) ∈ B ↔ (⟨a, b'⟩ : State) ∈ B := by
  obtain ⟨s, -, rfl⟩ := hB
  rfl

private noncomputable def visibleDirac (a : Bool) : Measure State :=
  Measure.dirac ⟨a, false⟩

private instance nodeVisibleDiracIsProbabilityMeasure (a : Bool) :
    IsProbabilityMeasure (visibleDirac a) := by
  unfold visibleDirac
  infer_instance

private lemma dirac_eq_visibleDirac (a b : Bool) :
    Measure.dirac (⟨a, b⟩ : State) = visibleDirac a := by
  ext B hB
  rw [Measure.dirac_apply' _ hB, visibleDirac, Measure.dirac_apply' _ hB]
  by_cases h : (⟨a, b⟩ : State) ∈ B
  · have h' : (⟨a, false⟩ : State) ∈ B := (mem_of_measurable_iff_visible hB a b false).mp h
    rw [Set.indicator_of_mem h (1 : State → ℝ≥0∞),
      Set.indicator_of_mem h' (1 : State → ℝ≥0∞)]
    rfl
  · have h' : (⟨a, false⟩ : State) ∉ B :=
      fun h' ↦ h ((mem_of_measurable_iff_visible hB a b false).mpr h')
    rw [Set.indicator_of_notMem h (1 : State → ℝ≥0∞),
      Set.indicator_of_notMem h' (1 : State → ℝ≥0∞)]

private lemma visibleDirac_apply (a : Bool) {B : Set State} (hB : MeasurableSet B) :
    visibleDirac a B = B.indicator (1 : State → ℝ≥0∞) ⟨a, false⟩ := by
  rw [visibleDirac, Measure.dirac_apply' _ hB]

private noncomputable def expTime (ω : ℝ) : ℝ≥0 :=
  Real.toNNReal (if ω ≤ 0 then 1 else ω)

private lemma expTime_measurable : Measurable expTime := by
  unfold expTime
  refine measurable_real_toNNReal.comp ?_
  exact Measurable.ite measurableSet_Iic measurable_const measurable_id

private lemma expTime_pos (ω : ℝ) : 0 < expTime ω := by
  unfold expTime
  by_cases h : ω ≤ 0
  · simp [h]
  · have hpos : 0 < ω := lt_of_not_ge h
    rw [ite_eq_right h]
    have h0 : ω.toNNReal ≠ 0 := by
      intro hzero
      rw [Real.toNNReal_eq_zero] at hzero
      exact absurd hzero (not_le.mpr hpos)
    exact lt_of_le_of_ne zero_le (Ne.symm h0)

private noncomputable def proc (x : State) (t : ℝ≥0) (ω : ℝ) : State where
  visible := x.visible || decide (expTime ω ≤ t)
  hidden := if (1 : ℝ≥0) ≤ t then !x.hidden else x.hidden

private lemma proc_measurable (x : State) (t : ℝ≥0) : Measurable (proc x t) := by
  have h : Measurable ((State.visible) ∘ proc x t) := by
    refine measurable_to_bool ?_
    change MeasurableSet {ω : ℝ | (State.visible ∘ proc x t) ω = true}
    cases hx : x.visible with
    | true =>
      have hset : {ω : ℝ | (State.visible ∘ proc x t) ω = true} = Set.univ := by
        ext ω
        simp [proc, hx]
      rw [hset]
      exact MeasurableSet.univ
    | false =>
      have hset : {ω : ℝ | (State.visible ∘ proc x t) ω = true} = {ω | expTime ω ≤ t} := by
        ext ω
        simp [proc, hx]
      rw [hset]
      exact expTime_measurable measurableSet_Iic
  rw [measurable_iff_comap_le]
  dsimp only [nodeStateMeasurableSpace]
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp h

private lemma isPureJumpPath_step {S : Type*} (a : ℝ≥0) (b₀ b₁ : S) :
    IsPureJumpPath (fun t : ℝ≥0 ↦ if a ≤ t then b₁ else b₀) := by
  constructor
  · intro t
    by_cases h : a ≤ t
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp [h, h.trans hs.le]
    · have hlt : t < a := lt_of_not_ge h
      filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
      simp [h, not_le.mpr hs.2]
  · intro t
    by_cases h : t ≤ a
    · refine ⟨b₀, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact ite_eq_right (not_le.mpr (lt_of_lt_of_le hs h))
    · have hlt : a < t := lt_of_not_ge h
      refine ⟨b₁, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
      simp [hs.1.le]

private lemma isPureJumpPath_const {S : Type*} (a : S) :
    IsPureJumpPath (fun _ : ℝ≥0 ↦ a) :=
  ⟨fun _ ↦ .of_forall fun _ ↦ rfl, fun _ ↦ ⟨a, .of_forall fun _ ↦ rfl⟩⟩

private lemma isPureJumpPath_state {f g : ℝ≥0 → Bool} (hf : IsPureJumpPath f) (hg : IsPureJumpPath g) :
    IsPureJumpPath (fun t : ℝ≥0 ↦ (⟨f t, g t⟩ : State)) := by
  constructor
  · intro t
    filter_upwards [hf.eventually_right t, hg.eventually_right t] with s hfs hgs
    simp [hfs, hgs]
  · intro t
    obtain ⟨a, ha⟩ := hf.eventually_left t
    obtain ⟨b, hb⟩ := hg.eventually_left t
    refine ⟨⟨a, b⟩, ?_⟩
    filter_upwards [ha, hb] with s has hbs
    simp [has, hbs]

private lemma visibleProc_isPureJumpPath (a : Bool) (T : ℝ≥0) :
    IsPureJumpPath (fun t : ℝ≥0 ↦ a || decide (T ≤ t)) := by
  cases a
  · have h : (fun t : ℝ≥0 ↦ false || decide (T ≤ t)) =
        fun t : ℝ≥0 ↦ if T ≤ t then true else false := by
      funext t
      simp
    rw [h]
    exact isPureJumpPath_step T false true
  · have h : (fun t : ℝ≥0 ↦ true || decide (T ≤ t)) = fun _ : ℝ≥0 ↦ true := by
      funext t
      simp
    rw [h]
    exact isPureJumpPath_const true

private lemma hiddenProc_isPureJumpPath (b : Bool) :
    IsPureJumpPath (fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then !b else b) :=
  isPureJumpPath_step 1 b (!b)

private lemma proc_isPureJumpPath (x : State) (ω : ℝ) :
    IsPureJumpPath (fun t : ℝ≥0 ↦ proc x t ω) := by
  have h := isPureJumpPath_state (visibleProc_isPureJumpPath x.visible (expTime ω))
    (hiddenProc_isPureJumpPath x.hidden)
  convert h using 1
  funext t
  rfl

private lemma proc_zero (x : State) (ω : ℝ) : proc x 0 ω = x := by
  have hT : ¬ expTime ω ≤ 0 := not_le.mpr (expTime_pos ω)
  have h1 : ¬ (1 : ℝ≥0) ≤ 0 := by norm_num
  cases x with
  | mk a b =>
    simp [proc, hT, h1]

private lemma proc_eq_of_lt_min (x : State) {ω : ℝ} {t : ℝ≥0} (ht : t < min (expTime ω) 1) :
    proc x t ω = x := by
  have hT : ¬ expTime ω ≤ t := not_le.mpr (lt_of_lt_of_le ht (min_le_left _ _))
  have h1 : ¬ (1 : ℝ≥0) ≤ t := not_le.mpr (lt_of_lt_of_le ht (min_le_right _ _))
  cases x with
  | mk a b =>
    simp [proc, hT, h1]

private lemma proc_eq_of_lt_one_of_visible_true (x : State) (ω : ℝ) (hx : x.visible = true)
    {t : ℝ≥0} (ht : t < 1) : proc x t ω = x := by
  have h1 : ¬ (1 : ℝ≥0) ≤ t := not_le.mpr ht
  cases x with
  | mk a b =>
    simp only at hx
    rw [hx]
    simp [proc, h1]

private lemma proc_one_ne_of_visible_true (x : State) (ω : ℝ) (hx : x.visible = true) :
    proc x 1 ω ≠ x := by
  intro h
  cases x with
  | mk a b =>
    simp only at hx
    rw [hx] at h
    simp [proc] at h

private lemma proc_min_ne_of_visible_false (x : State) (ω : ℝ) (hx : x.visible = false) :
    proc x (min (expTime ω) 1) ω ≠ x := by
  intro h
  by_cases hT : expTime ω ≤ 1
  · have ht : min (expTime ω) 1 = expTime ω := min_eq_left hT
    have hv := congrArg State.visible h
    cases x with
    | mk a b =>
      simp only at hx
      rw [hx] at hv
      simp [proc, ht] at hv
  · have hT' : 1 < expTime ω := lt_of_not_ge hT
    have ht : min (expTime ω) 1 = 1 := min_eq_right (le_of_lt hT')
    have hh := congrArg State.hidden h
    cases x with
    | mk a b =>
      simp only at hx
      rw [hx] at hh
      simp [proc, ht] at hh

private lemma jumpTime_one_proc (x : State) (ω : ℝ) :
    jumpTime (fun t ↦ proc x t ω) 1 =
      if x.visible then ((1 : ℝ≥0) : WithTop ℝ≥0) else
        ((min (expTime ω) 1 : ℝ≥0) : WithTop ℝ≥0) := by
  rw [Kallenberg.Internal.JumpProcess.jumpTime_one]
  by_cases hx : x.visible = true
  · have hnext : nextJump (fun t ↦ proc x t ω) 0 = ((1 : ℝ≥0) : WithTop ℝ≥0) :=
      (Kallenberg.Internal.JumpProcess.nextJump_eq_coe_iff (proc_isPureJumpPath x ω) 0 1).2
        ⟨by norm_num, by
          rw [proc_zero]
          exact proc_one_ne_of_visible_true x ω hx, by
          intro r _ hr
          rw [proc_zero]
          exact proc_eq_of_lt_one_of_visible_true x ω hx hr⟩
    rw [hnext, ite_eq_left hx]
  · have hx' : x.visible = false := by
      cases h : x.visible with
      | false => rfl
      | true => exact absurd h hx
    have hnext : nextJump (fun t ↦ proc x t ω) 0 =
        ((min (expTime ω) 1 : ℝ≥0) : WithTop ℝ≥0) :=
      (Kallenberg.Internal.JumpProcess.nextJump_eq_coe_iff (proc_isPureJumpPath x ω) 0
        (min (expTime ω) 1)).2
        ⟨lt_min (expTime_pos ω) one_pos, by
          rw [proc_zero]
          exact proc_min_ne_of_visible_false x ω hx', by
          intro r _ hr
          rw [proc_zero]
          exact proc_eq_of_lt_min x hr⟩
    rw [hnext, ite_eq_right hx]

private noncomputable def tau (x : State) (ω : ℝ) : WithTop ℝ≥0 :=
  jumpTime (fun t ↦ proc x t ω) 1

private lemma tau_apply (x : State) (ω : ℝ) :
    tau x ω = if x.visible then ((1 : ℝ≥0) : WithTop ℝ≥0) else
      ((min (expTime ω) 1 : ℝ≥0) : WithTop ℝ≥0) :=
  jumpTime_one_proc x ω

private lemma tau_pos (x : State) (ω : ℝ) : (0 : WithTop ℝ≥0) < tau x ω := by
  rw [tau_apply]
  by_cases hx : x.visible = true
  · rw [ite_eq_left hx]
    simp
  · rw [ite_eq_right hx]
    change ((0 : ℝ≥0) : WithTop ℝ≥0) < ((min (expTime ω) 1 : ℝ≥0) : WithTop ℝ≥0)
    rw [WithTop.coe_lt_coe]
    exact lt_min (expTime_pos ω) one_pos

private lemma tau_le_one (x : State) (ω : ℝ) : tau x ω ≤ (1 : WithTop ℝ≥0) := by
  rw [tau_apply]
  by_cases hx : x.visible = true
  · rw [ite_eq_left hx]
    change ((1 : ℝ≥0) : WithTop ℝ≥0) ≤ ((1 : ℝ≥0) : WithTop ℝ≥0)
    exact le_rfl
  · rw [ite_eq_right hx]
    change ((min (expTime ω) 1 : ℝ≥0) : WithTop ℝ≥0) ≤ ((1 : ℝ≥0) : WithTop ℝ≥0)
    rw [WithTop.coe_le_coe]
    exact min_le_right (expTime ω) 1

private lemma tau_ne_top (x : State) (ω : ℝ) : tau x ω ≠ ⊤ := by
  have h := tau_le_one x ω
  intro htop
  rw [htop] at h
  exact absurd h (not_le.mpr (WithTop.coe_lt_top 1))

/-! ### The law of the exponential time -/

private lemma expTime_coe_of_pos {ω : ℝ} (hω : 0 < ω) : (expTime ω : ℝ) = ω := by
  unfold expTime
  rw [ite_eq_right (not_le.mpr hω), Real.coe_toNNReal']
  exact max_eq_left hω.le

private lemma expTime_of_nonpos {ω : ℝ} (hω : ω ≤ 0) : expTime ω = 1 := by
  unfold expTime
  rw [ite_eq_left hω]
  exact Real.toNNReal_one

private lemma expTime_le_set (t : ℝ≥0) :
    {ω : ℝ | expTime ω ≤ t} =
      if (1 : ℝ≥0) ≤ t then Set.Iic (t : ℝ) else Set.Ioc 0 (t : ℝ) := by
  ext ω
  rw [Set.mem_ofPred_eq]
  by_cases ht : (1 : ℝ≥0) ≤ t
  · rw [ite_eq_left ht, Set.mem_Iic]
    constructor
    · intro h
      by_cases hω : ω ≤ 0
      · exact le_trans hω t.coe_nonneg
      · have hpos : 0 < ω := lt_of_not_ge hω
        exact (expTime_coe_of_pos hpos) ▸ NNReal.coe_le_coe.mpr h
    · intro h
      by_cases hω : ω ≤ 0
      · rw [expTime_of_nonpos hω]
        exact ht
      · have hpos : 0 < ω := lt_of_not_ge hω
        rw [← NNReal.coe_le_coe, expTime_coe_of_pos hpos]
        exact h
  · rw [ite_eq_right ht, Set.mem_Ioc]
    constructor
    · intro h
      have hpos : 0 < ω := by
        by_contra hle
        have hle' : ω ≤ 0 := le_of_not_gt hle
        rw [expTime_of_nonpos hle'] at h
        exact ht h
      exact ⟨hpos, (expTime_coe_of_pos hpos) ▸ NNReal.coe_le_coe.mpr h⟩
    · rintro ⟨hpos, hle⟩
      rw [← NNReal.coe_le_coe, expTime_coe_of_pos hpos]
      exact hle

private lemma measure_Iic_zero_expMeasure : (expMeasure 1) (Set.Iic 0) = 0 := by
  rw [← ofReal_measureReal (μ := expMeasure 1) (s := Set.Iic 0)]
  have hreal : (expMeasure 1).real (Set.Iic 0) = 0 := by
    rw [← cdf_eq_real (μ := expMeasure 1) 0, cdf_expMeasure_eq one_pos]
    simp
  rw [hreal, ENNReal.ofReal_zero]

private lemma measure_Iic_expMeasure_one (t : ℝ≥0) :
    (expMeasure 1) (Set.Iic (t : ℝ)) = ENNReal.ofReal (1 - Real.exp (-(t : ℝ))) := by
  rw [← ofReal_measureReal (μ := expMeasure 1) (s := Set.Iic (t : ℝ))]
  congr 1
  rw [← cdf_eq_real (μ := expMeasure 1) (t : ℝ), cdf_expMeasure_eq one_pos]
  simp [t.coe_nonneg]

private lemma measure_expTime_le (t : ℝ≥0) :
    (expMeasure 1) {ω : ℝ | expTime ω ≤ t} =
      ENNReal.ofReal (1 - Real.exp (-(t : ℝ))) := by
  rw [expTime_le_set t]
  by_cases ht : (1 : ℝ≥0) ≤ t
  · rw [ite_eq_left ht]
    exact measure_Iic_expMeasure_one t
  · rw [ite_eq_right ht]
    have hdiff : Set.Ioc (0 : ℝ) (t : ℝ) = Set.Iic (t : ℝ) \ Set.Iic (0 : ℝ) := by
      ext x
      simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Iic]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, not_le.mpr h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨not_le.mp h2, h1⟩
    rw [hdiff, measure_sdiff (Set.Iic_subset_Iic.mpr t.coe_nonneg)
      (measurableSet_Iic : MeasurableSet (Set.Iic (0 : ℝ))).nullMeasurableSet (measure_ne_top _ _),
      measure_Iic_zero_expMeasure, tsub_zero, measure_Iic_expMeasure_one]

private lemma exp_neg_compl_one (t : ℝ) (ht : 0 ≤ t) :
    (1 : ℝ≥0∞) - ENNReal.ofReal (1 - Real.exp (-t)) = ENNReal.ofReal (Real.exp (-t)) := by
  have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsub := ENNReal.ofReal_sub (p := 1) (q := 1 - Real.exp (-t)) (sub_nonneg.mpr hle)
  rw [ENNReal.ofReal_one, sub_sub_cancel] at hsub
  exact hsub.symm

private lemma measure_expTime_gt (t : ℝ≥0) :
    (expMeasure 1) {ω : ℝ | t < expTime ω} = ENNReal.ofReal (Real.exp (-(t : ℝ))) := by
  have hset : {ω : ℝ | t < expTime ω} = {ω : ℝ | expTime ω ≤ t}ᶜ := by
    ext ω
    simp [not_le]
  have hmeas : MeasurableSet {ω : ℝ | expTime ω ≤ t} := expTime_measurable measurableSet_Iic
  rw [hset, prob_compl_eq_one_sub hmeas, measure_expTime_le t]
  exact exp_neg_compl_one (t : ℝ) t.coe_nonneg

private lemma measure_expTime_Ioc {s t : ℝ≥0} (hst : s ≤ t) :
    (expMeasure 1) {ω : ℝ | s < expTime ω ∧ expTime ω ≤ t} =
      ENNReal.ofReal (Real.exp (-(s : ℝ)) - Real.exp (-(t : ℝ))) := by
  have hdiff : {ω : ℝ | s < expTime ω ∧ expTime ω ≤ t} =
      {ω : ℝ | expTime ω ≤ t} \ {ω : ℝ | expTime ω ≤ s} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, not_le.mpr h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨not_le.mp h2, h1⟩
  have hsub : {ω : ℝ | expTime ω ≤ s} ⊆ {ω : ℝ | expTime ω ≤ t} :=
    fun ω hω ↦ le_trans hω hst
  have hmeas_s : MeasurableSet {ω : ℝ | expTime ω ≤ s} :=
    expTime_measurable measurableSet_Iic
  rw [hdiff, measure_sdiff hsub hmeas_s.nullMeasurableSet (measure_ne_top _ _),
    measure_expTime_le t, measure_expTime_le s]
  have hle_s : Real.exp (-(s : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [s.coe_nonneg])
  have hnonneg_s : 0 ≤ 1 - Real.exp (-(s : ℝ)) := sub_nonneg.mpr hle_s
  have hreal : 1 - Real.exp (-(t : ℝ)) - (1 - Real.exp (-(s : ℝ))) =
      Real.exp (-(s : ℝ)) - Real.exp (-(t : ℝ)) := by ring
  rw [← ENNReal.ofReal_sub (p := 1 - Real.exp (-(t : ℝ)))
    (q := 1 - Real.exp (-(s : ℝ))) hnonneg_s, hreal]

private lemma measure_expTime_gt_mul_exp {s t : ℝ≥0} (hst : s ≤ t) :
    (expMeasure 1) {ω : ℝ | s < expTime ω} *
        ENNReal.ofReal (Real.exp (-((t - s : ℝ≥0) : ℝ))) =
      (expMeasure 1) {ω : ℝ | t < expTime ω} := by
  rw [measure_expTime_gt s, measure_expTime_gt t, NNReal.coe_sub hst,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

private lemma measure_expTime_gt_mul_one_sub_exp {s t : ℝ≥0} (hst : s ≤ t) :
    (expMeasure 1) {ω : ℝ | s < expTime ω} *
        ENNReal.ofReal (1 - Real.exp (-((t - s : ℝ≥0) : ℝ))) =
      (expMeasure 1) {ω : ℝ | s < expTime ω ∧ expTime ω ≤ t} := by
  rw [measure_expTime_gt s, measure_expTime_Ioc hst, NNReal.coe_sub hst,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [mul_sub, mul_one, ← Real.exp_add]
  have harg : -(s : ℝ) + -((t : ℝ) - (s : ℝ)) = -(t : ℝ) := by ring
  rw [harg]

/-! ### The transition kernel -/

private def visibleSet (b : Bool) : Set State :=
  {y : State | y.visible = b}

private lemma measurableSet_visibleSet (b : Bool) : MeasurableSet (visibleSet b) :=
  measurableSet_visible b

private lemma measure_ext_state {μ ν : Measure State}
    (h0 : μ (visibleSet false) = ν (visibleSet false))
    (h1 : μ (visibleSet true) = ν (visibleSet true)) :
    μ = ν := by
  have hdisj : Disjoint (visibleSet false) (visibleSet true) := by
    rw [Set.disjoint_left]
    intro y h0 h1
    simp [visibleSet] at h0 h1
    exact absurd h0 (by rw [h1]; decide)
  have hunion : visibleSet false ∪ visibleSet true = Set.univ := by
    ext y
    cases y.visible <;> simp [visibleSet]
  have hu : μ Set.univ = ν Set.univ := by
    rw [← hunion, measure_union hdisj (measurableSet_visibleSet true),
      measure_union hdisj (measurableSet_visibleSet true), h0, h1]
  ext B hB
  obtain ⟨s, -, rfl⟩ := hB
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have hs : s = Set.univ := by
      ext b
      cases b <;> simp_all
    rw [hs]
    exact hu
  · have hs : s = {true} := by
      ext b
      cases b <;> simp_all
    rw [hs]
    exact h1
  · have hs : s = {false} := by
      ext b
      cases b <;> simp_all
    rw [hs]
    exact h0
  · have hs : s = ∅ := by
      ext b
      cases b <;> simp_all
    rw [hs]
    simp

private lemma visibleDirac_visible_eq (a b : Bool) :
    visibleDirac a (visibleSet b) = if a = b then 1 else 0 := by
  rw [visibleDirac_apply a (measurableSet_visibleSet b)]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, Set.indicator_of_mem (by simp [visibleSet])]
    rfl
  · rw [ite_eq_right hab, Set.indicator_of_notMem (by simp [visibleSet, hab])]

private noncomputable def transKernelVisible (t : ℝ≥0) (a : Bool) : Measure State :=
  if a then visibleDirac true
  else ENNReal.ofReal (Real.exp (-(t : ℝ))) • visibleDirac false +
       ENNReal.ofReal (1 - Real.exp (-(t : ℝ))) • visibleDirac true

private noncomputable def transKernel (t : ℝ≥0) : Kernel State State where
  toFun x := transKernelVisible t x.visible
  measurable' := (measurable_from_top (f := transKernelVisible t)).comp measurable_visible

private lemma exp_add_compl_one (t : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-(t : ℝ))) + ENNReal.ofReal (1 - Real.exp (-(t : ℝ))) = 1 := by
  have hle : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [t.coe_nonneg])
  have hnonneg : 0 ≤ Real.exp (-(t : ℝ)) := (Real.exp_pos _).le
  have hsum : Real.exp (-(t : ℝ)) + (1 - Real.exp (-(t : ℝ))) = 1 := by ring
  rw [← ENNReal.ofReal_add hnonneg (sub_nonneg.mpr hle), hsum, ENNReal.ofReal_one]

private lemma isProbabilityMeasure_transKernelVisible (t : ℝ≥0) (a : Bool) :
    IsProbabilityMeasure (transKernelVisible t a) := by
  constructor
  rw [transKernelVisible]
  by_cases ha : a = true
  · rw [ite_eq_left ha]
    exact (inferInstance : IsProbabilityMeasure (visibleDirac true)).measure_univ
  · rw [ite_eq_right ha, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one]
    exact exp_add_compl_one t

private instance nodeTransKernelIsMarkovKernel (t : ℝ≥0) : IsMarkovKernel (transKernel t) where
  isProbabilityMeasure x := isProbabilityMeasure_transKernelVisible t x.visible

private lemma transKernel_apply_eq (t : ℝ≥0) (x : State) :
    transKernel t x =
      if x.visible = true then visibleDirac true
      else ENNReal.ofReal (Real.exp (-(t : ℝ))) • visibleDirac false +
           ENNReal.ofReal (1 - Real.exp (-(t : ℝ))) • visibleDirac true := by
  rw [transKernel]
  change transKernelVisible t x.visible = _
  by_cases hx : x.visible = true
  · rw [ite_eq_left hx, transKernelVisible, ite_eq_left hx]
  · rw [ite_eq_right hx, transKernelVisible, ite_eq_right hx]

private lemma transKernel_apply (t : ℝ≥0) (x : State) (B : Set State) :
    transKernel t x B =
      if x.visible = true then visibleDirac true B
      else ENNReal.ofReal (Real.exp (-(t : ℝ))) * visibleDirac false B +
           ENNReal.ofReal (1 - Real.exp (-(t : ℝ))) * visibleDirac true B := by
  rw [transKernel_apply_eq]
  by_cases hx : x.visible = true
  · rw [ite_eq_left hx, ite_eq_left hx]
  · rw [ite_eq_right hx, ite_eq_right hx, Measure.add_apply, Measure.smul_apply,
      Measure.smul_apply, smul_eq_mul, smul_eq_mul]

private lemma transKernel_C0 (t : ℝ≥0) (x : State) :
    transKernel t x (visibleSet false) =
      if x.visible = true then 0 else ENNReal.ofReal (Real.exp (-(t : ℝ))) := by
  rw [transKernel_apply t x (visibleSet false)]
  rw [visibleDirac_visible_eq, visibleDirac_visible_eq]
  by_cases hx : x.visible = true
  · simp [hx]
  · simp [hx]

private lemma transKernel_C1 (t : ℝ≥0) (x : State) :
    transKernel t x (visibleSet true) =
      if x.visible = true then 1 else ENNReal.ofReal (1 - Real.exp (-(t : ℝ))) := by
  rw [transKernel_apply t x (visibleSet true)]
  rw [visibleDirac_visible_eq, visibleDirac_visible_eq]
  by_cases hx : x.visible = true
  · simp [hx]
  · simp [hx]

private lemma transKernel_zero_apply (x : State) :
    transKernel 0 x = Measure.dirac x := by
  rw [dirac_eq_visibleDirac x.visible x.hidden, transKernel_apply_eq]
  by_cases hx : x.visible = true
  · rw [ite_eq_left hx, hx]
  · have hx' : x.visible = false := by
      cases h : x.visible with
      | false => rfl
      | true => exact absurd h hx
    rw [ite_eq_right hx, hx']
    simp [Real.exp_zero]

private lemma transKernel_zero : transKernel 0 = Kernel.id :=
  Kernel.ext fun x ↦ transKernel_zero_apply x

private lemma exp_neg_add (s t : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-(((s + t : ℝ≥0) : ℝ)))) =
      ENNReal.ofReal (Real.exp (-(s : ℝ))) * ENNReal.ofReal (Real.exp (-(t : ℝ))) := by
  rw [NNReal.coe_add, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

private lemma one_sub_exp_neg_add (s t : ℝ≥0) :
    ENNReal.ofReal (1 - Real.exp (-(((s + t : ℝ≥0) : ℝ)))) =
      ENNReal.ofReal (Real.exp (-(s : ℝ))) * ENNReal.ofReal (1 - Real.exp (-(t : ℝ))) +
        ENNReal.ofReal (1 - Real.exp (-(s : ℝ))) := by
  have hle_s : Real.exp (-(s : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [s.coe_nonneg])
  have hle_t : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [t.coe_nonneg])
  have hnonneg_t : 0 ≤ 1 - Real.exp (-(t : ℝ)) := sub_nonneg.mpr hle_t
  have hnonneg_s : 0 ≤ 1 - Real.exp (-(s : ℝ)) := sub_nonneg.mpr hle_s
  have hreal : 1 - Real.exp (-(((s + t : ℝ≥0) : ℝ))) =
      Real.exp (-(s : ℝ)) * (1 - Real.exp (-(t : ℝ))) + (1 - Real.exp (-(s : ℝ))) := by
    rw [NNReal.coe_add, neg_add, Real.exp_add]
    ring
  rw [hreal, ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le hnonneg_t) hnonneg_s,
    ENNReal.ofReal_mul (Real.exp_pos _).le]

private lemma transKernel_comp_C0 (s t : ℝ≥0) (x : State) :
    ((transKernel t ∘ₖ transKernel s) x) (visibleSet false) =
      if x.visible = true then 0
      else ENNReal.ofReal (Real.exp (-(s : ℝ))) * ENNReal.ofReal (Real.exp (-(t : ℝ))) := by
  rw [Kernel.comp_apply' _ _ _ (measurableSet_visibleSet false)]
  have hmeas : Measurable (fun y : State ↦ transKernel t y (visibleSet false)) :=
    (transKernel t).measurable_coe (measurableSet_visibleSet false)
  by_cases hx : x.visible = true
  · have hs : transKernel s x = visibleDirac true := by
      rw [transKernel_apply_eq s x, ite_eq_left hx]
    rw [hs, ite_eq_left hx, visibleDirac, lintegral_dirac' _ hmeas,
      transKernel_C0 t ⟨true, false⟩]
    simp
  · have hs : transKernel s x =
        ENNReal.ofReal (Real.exp (-(s : ℝ))) • visibleDirac false +
          ENNReal.ofReal (1 - Real.exp (-(s : ℝ))) • visibleDirac true := by
      rw [transKernel_apply_eq s x, ite_eq_right hx]
    rw [hs, ite_eq_right hx, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, visibleDirac, visibleDirac, lintegral_dirac' _ hmeas,
      lintegral_dirac' _ hmeas, transKernel_C0 t ⟨false, false⟩, transKernel_C0 t ⟨true, false⟩]
    simp

private lemma transKernel_comp_C1 (s t : ℝ≥0) (x : State) :
    ((transKernel t ∘ₖ transKernel s) x) (visibleSet true) =
      if x.visible = true then 1
      else ENNReal.ofReal (Real.exp (-(s : ℝ))) *
             ENNReal.ofReal (1 - Real.exp (-(t : ℝ))) +
           ENNReal.ofReal (1 - Real.exp (-(s : ℝ))) := by
  rw [Kernel.comp_apply' _ _ _ (measurableSet_visibleSet true)]
  have hmeas : Measurable (fun y : State ↦ transKernel t y (visibleSet true)) :=
    (transKernel t).measurable_coe (measurableSet_visibleSet true)
  by_cases hx : x.visible = true
  · have hs : transKernel s x = visibleDirac true := by
      rw [transKernel_apply_eq s x, ite_eq_left hx]
    rw [hs, ite_eq_left hx, visibleDirac, lintegral_dirac' _ hmeas,
      transKernel_C1 t ⟨true, false⟩]
    simp
  · have hs : transKernel s x =
        ENNReal.ofReal (Real.exp (-(s : ℝ))) • visibleDirac false +
          ENNReal.ofReal (1 - Real.exp (-(s : ℝ))) • visibleDirac true := by
      rw [transKernel_apply_eq s x, ite_eq_right hx]
    rw [hs, ite_eq_right hx, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, visibleDirac, visibleDirac, lintegral_dirac' _ hmeas,
      lintegral_dirac' _ hmeas, transKernel_C1 t ⟨false, false⟩, transKernel_C1 t ⟨true, false⟩]
    simp

private lemma isTransitionSemigroup_transKernel : Kernel.IsTransitionSemigroup transKernel where
  isMarkovKernel := inferInstance
  zero := transKernel_zero
  add := by
    intro s t
    refine Kernel.ext fun x ↦ ?_
    refine measure_ext_state ?_ ?_
    · rw [transKernel_C0 (s + t) x, transKernel_comp_C0 s t x]
      by_cases hx : x.visible = true
      · rw [ite_eq_left hx, ite_eq_left hx]
      · rw [ite_eq_right hx, ite_eq_right hx]
        exact exp_neg_add s t
    · rw [transKernel_C1 (s + t) x, transKernel_comp_C1 s t x]
      by_cases hx : x.visible = true
      · rw [ite_eq_left hx, ite_eq_left hx]
      · rw [ite_eq_right hx, ite_eq_right hx]
        exact one_sub_exp_neg_add s t

/-! ### The Markov property -/

private lemma proc_const_on_gt (x : State) (hx : x.visible = false) (r : ℝ≥0) {ω ω' : ℝ}
    (hω : r < expTime ω) (hω' : r < expTime ω') :
    proc x r ω = proc x r ω' := by
  cases x with
  | mk a b =>
    simp only at hx
    rw [hx]
    simp [proc, not_le.mpr hω, not_le.mpr hω']

set_option warn.classDefReducibility false in
private def dichotomySpace (s : ℝ≥0) : MeasurableSpace ℝ where
  MeasurableSet' A :=
    A ∩ {ω : ℝ | s < expTime ω} = ∅ ∨ {ω : ℝ | s < expTime ω} ⊆ A
  measurableSet_empty := Or.inl (by simp)
  measurableSet_compl := by
    intro A hA
    rcases hA with h | h
    · right
      intro ω hω hAc
      have hmem : ω ∈ A ∩ {ω : ℝ | s < expTime ω} := ⟨hAc, hω⟩
      rw [h] at hmem
      exact hmem
    · left
      ext ω
      constructor
      · rintro ⟨hAc, hω⟩
        exact hAc (h hω)
      · intro hω
        exact (Set.notMem_empty ω hω).elim
  measurableSet_iUnion := by
    intro f hf
    by_cases hex : ∃ n, {ω : ℝ | s < expTime ω} ⊆ f n
    · obtain ⟨n, hn⟩ := hex
      right
      intro ω hω
      exact Set.mem_iUnion.mpr ⟨n, hn hω⟩
    · left
      have hall : ∀ n, f n ∩ {ω : ℝ | s < expTime ω} = ∅ := by
        intro n
        rcases hf n with h | h
        · exact h
        · exact absurd h fun hsub ↦ hex ⟨n, hsub⟩
      ext ω
      constructor
      · rintro ⟨hmem, hω⟩
        rcases Set.mem_iUnion.mp hmem with ⟨n, hn⟩
        have hmem' : ω ∈ f n ∩ {ω : ℝ | s < expTime ω} := ⟨hn, hω⟩
        rw [hall n] at hmem'
        exact hmem'
      · intro hω
        exact (Set.notMem_empty ω hω).elim

private lemma comap_proc_le_dichotomySpace (x : State) (hx : x.visible = false) {r s : ℝ≥0}
    (hrs : r ≤ s) :
    MeasurableSpace.comap (proc x r) inferInstance ≤ dichotomySpace s := by
  intro A hA
  rcases hA with ⟨B, _, rfl⟩
  let ω0 : ℝ := (s : ℝ) + 1
  have hω0pos : 0 < ω0 := by positivity
  have hω0 : s < expTime ω0 := by
    rw [← NNReal.coe_lt_coe, expTime_coe_of_pos hω0pos]
    change (s : ℝ) < (s : ℝ) + 1
    linarith
  have hrω0 : r < expTime ω0 := lt_of_le_of_lt hrs hω0
  by_cases hB : proc x r ω0 ∈ B
  · right
    intro ω hω
    have hrω : r < expTime ω := lt_of_le_of_lt hrs hω
    have hconst : proc x r ω = proc x r ω0 := proc_const_on_gt x hx r hrω hrω0
    rw [Set.mem_preimage, hconst]
    exact hB
  · left
    ext ω
    constructor
    · rintro ⟨hmem, hω⟩
      have hrω : r < expTime ω := lt_of_le_of_lt hrs hω
      have hconst : proc x r ω = proc x r ω0 := proc_const_on_gt x hx r hrω hrω0
      rw [Set.mem_preimage] at hmem
      rw [hconst] at hmem
      exact hB hmem
    · intro hω
      exact (Set.notMem_empty ω hω).elim

private lemma filtration_induced_le_dichotomySpace (x : State) (hx : x.visible = false) (s : ℝ≥0) :
    (Filtration.induced (proc x) (proc_measurable x)) s ≤ dichotomySpace s := by
  change (⨆ r ≤ s, MeasurableSpace.comap (proc x r) inferInstance) ≤ dichotomySpace s
  exact iSup₂_le fun r hrs ↦ comap_proc_le_dichotomySpace x hx hrs

private lemma dichotomy_of_measurableSet (x : State) (hx : x.visible = false) (s : ℝ≥0)
    {A : Set ℝ} (hA : MeasurableSet[(Filtration.induced (proc x) (proc_measurable x)) s] A) :
    A ∩ {ω : ℝ | s < expTime ω} = ∅ ∨ {ω : ℝ | s < expTime ω} ⊆ A :=
  (filtration_induced_le_dichotomySpace x hx s) A hA

private lemma adapted_proc (x : State) :
    Adapted (Filtration.induced (proc x) (proc_measurable x)) (proc x) := by
  intro t
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (proc x t) inferInstance ≤
    (Filtration.induced (proc x) (proc_measurable x)) t
  change MeasurableSpace.comap (proc x t) inferInstance ≤
    ⨆ r ≤ t, MeasurableSpace.comap (proc x r) inferInstance
  exact le_iSup₂ (f := fun r (_ : r ≤ t) ↦ MeasurableSpace.comap (proc x r) inferInstance) t le_rfl

private lemma proc_visibleSet_preimage (x : State) (s : ℝ≥0) (b : Bool) :
    (proc x s) ⁻¹' visibleSet b =
      if x.visible = true then (if b = true then Set.univ else ∅)
      else (if b = true then {ω : ℝ | expTime ω ≤ s} else {ω : ℝ | s < expTime ω}) := by
  ext ω
  by_cases hx : x.visible = true
  · rw [ite_eq_left hx]
    by_cases hb : b = true
    · rw [ite_eq_left hb]
      simp [visibleSet, proc, hx, hb]
    · have hb' : b = false := by cases b <;> simp_all
      rw [ite_eq_right hb, hb']
      simp [visibleSet, proc, hx]
  · have hx' : x.visible = false := by
      cases h : x.visible with
      | false => rfl
      | true => exact absurd h hx
    rw [ite_eq_right hx]
    by_cases hb : b = true
    · rw [ite_eq_left hb]
      simp [visibleSet, proc, hx', hb]
    · have hb' : b = false := by cases b <;> simp_all
      rw [ite_eq_right hb, hb']
      simp [visibleSet, proc, hx']

private lemma measure_eq_smul_visibleDirac (μ : Measure State) :
    μ = μ (visibleSet false) • visibleDirac false + μ (visibleSet true) • visibleDirac true := by
  refine measure_ext_state ?_ ?_
  · rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      visibleDirac_visible_eq false false, visibleDirac_visible_eq true false]
    simp
  · rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      visibleDirac_visible_eq false true, visibleDirac_visible_eq true true]
    simp

private lemma restrict_map_proc_visibleSet (x : State) (s : ℝ≥0) (A : Set ℝ) {b : Bool} :
    ((expMeasure 1).restrict A).map (proc x s) (visibleSet b) =
      if x.visible = true then (if b = true then (expMeasure 1) A else 0)
      else (if b = true then (expMeasure 1) (A ∩ {ω : ℝ | expTime ω ≤ s})
            else (expMeasure 1) (A ∩ {ω : ℝ | s < expTime ω})) := by
  rw [Measure.map_apply (proc_measurable x s) (measurableSet_visibleSet b),
    Measure.restrict_apply (proc_measurable x s (measurableSet_visibleSet b)),
    proc_visibleSet_preimage]
  by_cases hx : x.visible = true <;> by_cases hb : b = true <;>
    simp [hx, hb, Set.inter_comm]

private lemma comp_smul_visibleDirac (κ : Kernel State State) (a0 a1 : ℝ≥0∞) :
    κ ∘ₘ (a0 • visibleDirac false + a1 • visibleDirac true) =
      a0 • κ ⟨false, false⟩ + a1 • κ ⟨true, false⟩ := by
  ext B hB
  rw [Measure.bind_apply hB κ.aemeasurable, Measure.add_apply, Measure.smul_apply,
    Measure.smul_apply, smul_eq_mul, smul_eq_mul, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, visibleDirac, visibleDirac,
    lintegral_dirac' _ (κ.measurable_coe hB), lintegral_dirac' _ (κ.measurable_coe hB)]
  rfl

private lemma transKernel_comp_visible_coeff (s t : ℝ≥0) (c0 c1 : ℝ≥0∞) :
    transKernel (t - s) ∘ₘ (c0 • visibleDirac false + c1 • visibleDirac true) =
      (c0 * ENNReal.ofReal (Real.exp (-((t - s : ℝ≥0) : ℝ)))) • visibleDirac false +
        (c0 * ENNReal.ofReal (1 - Real.exp (-((t - s : ℝ≥0) : ℝ))) + c1) • visibleDirac true := by
  rw [comp_smul_visibleDirac]
  have h0 : transKernel (t - s) ⟨false, false⟩ =
      ENNReal.ofReal (Real.exp (-((t - s : ℝ≥0) : ℝ))) • visibleDirac false +
        ENNReal.ofReal (1 - Real.exp (-((t - s : ℝ≥0) : ℝ))) • visibleDirac true := by
    rw [transKernel_apply_eq]
    simp
  have h1 : transKernel (t - s) ⟨true, false⟩ = visibleDirac true := by
    rw [transKernel_apply_eq]
    simp
  rw [h0, h1, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]

private lemma measure_inter_le_eq_add_Ioc {A : Set ℝ} (hA : MeasurableSet A) {s t : ℝ≥0}
    (hst : s ≤ t) (hsub : {ω : ℝ | s < expTime ω} ⊆ A) :
    (expMeasure 1) (A ∩ {ω : ℝ | expTime ω ≤ t}) =
      (expMeasure 1) {ω : ℝ | s < expTime ω ∧ expTime ω ≤ t} +
        (expMeasure 1) (A ∩ {ω : ℝ | expTime ω ≤ s}) := by
  have hset : A ∩ {ω : ℝ | expTime ω ≤ t} =
      {ω : ℝ | s < expTime ω ∧ expTime ω ≤ t} ∪ (A ∩ {ω : ℝ | expTime ω ≤ s}) := by
    ext ω
    constructor
    · rintro ⟨hAω, hle⟩
      by_cases hs : expTime ω ≤ s
      · exact Or.inr ⟨hAω, hs⟩
      · exact Or.inl ⟨not_le.mp hs, hle⟩
    · rintro (⟨h1, h2⟩ | ⟨hAω, h2⟩)
      · exact ⟨hsub h1, h2⟩
      · exact ⟨hAω, le_trans h2 hst⟩
  have hdisj : Disjoint {ω : ℝ | s < expTime ω ∧ expTime ω ≤ t}
      (A ∩ {ω : ℝ | expTime ω ≤ s}) := by
    rw [Set.disjoint_left]
    rintro ω ⟨h1, _⟩ ⟨_, h2⟩
    exact (not_le.mpr h1) h2
  have hmeas2 : MeasurableSet (A ∩ {ω : ℝ | expTime ω ≤ s}) :=
    hA.inter (expTime_measurable (measurableSet_Iic (a := s)))
  rw [hset, measure_union hdisj hmeas2]

private lemma restrict_map_proc_C0 (x : State) (s : ℝ≥0) (A : Set ℝ) :
    ((expMeasure 1).restrict A).map (proc x s) (visibleSet false) =
      if x.visible = true then 0 else (expMeasure 1) (A ∩ {ω : ℝ | s < expTime ω}) := by
  rw [restrict_map_proc_visibleSet x s A (b := false)]
  by_cases hx : x.visible = true <;> simp [hx]

private lemma restrict_map_proc_C1 (x : State) (s : ℝ≥0) (A : Set ℝ) :
    ((expMeasure 1).restrict A).map (proc x s) (visibleSet true) =
      if x.visible = true then (expMeasure 1) A
      else (expMeasure 1) (A ∩ {ω : ℝ | expTime ω ≤ s}) := by
  rw [restrict_map_proc_visibleSet x s A (b := true)]
  by_cases hx : x.visible = true <;> simp [hx]

private lemma subset_le_of_inter_empty {A : Set ℝ} {s : ℝ≥0}
    (h : A ∩ {ω : ℝ | s < expTime ω} = ∅) :
    A ⊆ {ω : ℝ | expTime ω ≤ s} := by
  intro ω hω
  by_contra hle
  have hs : s < expTime ω := not_le.mp hle
  have hmem : ω ∈ A ∩ {ω : ℝ | s < expTime ω} := ⟨hω, hs⟩
  rw [h] at hmem
  exact hmem

private lemma inter_gt_empty_of_inter_empty {A : Set ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (h : A ∩ {ω : ℝ | s < expTime ω} = ∅) :
    A ∩ {ω : ℝ | t < expTime ω} = ∅ := by
  ext ω
  constructor
  · rintro ⟨hA, ht⟩
    have hs : s < expTime ω := lt_of_le_of_lt hst ht
    have hmem : ω ∈ A ∩ {ω : ℝ | s < expTime ω} := ⟨hA, hs⟩
    rw [h] at hmem
    exact hmem
  · intro hω
    exact (Set.notMem_empty ω hω).elim

private lemma inter_le_eq_of_inter_empty {A : Set ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (h : A ∩ {ω : ℝ | s < expTime ω} = ∅) :
    A ∩ {ω : ℝ | expTime ω ≤ t} = A := by
  ext ω
  constructor
  · rintro ⟨hA, _⟩
    exact hA
  · intro hA
    refine ⟨hA, ?_⟩
    have hle : expTime ω ≤ s := subset_le_of_inter_empty h hA
    exact le_trans hle hst

private lemma restrict_map_proc_eq (x : State) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set ℝ} (hA : MeasurableSet[(Filtration.induced (proc x) (proc_measurable x)) s] A) :
    ((expMeasure 1).restrict A).map (proc x t) =
      transKernel (t - s) ∘ₘ ((expMeasure 1).restrict A).map (proc x s) := by
  set μs := ((expMeasure 1).restrict A).map (proc x s)
  set μt := ((expMeasure 1).restrict A).map (proc x t)
  have hcs0 : μs (visibleSet false) =
      if x.visible = true then 0 else (expMeasure 1) (A ∩ {ω : ℝ | s < expTime ω}) :=
    restrict_map_proc_C0 x s A
  have hcs1 : μs (visibleSet true) =
      if x.visible = true then (expMeasure 1) A
      else (expMeasure 1) (A ∩ {ω : ℝ | expTime ω ≤ s}) :=
    restrict_map_proc_C1 x s A
  have hct0 : μt (visibleSet false) =
      if x.visible = true then 0 else (expMeasure 1) (A ∩ {ω : ℝ | t < expTime ω}) :=
    restrict_map_proc_C0 x t A
  have hct1 : μt (visibleSet true) =
      if x.visible = true then (expMeasure 1) A
      else (expMeasure 1) (A ∩ {ω : ℝ | expTime ω ≤ t}) :=
    restrict_map_proc_C1 x t A
  have hcoeff0 : μt (visibleSet false) =
      μs (visibleSet false) * ENNReal.ofReal (Real.exp (-((t - s : ℝ≥0) : ℝ))) := by
    by_cases hx : x.visible = true
    · rw [hct0, hcs0, ite_eq_left hx, ite_eq_left hx, zero_mul]
    · rw [hct0, hcs0, ite_eq_right hx, ite_eq_right hx]
      have hx' : x.visible = false := by
        cases h : x.visible with
        | false => rfl
        | true => exact absurd h hx
      have hD := dichotomy_of_measurableSet x hx' s hA
      rcases hD with h0 | hsub
      · rw [h0, inter_gt_empty_of_inter_empty hst h0, measure_empty, zero_mul]
      · have hDt : A ∩ {ω : ℝ | t < expTime ω} = {ω : ℝ | t < expTime ω} := by
          ext ω
          constructor
          · rintro ⟨_, h⟩
            exact h
          · intro h
            exact ⟨hsub (lt_of_le_of_lt hst h), h⟩
        have hDs : A ∩ {ω : ℝ | s < expTime ω} = {ω : ℝ | s < expTime ω} := by
          ext ω
          constructor
          · rintro ⟨_, h⟩
            exact h
          · intro h
            exact ⟨hsub h, h⟩
        rw [hDt, hDs, measure_expTime_gt_mul_exp hst]
  have hcoeff1 : μt (visibleSet true) =
      μs (visibleSet false) * ENNReal.ofReal (1 - Real.exp (-((t - s : ℝ≥0) : ℝ))) +
        μs (visibleSet true) := by
    by_cases hx : x.visible = true
    · rw [hct1, hcs0, hcs1, ite_eq_left hx, ite_eq_left hx, ite_eq_left hx, zero_mul, zero_add]
    · rw [hct1, hcs0, hcs1, ite_eq_right hx, ite_eq_right hx, ite_eq_right hx]
      have hx' : x.visible = false := by
        cases h : x.visible with
        | false => rfl
        | true => exact absurd h hx
      have hD := dichotomy_of_measurableSet x hx' s hA
      rcases hD with h0 | hsub
      · have hAt : A ∩ {ω : ℝ | expTime ω ≤ t} = A := inter_le_eq_of_inter_empty hst h0
        have hAs : A ∩ {ω : ℝ | expTime ω ≤ s} = A :=
          inter_le_eq_of_inter_empty le_rfl h0
        rw [hAt, hAs, h0, measure_empty, zero_mul, zero_add]
      · have hAm : MeasurableSet A :=
          (Filtration.induced (proc x) (proc_measurable x)).le s A hA
        have hDs : A ∩ {ω : ℝ | s < expTime ω} = {ω : ℝ | s < expTime ω} := by
          ext ω
          constructor
          · rintro ⟨_, h⟩
            exact h
          · intro h
            exact ⟨hsub h, h⟩
        rw [hDs, measure_inter_le_eq_add_Ioc hAm hst hsub,
          ← measure_expTime_gt_mul_one_sub_exp hst]
  rw [measure_eq_smul_visibleDirac μt, measure_eq_smul_visibleDirac μs,
    transKernel_comp_visible_coeff, hcoeff0, hcoeff1]

private lemma hasTransitionKernels_proc (x : State) :
    HasTransitionKernels (proc x) (Filtration.induced (proc x) (proc_measurable x))
      (fun s t ↦ transKernel (t - s)) (expMeasure 1) where
  adapted := adapted_proc x
  isMarkovKernel := fun _ _ _ ↦ inferInstance
  condProb := by
    intro s t hst B hB
    have hiff := Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict
      (P := expMeasure 1)
      (𝓖 := (Filtration.induced (proc x) (proc_measurable x)) s)
      (h𝓖 := (Filtration.induced (proc x) (proc_measurable x)).le s)
      (hξ := adapted_proc x s)
      (hη := proc_measurable x t)
      (κ := transKernel (t - s))
    exact hiff.mpr (fun A hA ↦ restrict_map_proc_eq x hst hA) hB

/-! ### The stopping time and the first-jump state -/

private lemma tau_le_set (x : State) (t : ℝ≥0) :
    {ω : ℝ | tau x ω ≤ ((t : ℝ≥0) : WithTop ℝ≥0)} =
      if x.visible = true then (if (1 : ℝ≥0) ≤ t then Set.univ else ∅)
      else if (1 : ℝ≥0) ≤ t then Set.univ else {ω : ℝ | expTime ω ≤ t} := by
  ext ω
  rw [Set.mem_ofPred_eq]
  by_cases hx : x.visible = true
  · rw [ite_eq_left hx, tau_apply, ite_eq_left hx]
    by_cases ht : (1 : ℝ≥0) ≤ t
    · rw [ite_eq_left ht]
      exact ⟨fun _ ↦ Set.mem_univ ω, fun _ ↦ WithTop.coe_le_coe.mpr ht⟩
    · rw [ite_eq_right ht, Set.mem_empty_iff_false]
      exact iff_false_intro fun h ↦ ht (WithTop.coe_le_coe.mp h)
  · rw [ite_eq_right hx, tau_apply, ite_eq_right hx]
    by_cases ht : (1 : ℝ≥0) ≤ t
    · rw [ite_eq_left ht]
      exact ⟨fun _ ↦ Set.mem_univ ω,
        fun _ ↦ WithTop.coe_le_coe.mpr (le_trans (min_le_right _ _) ht)⟩
    · rw [ite_eq_right ht, Set.mem_ofPred_eq, WithTop.coe_le_coe, min_le_iff]
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd h ht
      · intro h
        exact Or.inl h

private lemma isStoppingTime_tau (x : State) :
    IsStoppingTime (Filtration.induced (proc x) (proc_measurable x)) (tau x) := by
  intro t
  rw [tau_le_set]
  by_cases hx : x.visible = true
  · rw [ite_eq_left hx]
    by_cases ht : (1 : ℝ≥0) ≤ t
    · rw [ite_eq_left ht]
      exact MeasurableSet.univ
    · rw [ite_eq_right ht]
      exact (Filtration.induced (proc x) (proc_measurable x) t).measurableSet_empty
  · have hx' : x.visible = false := by
      cases h : x.visible with
      | false => rfl
      | true => exact absurd h hx
    rw [ite_eq_right hx]
    by_cases ht : (1 : ℝ≥0) ≤ t
    · rw [ite_eq_left ht]
      exact MeasurableSet.univ
    · rw [ite_eq_right ht]
      have hpre : {ω : ℝ | expTime ω ≤ t} = (proc x t) ⁻¹' visibleSet true := by
        ext ω
        simp [visibleSet, proc, hx', decide_eq_true_eq]
      rw [hpre]
      exact adapted_proc x t (measurableSet_visibleSet true)

private lemma mem_proc_iff_visible (x : State) (t : ℝ≥0) (ω : ℝ) {B : Set State}
    (hB : MeasurableSet B) :
    proc x t ω ∈ B ↔ (⟨(proc x t ω).visible, false⟩ : State) ∈ B := by
  cases h : proc x t ω with
  | mk a b =>
    have h1 : (⟨a, b⟩ : State) ∈ B ↔ (⟨a, false⟩ : State) ∈ B :=
      mem_of_measurable_iff_visible hB a b false
    simpa [h] using h1

private lemma mem_proc_at_tau_iff (x : State) (hx : x.visible = false) (ω : ℝ)
    {B : Set State} (hB : MeasurableSet B) :
    proc x (min (expTime ω) 1) ω ∈ B ↔
      if expTime ω ≤ 1 then (⟨true, false⟩ : State) ∈ B
      else (⟨false, false⟩ : State) ∈ B := by
  by_cases hT : expTime ω ≤ 1
  · rw [ite_eq_left hT, show min (expTime ω) 1 = expTime ω from min_eq_left hT]
    have hv : (proc x (expTime ω) ω).visible = true := by
      cases x with
      | mk a b =>
        simp only at hx
        rw [hx]
        simp [proc]
    rw [mem_proc_iff_visible x (expTime ω) ω hB, hv]
  · have hT' : 1 < expTime ω := lt_of_not_ge hT
    rw [ite_eq_right hT, show min (expTime ω) 1 = 1 from min_eq_right (le_of_lt hT')]
    have hv : (proc x 1 ω).visible = false := by
      cases x with
      | mk a b =>
        simp only at hx
        rw [hx]
        simp [proc, not_le.mpr hT']
    rw [mem_proc_iff_visible x 1 ω hB, hv]

private lemma mem_proc_one_iff_of_visible_true (x : State) (hx : x.visible = true) (ω : ℝ)
    {B : Set State} (hB : MeasurableSet B) :
    proc x 1 ω ∈ B ↔ (⟨true, false⟩ : State) ∈ B := by
  have hv : (proc x 1 ω).visible = true := by
    cases x with
    | mk a b =>
      simp only at hx
      rw [hx]
      simp [proc]
  rw [mem_proc_iff_visible x 1 ω hB, hv]

private lemma measure_first_jump_state (x : State) {B : Set State} (hB : MeasurableSet B) :
    (expMeasure 1) {ω : ℝ | ∃ t : ℝ≥0, tau x ω = t ∧ proc x t ω ∈ B} =
      if x.visible = true then visibleDirac true B
      else ENNReal.ofReal (1 - Real.exp (-((1 : ℝ≥0) : ℝ))) * visibleDirac true B +
           ENNReal.ofReal (Real.exp (-((1 : ℝ≥0) : ℝ))) * visibleDirac false B := by
  classical
  by_cases hx : x.visible = true
  · rw [ite_eq_left hx]
    have hset : {ω : ℝ | ∃ t : ℝ≥0, tau x ω = t ∧ proc x t ω ∈ B} =
        {ω : ℝ | proc x 1 ω ∈ B} := by
      ext ω
      have ht1 : tau x ω = ((1 : ℝ≥0) : WithTop ℝ≥0) := by
        rw [tau_apply, ite_eq_left hx]
      constructor
      · rintro ⟨t, ht, hmem⟩
        have hteq : (1 : ℝ≥0) = t := by
          rw [ht1] at ht
          exact WithTop.coe_eq_coe.mp ht
        rw [hteq]
        exact hmem
      · intro hmem
        exact ⟨1, ht1, hmem⟩
    rw [hset]
    have hsetB : {ω : ℝ | proc x 1 ω ∈ B} =
        if (⟨true, false⟩ : State) ∈ B then Set.univ else ∅ := by
      ext ω
      rw [Set.mem_ofPred_eq, mem_proc_one_iff_of_visible_true x hx ω hB]
      by_cases hmem : (⟨true, false⟩ : State) ∈ B <;> simp [hmem]
    rw [hsetB]
    by_cases hmem : (⟨true, false⟩ : State) ∈ B
    · rw [ite_eq_left hmem, measure_univ, visibleDirac_apply true hB,
        Set.indicator_of_mem hmem, Pi.one_apply]
    · rw [ite_eq_right hmem, measure_empty, visibleDirac_apply true hB,
        Set.indicator_of_notMem hmem]
  · have hx' : x.visible = false := by
      cases h : x.visible with
      | false => rfl
      | true => exact absurd h hx
    rw [ite_eq_right hx]
    have hset : {ω : ℝ | ∃ t : ℝ≥0, tau x ω = t ∧ proc x t ω ∈ B} =
        (if (⟨true, false⟩ : State) ∈ B then {ω : ℝ | expTime ω ≤ 1} else ∅) ∪
          (if (⟨false, false⟩ : State) ∈ B then {ω : ℝ | 1 < expTime ω} else ∅) := by
      ext ω
      have htau : tau x ω = ((min (expTime ω) 1 : ℝ≥0) : WithTop ℝ≥0) := by
        rw [tau_apply, ite_eq_right hx]
      have hiff : (∃ t : ℝ≥0, tau x ω = t ∧ proc x t ω ∈ B) ↔
          proc x (min (expTime ω) 1) ω ∈ B := by
        constructor
        · rintro ⟨t, ht, hmem⟩
          have hteq : min (expTime ω) 1 = t := by
            rw [htau] at ht
            exact WithTop.coe_eq_coe.mp ht
          rw [hteq]
          exact hmem
        · intro hmem
          exact ⟨min (expTime ω) 1, htau, hmem⟩
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      rw [hiff, mem_proc_at_tau_iff x hx' ω hB]
      by_cases hT : expTime ω ≤ 1
      · by_cases h1 : (⟨true, false⟩ : State) ∈ B <;>
          by_cases h0 : (⟨false, false⟩ : State) ∈ B <;> simp [hT, h1, h0]
      · have hT' : (1 : ℝ≥0) < expTime ω := lt_of_not_ge hT
        by_cases h1 : (⟨true, false⟩ : State) ∈ B <;>
          by_cases h0 : (⟨false, false⟩ : State) ∈ B <;> simp [hT, hT', h1, h0]
    rw [hset]
    have hdisj : Disjoint (if (⟨true, false⟩ : State) ∈ B then {ω : ℝ | expTime ω ≤ 1} else ∅)
        (if (⟨false, false⟩ : State) ∈ B then {ω : ℝ | 1 < expTime ω} else ∅) := by
      by_cases h1 : (⟨true, false⟩ : State) ∈ B <;> by_cases h0 : (⟨false, false⟩ : State) ∈ B <;>
        simp [h1, h0, Set.disjoint_left]
    have hmeas2 : MeasurableSet
        (if (⟨false, false⟩ : State) ∈ B then {ω : ℝ | 1 < expTime ω} else ∅) := by
      by_cases h0 : (⟨false, false⟩ : State) ∈ B
      · rw [ite_eq_left h0]
        have hset1 : {ω : ℝ | (1 : ℝ≥0) < expTime ω} = {ω : ℝ | expTime ω ≤ 1}ᶜ := by
          ext ω
          exact not_le.symm
        rw [hset1]
        exact (expTime_measurable (measurableSet_Iic (a := (1 : ℝ≥0)))).compl
      · rw [ite_eq_right h0]
        exact MeasurableSet.empty
    rw [measure_union hdisj hmeas2]
    rw [visibleDirac_apply true hB, visibleDirac_apply false hB]
    by_cases h1 : (⟨true, false⟩ : State) ∈ B <;> by_cases h0 : (⟨false, false⟩ : State) ∈ B
    · rw [ite_eq_left h1, ite_eq_left h0, measure_expTime_le 1, measure_expTime_gt 1,
        Set.indicator_of_mem h1, Set.indicator_of_mem h0, Pi.one_apply, Pi.one_apply,
        mul_one, mul_one]
    · rw [ite_eq_left h1, ite_eq_right h0, measure_expTime_le 1,
        Set.indicator_of_mem h1, Set.indicator_of_notMem h0]
      simp
    · rw [ite_eq_right h1, ite_eq_left h0, measure_expTime_gt 1,
        Set.indicator_of_notMem h1, Set.indicator_of_mem h0]
      simp
    · rw [ite_eq_right h1, ite_eq_right h0,
        Set.indicator_of_notMem h1, Set.indicator_of_notMem h0]
      simp

private noncomputable def tauIntegral (x : State) : ℝ≥0∞ :=
  ∫⁻ ω, timeToENNReal (tau x ω) ∂(expMeasure 1)

private lemma tau_eq_of_visible_eq {x y : State} (h : x.visible = y.visible) :
    tau x = tau y := by
  funext ω
  rw [tau_apply, tau_apply, h]

private lemma tauIntegral_eq_of_visible_eq {x y : State} (h : x.visible = y.visible) :
    tauIntegral x = tauIntegral y := by
  rw [tauIntegral, tauIntegral, tau_eq_of_visible_eq h]

private noncomputable def alphaVisible (a : Bool) : Measure State :=
  if a then
    (tauIntegral ⟨true, false⟩)⁻¹ • visibleDirac true
  else
    (tauIntegral ⟨false, false⟩)⁻¹ •
      (ENNReal.ofReal (1 - Real.exp (-((1 : ℝ≥0) : ℝ))) • visibleDirac true +
       ENNReal.ofReal (Real.exp (-((1 : ℝ≥0) : ℝ))) • visibleDirac false)

private noncomputable def alphaKernel : Kernel State State where
  toFun x := alphaVisible x.visible
  measurable' := (measurable_from_top (f := alphaVisible)).comp measurable_visible

private lemma alphaKernel_apply (x : State) {B : Set State} (hB : MeasurableSet B) :
    alphaKernel x B =
      (tauIntegral x)⁻¹ * (expMeasure 1) {ω : ℝ | ∃ t : ℝ≥0, tau x ω = t ∧ proc x t ω ∈ B} := by
  by_cases hx : x.visible = true
  · have htau : tauIntegral x = tauIntegral ⟨true, false⟩ :=
      tauIntegral_eq_of_visible_eq hx
    change alphaVisible x.visible B = _
    rw [hx, alphaVisible, ite_eq_left rfl, Measure.smul_apply, smul_eq_mul,
      measure_first_jump_state x hB, ite_eq_left hx, ← htau]
  · have hx' : x.visible = false := by
      cases h : x.visible with
      | false => rfl
      | true => exact absurd h hx
    have htau : tauIntegral x = tauIntegral ⟨false, false⟩ :=
      tauIntegral_eq_of_visible_eq hx'
    change alphaVisible x.visible B = _
    rw [hx', alphaVisible, ite_eq_right (by decide), Measure.smul_apply, Measure.add_apply,
      Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      measure_first_jump_state x hB, ite_eq_right hx, ← htau]

/-! ### Failure of the exponential law and of independence -/

private lemma expMeasure_Ioi {c : ℝ} (hc : 0 < c) {a : ℝ} (ha : 0 ≤ a) :
    (expMeasure c) (Set.Ioi a) = ENNReal.ofReal (Real.exp (-(c * a))) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hc
  have hset : Set.Ioi a = (Set.Iic a)ᶜ := by
    ext x
    simp [Set.mem_Ioi]
  have hmeas : MeasurableSet (Set.Iic a) := measurableSet_Iic
  have hIic : (expMeasure c) (Set.Iic a) = ENNReal.ofReal (1 - Real.exp (-(c * a))) := by
    rw [← ofReal_measureReal (μ := expMeasure c) (s := Set.Iic a)]
    congr 1
    rw [← cdf_eq_real (μ := expMeasure c) a, cdf_expMeasure_eq hc]
    simp [ha]
  rw [hset, prob_compl_eq_one_sub hmeas, hIic]
  exact exp_neg_compl_one (c * a) (mul_nonneg hc.le ha)

private lemma expMeasure_Ioi_one {c : ℝ} (hc : 0 < c) :
    (expMeasure c) (Set.Ioi (1 : ℝ)) = ENNReal.ofReal (Real.exp (-c)) := by
  simpa using expMeasure_Ioi hc (zero_le_one : (0 : ℝ) ≤ 1)

private lemma not_hasLaw_expMeasure (x : State) {c : ℝ} (hc : 0 < c) :
    ¬ HasLaw (fun ω : ℝ ↦ (((tau x ω).untopD 0 : ℝ≥0) : ℝ)) (expMeasure c) (expMeasure 1) := by
  intro hlaw
  have hmeas_set : MeasurableSet (Set.Ioi (1 : ℝ)) := measurableSet_Ioi
  have hle : ∀ ω, ((tau x ω).untopD 0 : ℝ≥0) ≤ 1 := by
    intro ω
    rw [tau_apply]
    by_cases hx : x.visible = true
    · simp [hx]
    · rw [ite_eq_right hx]
      exact min_le_right _ _
  have hempty : {ω : ℝ | (1 : ℝ) < (((tau x ω).untopD 0 : ℝ≥0) : ℝ)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact_mod_cast hle ω
  have hzero : (expMeasure 1) {ω : ℝ | (1 : ℝ) < (((tau x ω).untopD 0 : ℝ≥0) : ℝ)} = 0 := by
    rw [hempty, measure_empty]
  have hlaw_apply := hlaw.measure_eq (p := fun y : ℝ ↦ (1 : ℝ) < y) hmeas_set
  rw [hzero] at hlaw_apply
  change 0 = (expMeasure c) (Set.Ioi (1 : ℝ)) at hlaw_apply
  rw [expMeasure_Ioi_one hc] at hlaw_apply
  have hpos : ENNReal.ofReal (Real.exp (-c)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le.mpr (Real.exp_pos (-c))
  exact hpos hlaw_apply.symm

private lemma firstJumpState_visible_eq (x : State) (hx : x.visible = false) (ω : ℝ) :
    (proc x ((tau x ω).untopD 0) ω).visible = decide (expTime ω ≤ 1) := by
  have hx' : ¬ x.visible = true := by
    rw [hx]
    decide
  have htau : tau x ω = ((min (expTime ω) 1 : ℝ≥0) : WithTop ℝ≥0) := by
    rw [tau_apply, ite_eq_right hx']
  rw [htau, WithTop.untopD_coe]
  cases x with
  | mk a b =>
    simp only at hx
    rw [hx]
    by_cases hT : expTime ω ≤ 1
    · rw [show min (expTime ω) 1 = expTime ω from min_eq_left hT]
      simp [proc, hT]
    · have hT' : 1 < expTime ω := lt_of_not_ge hT
      rw [show min (expTime ω) 1 = 1 from min_eq_right (le_of_lt hT')]
      simp [proc, hT]

private lemma not_indepFun_firstJumpState :
    ¬ IndepFun (fun ω : ℝ ↦ proc (⟨false, false⟩ : State) ((tau ⟨false, false⟩ ω).untopD 0) ω)
      (tau (⟨false, false⟩ : State)) (expMeasure 1) := by
  let x0 : State := ⟨false, false⟩
  let Z : ℝ → State := fun ω ↦ proc x0 ((tau x0 ω).untopD 0) ω
  intro hindep
  have hA : MeasurableSet[MeasurableSpace.comap Z inferInstance]
      {ω : ℝ | Z ω ∈ visibleSet true} :=
    ⟨visibleSet true, measurableSet_visibleSet true, rfl⟩
  have hD : MeasurableSet[MeasurableSpace.comap (tau x0) inferInstance]
      {ω : ℝ | tau x0 ω ≤ ((1 / 2 : ℝ≥0) : WithTop ℝ≥0)} :=
    ⟨Set.Iic ((1 / 2 : ℝ≥0) : WithTop ℝ≥0), measurableSet_Iic, rfl⟩
  have hAset : {ω : ℝ | Z ω ∈ visibleSet true} = {ω : ℝ | expTime ω ≤ 1} := by
    ext ω
    have hvis : (Z ω).visible = decide (expTime ω ≤ 1) :=
      firstJumpState_visible_eq x0 rfl ω
    simp only [visibleSet, Set.mem_ofPred_eq]
    rw [hvis, decide_eq_true_eq]
  have hDset : {ω : ℝ | tau x0 ω ≤ ((1 / 2 : ℝ≥0) : WithTop ℝ≥0)} =
      {ω : ℝ | expTime ω ≤ (1 / 2 : ℝ≥0)} := by
    ext ω
    rw [Set.mem_ofPred_eq, tau_apply, ite_eq_right (by decide : ¬ x0.visible = true),
      WithTop.coe_le_coe]
    change min (expTime ω) 1 ≤ (1 / 2 : ℝ≥0) ↔ expTime ω ≤ (1 / 2 : ℝ≥0)
    rw [min_le_iff]
    constructor
    · rintro (h | h)
      · exact h
      · exact absurd h (by norm_num)
    · intro h
      exact Or.inl h
  have hinter : {ω : ℝ | Z ω ∈ visibleSet true} ∩
      {ω : ℝ | tau x0 ω ≤ ((1 / 2 : ℝ≥0) : WithTop ℝ≥0)} =
      {ω : ℝ | expTime ω ≤ (1 / 2 : ℝ≥0)} := by
    rw [hAset, hDset]
    ext ω
    constructor
    · rintro ⟨_, h⟩
      exact h
    · intro h
      exact ⟨le_trans h (by norm_num), h⟩
  have hEq := hindep.meas_inter hA hD
  rw [hinter, hAset, hDset, measure_expTime_le (1 / 2 : ℝ≥0), measure_expTime_le 1] at hEq
  have hA0 : 0 ≤ 1 - Real.exp (-((1 : ℝ≥0) : ℝ)) := by
    have h1 : Real.exp (-((1 : ℝ≥0) : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hB0 : 0 ≤ 1 - Real.exp (-((1 / 2 : ℝ≥0) : ℝ)) := by
    have h1 : Real.exp (-((1 / 2 : ℝ≥0) : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  rw [← ENNReal.ofReal_mul hA0] at hEq
  have h := congrArg ENNReal.toReal hEq
  simp only [ENNReal.toReal_ofReal hB0, ENNReal.toReal_ofReal (mul_nonneg hA0 hB0)] at h
  have hBpos : 0 < 1 - Real.exp (-((1 / 2 : ℝ≥0) : ℝ)) := by
    have h1 : Real.exp (-((1 / 2 : ℝ≥0) : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hA1 : 1 - Real.exp (-((1 : ℝ≥0) : ℝ)) < 1 := by
    have h1 : 0 < Real.exp (-((1 : ℝ≥0) : ℝ)) := Real.exp_pos _
    linarith
  have hAeq1 : 1 - Real.exp (-((1 : ℝ≥0) : ℝ)) = 1 := by
    have h2 : (1 - Real.exp (-((1 : ℝ≥0) : ℝ))) * (1 - Real.exp (-((1 / 2 : ℝ≥0) : ℝ))) =
        1 * (1 - Real.exp (-((1 / 2 : ℝ≥0) : ℝ))) := by
      rw [one_mul, ← h]
    exact mul_right_cancel₀ (ne_of_gt hBpos) h2
  linarith

/-! ### Failure of the embedded chain representation -/

private lemma timeToENNReal_tau_pos (x : State) (ω : ℝ) :
    0 < timeToENNReal (tau x ω) := by
  have hpos : (0 : WithTop ℝ≥0) < tau x ω := tau_pos x ω
  have hne : tau x ω ≠ ⊤ := tau_ne_top x ω
  change 0 < WithTop.recTopCoe (C := fun _ ↦ ℝ≥0∞) ∞ (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) (tau x ω)
  revert hpos hne
  refine WithTop.recTopCoe ?_ ?_ (tau x ω)
  · intro hpos hne
    exact absurd rfl hne
  · intro t hpos _
    change 0 < (t : ℝ≥0∞)
    exact_mod_cast (WithTop.coe_lt_coe.mp hpos)

private lemma timeToENNReal_tau_le_one (x : State) (ω : ℝ) :
    timeToENNReal (tau x ω) ≤ 1 := by
  have hle : tau x ω ≤ (1 : WithTop ℝ≥0) := tau_le_one x ω
  have hne : tau x ω ≠ ⊤ := tau_ne_top x ω
  change WithTop.recTopCoe (C := fun _ ↦ ℝ≥0∞) ∞ (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) (tau x ω) ≤ 1
  revert hle hne
  refine WithTop.recTopCoe ?_ ?_ (tau x ω)
  · intro hle hne
    exact absurd hle (not_le.mpr (WithTop.coe_lt_top 1))
  · intro t hle _
    change (t : ℝ≥0∞) ≤ 1
    exact_mod_cast (WithTop.coe_le_coe.mp hle)

private lemma not_isEmbeddedChain (x : State) (α' : Kernel State State)
    {Ω' : Type v} [MeasurableSpace Ω'] (P' : Measure Ω') (π : Ω' → ℝ)
    (Y : ℕ → Ω' → State) (γ : ℕ → Ω' → ℝ)
    (hπ : MeasurePreserving π P' (expMeasure 1)) :
    ¬ IsEmbeddedChain (fun t ↦ proc x t ∘ π) α' Y γ P' := by
  intro hchain
  have hP'prob : P' Set.univ = 1 := by
    have h := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) hπ.map_eq
    rw [Measure.map_apply hπ.measurable MeasurableSet.univ, Set.preimage_univ] at h
    simpa using h
  have hγpos_ae : ∀ᵐ ω ∂P', 0 < γ 0 ω := by
    have hγ_nonpos : P' {ω | ¬ 0 < γ 0 ω} = 0 := by
      have hmeas : MeasurableSet {x : ℝ | ¬ 0 < x} := by
        have hset : {x : ℝ | ¬ 0 < x} = Set.Iic (0 : ℝ) := by
          ext x
          simp [not_lt]
        rw [hset]
        exact measurableSet_Iic
      rw [(hchain.isChainWithClocks.hasLaw_clock 0).measure_eq hmeas]
      have hset : {x : ℝ | ¬ 0 < x} = Set.Iic (0 : ℝ) := by
        ext x
        simp [not_lt]
      rw [hset, measure_Iic_zero_expMeasure]
    rw [ae_iff]
    simpa using hγ_nonpos
  have hkey : ∀ᵐ ω ∂P',
      Y 0 ω = x ∧
      timeToENNReal (tau x (π ω)) = ENNReal.ofReal (γ 0 ω) / α' x Set.univ := by
    filter_upwards [hchain.eq_chain, hchain.jumpTime_eq] with ω heq hjump
    have hY0 : Y 0 ω = x := by
      have hle : jumpTime (fun s ↦ proc x s (π ω)) 0 ≤ (0 : ℝ≥0) := by
        rw [Kallenberg.Internal.JumpProcess.jumpTime_zero]
        simp
      have hlt : (0 : ℝ≥0) < jumpTime (fun s ↦ proc x s (π ω)) 1 := by
        change (0 : WithTop ℝ≥0) < tau x (π ω)
        exact tau_pos x (π ω)
      have h := heq 0 0 hle hlt
      change proc x 0 (π ω) = Y 0 ω at h
      rw [proc_zero] at h
      exact h.symm
    have hsum : holdingSum α' (fun k ↦ Y k ω) (fun k ↦ γ k ω) 1 =
        ENNReal.ofReal (γ 0 ω) / α' x Set.univ := by
      simp [holdingSum, hY0]
    have hτeq : timeToENNReal (tau x (π ω)) =
        ENNReal.ofReal (γ 0 ω) / α' x Set.univ := by
      rw [tau, ← hsum]
      exact hjump 1
    exact ⟨hY0, hτeq⟩
  set r := α' x Set.univ with hr_def
  by_cases hr0 : r = 0
  · have hcontra : ∀ᵐ ω ∂P', False := by
      filter_upwards [hγpos_ae, hkey] with ω hγpos hk
      have hγ0 : ENNReal.ofReal (γ 0 ω) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero]
        exact not_le.mpr hγpos
      rw [hr0, ENNReal.div_zero hγ0] at hk
      have hle := timeToENNReal_tau_le_one x (π ω)
      rw [hk.2] at hle
      exact absurd hle (not_le.mpr (by simp : (1 : ℝ≥0∞) < ∞))
    have hzero : P' Set.univ = 0 := by
      have h := ae_iff.mp hcontra
      rw [show {ω : Ω' | ¬ False} = Set.univ by simp] at h
      exact h
    rw [hP'prob] at hzero
    exact one_ne_zero hzero
  · by_cases hrtop : r = ∞
    · have hcontra : ∀ᵐ ω ∂P', False := by
        filter_upwards [hγpos_ae, hkey] with ω hγpos hk
        rw [hrtop, ENNReal.div_top] at hk
        have hpos := timeToENNReal_tau_pos x (π ω)
        rw [hk.2] at hpos
        exact absurd hpos (not_lt.mpr le_rfl)
      have hzero : P' Set.univ = 0 := by
        have h := ae_iff.mp hcontra
        rw [show {ω : Ω' | ¬ False} = Set.univ by simp] at h
        exact h
      rw [hP'prob] at hzero
      exact one_ne_zero hzero
    · have hγle_ae : ∀ᵐ ω ∂P', γ 0 ω ≤ r.toReal := by
        filter_upwards [hkey] with ω hk
        have hτle := timeToENNReal_tau_le_one x (π ω)
        rw [hk.2] at hτle
        have hofReal : ENNReal.ofReal (γ 0 ω) ≤ r := by
          have h := (ENNReal.div_le_iff hr0 hrtop).mp hτle
          simpa using h
        exact (ENNReal.ofReal_le_iff_le_toReal hrtop).mp hofReal
      have hzero : P' {ω | r.toReal < γ 0 ω} = 0 := by
        have h := ae_iff.mp hγle_ae
        simpa [not_le] using h
      have hpos_measure : P' {ω | r.toReal < γ 0 ω} ≠ 0 := by
        have hlaw := hchain.isChainWithClocks.hasLaw_clock 0
        have hmeas : MeasurableSet {x : ℝ | r.toReal < x} := measurableSet_Ioi
        rw [hlaw.measure_eq (p := fun y : ℝ ↦ r.toReal < y) hmeas]
        change (expMeasure 1) (Set.Ioi r.toReal) ≠ 0
        rw [expMeasure_Ioi one_pos (le_of_lt (ENNReal.toReal_pos hr0 hrtop))]
        rw [ne_eq, ENNReal.ofReal_eq_zero]
        exact not_le.mpr (Real.exp_pos (-(1 * r.toReal)))
      exact hpos_measure hzero

/-- A counterexample for the reading of [kallenberg2021], Lemma 13.2 (i), (ii) and Theorem 13.3,
that uses first jump times on the given realizations and allows a σ-field that does not separate
points. There is a homogeneous pure jump Markov family with a common transition semigroup, a rate
kernel, and first jump times that are stopping times bounded by `1`. From every state the first jump
time has no exponential law of positive rate. From some state the location at the first jump is
dependent on its time. From every state there is no embedded-chain representation for any rate
kernel on any extension by a measure-preserving map. -/
theorem exists_isPureJumpPath_not_exponential_not_indepFun_not_isEmbeddedChain :
    ∃ (S Ω : Type) (_ : MeasurableSpace S) (m : MeasurableSpace Ω) (P : @Measure Ω m) (μ : ℝ≥0 → Kernel S S) (α : Kernel S S) (X : S → ℝ≥0 → Ω → S)
      (hXm : ∀ x t, Measurable (X x t)) (τ : S → Ω → WithTop ℝ≥0),
      IsProbabilityMeasure P ∧ Kernel.IsTransitionSemigroup μ ∧ (∀ x ω, τ x ω = jumpTime (fun t ↦ X x t ω) 1) ∧
        (∀ x, (∀ ω, X x 0 ω = x) ∧ (∀ ω, IsPureJumpPath fun t ↦ X x t ω) ∧
          HasTransitionKernels (X x) (Filtration.induced (X x) (hXm x)) (fun s t ↦ μ (t - s)) P ∧
          IsStoppingTime (Filtration.induced (X x) (hXm x)) (τ x) ∧ (∀ ω, τ x ω ≤ 1) ∧
          ∀ B, MeasurableSet B → α x B = (∫⁻ ω, timeToENNReal (τ x ω) ∂P)⁻¹ * P {ω | ∃ t : ℝ≥0, τ x ω = t ∧ X x t ω ∈ B}) ∧
        (∀ (x : S) (c : ℝ), 0 < c → ¬ HasLaw (fun ω ↦ (((τ x ω).untopD 0 : ℝ≥0) : ℝ)) (expMeasure c) P) ∧
        (∃ x, ¬ IndepFun (fun ω ↦ X x ((τ x ω).untopD 0) ω) (τ x) P) ∧
        ∀ (x : S) (α' : Kernel S S) (Ω' : Type v) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → S) (γ : ℕ → Ω' → ℝ),
          MeasurePreserving π P' P → ¬ IsEmbeddedChain (fun t ↦ X x t ∘ π) α' Y γ P' := by
  refine ⟨State, ℝ, nodeStateMeasurableSpace, inferInstance, expMeasure 1, transKernel, alphaKernel,
    proc, proc_measurable, tau, ?_⟩
  refine ⟨inferInstance, isTransitionSemigroup_transKernel, fun x ω ↦ rfl, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨fun ω ↦ proc_zero x ω, fun ω ↦ proc_isPureJumpPath x ω,
      hasTransitionKernels_proc x, isStoppingTime_tau x, fun ω ↦ tau_le_one x ω, ?_⟩
    exact fun B hB ↦ alphaKernel_apply x hB
  · exact fun x c hc ↦ not_hasLaw_expMeasure x hc
  · exact ⟨⟨false, false⟩, not_indepFun_firstJumpState⟩
  · intro x α' Ω' m' P' π Y γ hπ
    exact @not_isEmbeddedChain x α' Ω' m' P' π Y γ hπ

end Kallenberg.Internal.PureJump
