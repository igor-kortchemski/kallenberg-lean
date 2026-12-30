/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation

/-! # Auxiliary results: a counterexample without regular paths

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.LocalMartingales`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

private noncomputable def counterexampleMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private abbrev counterexampleSpace : Type :=
  NullMeasurableSpace ℝ counterexampleMeasure

private noncomputable def counterexampleMeasureCompletion : Measure counterexampleSpace :=
  counterexampleMeasure.completion

private noncomputable def counterexampleReal : counterexampleSpace → ℝ :=
  fun ω => (ω : ℝ)

private noncomputable def counterexampleTime : counterexampleSpace → ℝ≥0 :=
  fun ω => Real.toNNReal (counterexampleReal ω)

private noncomputable abbrev counterexampleMeasurableSpace : MeasurableSpace counterexampleSpace :=
  NullMeasurableSpace.instMeasurableSpace (α := ℝ) (μ := counterexampleMeasure)

private noncomputable def counterexampleFiltration : Filtration ℝ≥0 counterexampleMeasurableSpace :=
  Filtration.const ℝ≥0 counterexampleMeasurableSpace le_rfl

private noncomputable def counterexampleProcess (t : ℝ≥0) (ω : counterexampleSpace) : ℝ :=
  if counterexampleTime ω = t then 1 else 0

private lemma counterexampleProbability : IsProbabilityMeasure counterexampleMeasureCompletion := by
  rw [isProbabilityMeasure_iff]
  have h := Measure.completion_apply (μ := counterexampleMeasure) (s := (Set.univ : Set ℝ))
  have h2 : counterexampleMeasure (Set.univ : Set ℝ) = 1 := by
    rw [counterexampleMeasure, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  exact h.trans h2

private lemma counterexampleMeasure_toNNReal_singleton (t : ℝ≥0) :
    counterexampleMeasure {x : ℝ | Real.toNNReal x = t} = 0 := by
  by_cases ht : t = 0
  · subst t
    have hset : {x : ℝ | Real.toNNReal x = (0 : ℝ≥0)} = Set.Iic 0 := by
      ext x
      simp [Real.toNNReal_eq_zero]
    rw [hset, counterexampleMeasure, Measure.restrict_apply measurableSet_Iic]
    have hI : Set.Iic (0 : ℝ) ∩ Set.Icc (0 : ℝ) 1 = {0} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx0, hx1, _⟩
        exact le_antisymm hx0 hx1
      · rintro rfl
        simp
    rw [hI, measure_singleton]
  · have hset : {x : ℝ | Real.toNNReal x = t} = {(t : ℝ)} := by
      ext x
      exact Real.toNNReal_eq_iff_eq_coe ht
    rw [hset, counterexampleMeasure, Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton _)

private lemma measurable_counterexampleTime : Measurable counterexampleTime := by
  have h1 : Measurable counterexampleReal := by
    exact measurable_id.mono
      (le_eventuallyMeasurableSpace (m := inferInstance) (l := ae counterexampleMeasure)) le_rfl
  exact measurable_real_toNNReal.comp h1

private lemma ae_mem_Icc :
    ∀ᵐ ω ∂counterexampleMeasureCompletion, counterexampleReal ω ∈ Set.Icc (0 : ℝ) 1 := by
  change ∀ᵐ x : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), x ∈ Set.Icc (0 : ℝ) 1
  exact ae_restrict_mem measurableSet_Icc

private lemma ae_counterexampleTime_le_one :
    ∀ᵐ ω ∂counterexampleMeasureCompletion, counterexampleTime ω ≤ 1 := by
  filter_upwards [ae_mem_Icc] with ω hω
  change Real.toNNReal (counterexampleReal ω) ≤ (1 : ℝ≥0)
  rw [Real.toNNReal_le_iff_le_coe]
  simpa using hω.2

private lemma measure_counterexampleTime_eq (t : ℝ≥0) :
    counterexampleMeasureCompletion {ω : counterexampleSpace | counterexampleTime ω = t} = 0 := by
  change counterexampleMeasure.completion {x : ℝ | Real.toNNReal x = t} = 0
  have h := Measure.completion_apply (μ := counterexampleMeasure) (s := {x : ℝ | Real.toNNReal x = t})
  exact h.trans (counterexampleMeasure_toNNReal_singleton t)

private lemma ae_counterexampleTime_ne_zero :
    ∀ᵐ ω ∂counterexampleMeasureCompletion, counterexampleTime ω ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  change counterexampleMeasureCompletion {ω : counterexampleSpace | counterexampleTime ω = 0} = 0
  exact measure_counterexampleTime_eq 0

private lemma ae_counterexampleProcess_eq_zero (t : ℝ≥0) :
    counterexampleProcess t =ᵐ[counterexampleMeasureCompletion] 0 := by
  rw [Filter.EventuallyEq, ae_iff]
  simp only [Pi.zero_apply]
  have hset : {ω : counterexampleSpace | ¬ counterexampleProcess t ω = 0} =
      {ω : counterexampleSpace | counterexampleTime ω = t} := by
    ext ω
    by_cases h : counterexampleTime ω = t <;> simp [counterexampleProcess, h]
  rw [hset]
  exact measure_counterexampleTime_eq t

private lemma counterexampleFiltration_isRightContinuous :
    counterexampleFiltration.IsRightContinuous := by
  refine ⟨fun i => ?_⟩
  exact (Filtration.rightCont counterexampleFiltration).le i

private lemma counterexampleFiltration_isCompleteFor :
    counterexampleFiltration.IsCompleteFor counterexampleMeasureCompletion := by
  refine ⟨?_, ?_⟩
  · change counterexampleMeasure.completion.IsComplete
    infer_instance
  · intro t A hA
    have hcomp : counterexampleMeasureCompletion.IsComplete := by
      change counterexampleMeasure.completion.IsComplete
      infer_instance
    exact hcomp.out' A hA

private lemma measurable_counterexampleProcess (t : ℝ≥0) :
    Measurable[counterexampleMeasurableSpace] (counterexampleProcess t) := by
  have hpre : MeasurableSet[counterexampleMeasurableSpace]
      {ω : counterexampleSpace | counterexampleTime ω = t} :=
    measurable_counterexampleTime (measurableSet_singleton t)
  have hfun : counterexampleProcess t =
      {ω : counterexampleSpace | counterexampleTime ω = t}.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases h : counterexampleTime ω = t <;> simp [counterexampleProcess, h]
  rw [hfun]
  exact measurable_const.indicator hpre

private lemma stronglyAdapted_counterexampleProcess :
    StronglyAdapted counterexampleFiltration counterexampleProcess := by
  intro t
  have h : Measurable[counterexampleMeasurableSpace] (counterexampleProcess t) :=
    measurable_counterexampleProcess t
  change StronglyMeasurable[counterexampleMeasurableSpace] (counterexampleProcess t)
  exact h.stronglyMeasurable

private lemma isLocalMartingale_counterexampleProcess :
    IsLocalMartingale counterexampleFiltration counterexampleMeasureCompletion counterexampleProcess := by
  refine ⟨stronglyAdapted_counterexampleProcess, ?_⟩
  refine ⟨fun _ _ => ⊤, isLocalizingSequence_const_top _ _, ?_⟩
  intro n
  have hzero_mart : Martingale (0 : ℝ≥0 → counterexampleSpace → ℝ)
      counterexampleFiltration counterexampleMeasureCompletion :=
    martingale_zero ℝ counterexampleFiltration counterexampleMeasureCompletion
  let g : ℝ≥0 → counterexampleSpace → ℝ :=
    fun t ω => stoppedProcess counterexampleProcess (fun _ => ⊤) t ω -
      counterexampleProcess 0 ω
  have hg : StronglyAdapted counterexampleFiltration g := by
    intro t
    simp only [g, stoppedProcess_const_top]
    change StronglyMeasurable[counterexampleMeasurableSpace]
      (fun ω => counterexampleProcess t ω - counterexampleProcess 0 ω)
    exact (measurable_counterexampleProcess t).stronglyMeasurable.sub
      (measurable_counterexampleProcess 0).stronglyMeasurable
  have heq : ∀ t, (0 : ℝ≥0 → counterexampleSpace → ℝ) t =ᵐ[counterexampleMeasureCompletion] g t := by
    intro t
    filter_upwards [ae_counterexampleProcess_eq_zero t, ae_counterexampleProcess_eq_zero 0] with ω ht h0
    simp [g, stoppedProcess_const_top, ht, h0]
  exact hzero_mart.congr hg heq

private noncomputable def counterexampleTimes (n : ℕ) (ω : counterexampleSpace) : WithTop ℝ≥0 :=
  if n = 0 then (counterexampleTime ω : WithTop ℝ≥0) else ⊤

private noncomputable def counterexampleStoppedProcess : ℝ≥0 → counterexampleSpace → ℝ :=
  stoppedProcess counterexampleProcess (counterexampleTimes 0)

private local instance counterexampleProbabilityInstance :
    IsProbabilityMeasure counterexampleMeasureCompletion :=
  counterexampleProbability

private lemma isStoppingTime_counterexampleTimes (n : ℕ) :
    IsStoppingTime counterexampleFiltration (counterexampleTimes n) := by
  intro t
  by_cases hn : n = 0
  · subst n
    have hpre : MeasurableSet[counterexampleMeasurableSpace]
        {ω : counterexampleSpace | counterexampleTime ω ≤ t} :=
      measurable_counterexampleTime measurableSet_Iic
    have hset : {ω : counterexampleSpace | counterexampleTimes 0 ω ≤ (t : WithTop ℝ≥0)} =
        {ω : counterexampleSpace | counterexampleTime ω ≤ t} := by
      ext ω
      simp [counterexampleTimes]
      exact WithTop.coe_le_coe
    rw [hset]
    change MeasurableSet[counterexampleMeasurableSpace]
      {ω : counterexampleSpace | counterexampleTime ω ≤ t}
    exact hpre
  · have hset : {ω : counterexampleSpace | counterexampleTimes n ω ≤ (t : WithTop ℝ≥0)} = ∅ := by
      ext ω
      simp [counterexampleTimes, hn]
      exact WithTop.not_top_le_coe t
    rw [hset]
    exact MeasurableSet.empty

private lemma isLocalizingSequence_counterexampleTimes :
    IsLocalizingSequence counterexampleFiltration counterexampleTimes counterexampleMeasureCompletion := by
  refine { isStoppingTime := isStoppingTime_counterexampleTimes,
           tendsto_top := ?_,
           mono := ?_ }
  · filter_upwards with ω
    rw [WithTop.tendsto_nhds_top_iff]
    intro i
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    have htop : counterexampleTimes n ω = ⊤ := by
      simp [counterexampleTimes, hn0]
    rw [htop]
    exact WithTop.coe_lt_top i
  · filter_upwards with ω a b hab
    by_cases hb : b = 0
    · have ha : a = 0 := Nat.eq_zero_of_le_zero (hb ▸ hab)
      subst a
      subst b
      exact le_rfl
    · have hbtop : counterexampleTimes b ω = ⊤ := by
        simp [counterexampleTimes, hb]
      change counterexampleTimes a ω ≤ counterexampleTimes b ω
      rw [hbtop]
      exact le_top

private lemma stoppedProcess_counterexampleProcess_zero_eq (t : ℝ≥0) (ω : counterexampleSpace) :
    stoppedProcess counterexampleProcess (counterexampleTimes 0) t ω =
      if counterexampleTime ω ≤ t then 1 else 0 := by
  by_cases h : counterexampleTime ω ≤ t
  · have hge : counterexampleTimes 0 ω ≤ (t : WithTop ℝ≥0) := by
      rw [show counterexampleTimes 0 ω = (counterexampleTime ω : WithTop ℝ≥0) by
        simp [counterexampleTimes]; rfl]
      exact WithTop.coe_le_coe.mpr h
    rw [stoppedProcess_eq_of_ge hge]
    have hunt : (counterexampleTimes 0 ω).untopA = counterexampleTime ω := by
      rw [show counterexampleTimes 0 ω = (counterexampleTime ω : WithTop ℝ≥0) by
        simp [counterexampleTimes]; rfl]
      rfl
    simp [counterexampleProcess, hunt, h]
  · have hlt : t < counterexampleTime ω := lt_of_not_ge h
    have hle : (t : WithTop ℝ≥0) ≤ counterexampleTimes 0 ω := by
      rw [show counterexampleTimes 0 ω = (counterexampleTime ω : WithTop ℝ≥0) by
        simp [counterexampleTimes]; rfl]
      exact WithTop.coe_le_coe.mpr (le_of_lt hlt)
    rw [stoppedProcess_eq_of_le hle]
    have hne : counterexampleTime ω ≠ t := ne_of_gt hlt
    simp [counterexampleProcess, h, hne]

private lemma counterexampleStoppedProcess_eq (t : ℝ≥0) (ω : counterexampleSpace) :
    counterexampleStoppedProcess t ω =
      if counterexampleTime ω ≤ t then 1 else 0 :=
  stoppedProcess_counterexampleProcess_zero_eq t ω

private lemma counterexampleStoppedProcess_ae_zero :
    counterexampleStoppedProcess 0 =ᵐ[counterexampleMeasureCompletion] 0 := by
  filter_upwards [ae_counterexampleTime_ne_zero] with ω hne
  rw [counterexampleStoppedProcess_eq]
  have hnot : ¬ counterexampleTime ω ≤ 0 := by
    intro hle
    exact hne (le_antisymm hle (zero_le))
  simp [hnot]

private lemma counterexampleStoppedProcess_ae_one :
    counterexampleStoppedProcess 1 =ᵐ[counterexampleMeasureCompletion] 1 := by
  filter_upwards [ae_counterexampleTime_le_one] with ω hle
  rw [counterexampleStoppedProcess_eq]
  simp [hle]

private lemma counterexampleStoppedProcess_stopped_martingale_ae_zero
    {σ : ℕ → counterexampleSpace → WithTop ℝ≥0} (n : ℕ)
    (hmart : Martingale (fun t ω => stoppedProcess counterexampleStoppedProcess (σ n) t ω -
      counterexampleStoppedProcess 0 ω) counterexampleFiltration counterexampleMeasureCompletion) :
    (fun ω => stoppedProcess counterexampleStoppedProcess (σ n) 1 ω -
      counterexampleStoppedProcess 0 ω) =ᵐ[counterexampleMeasureCompletion] 0 := by
  let Nn : ℝ≥0 → counterexampleSpace → ℝ :=
    fun t ω => stoppedProcess counterexampleStoppedProcess (σ n) t ω - counterexampleStoppedProcess 0 ω
  have hNn : Martingale Nn counterexampleFiltration counterexampleMeasureCompletion := hmart
  have hNn_zero : Nn 0 = fun _ => (0 : ℝ) := by
    funext ω
    have hstop0 : stoppedProcess counterexampleStoppedProcess (σ n) 0 ω =
        counterexampleStoppedProcess 0 ω :=
      stoppedProcess_eq_of_le (u := counterexampleStoppedProcess) (τ := σ n) (i := 0) (ω := ω) zero_le
    simp [Nn, hstop0]
  have hcond : counterexampleMeasureCompletion[Nn 1 | counterexampleFiltration 0] = Nn 1 := by
    refine condExp_of_stronglyMeasurable (counterexampleFiltration.le 0) ?_ (hNn.integrable 1)
    change StronglyMeasurable[counterexampleMeasurableSpace] (Nn 1)
    exact hNn.stronglyMeasurable 1
  have hmg : counterexampleMeasureCompletion[Nn 1 | counterexampleFiltration 0] =ᵐ[counterexampleMeasureCompletion] Nn 0 :=
    hNn.condExp_ae_eq (show (0 : ℝ≥0) ≤ 1 by norm_num)
  have hN1_ae : Nn 1 =ᵐ[counterexampleMeasureCompletion] 0 := by
    rw [hcond, hNn_zero] at hmg
    exact hmg
  simpa [Nn] using hN1_ae

private lemma not_isLocalMartingale_counterexampleStoppedProcess :
    ¬ IsLocalMartingale counterexampleFiltration counterexampleMeasureCompletion
      counterexampleStoppedProcess := by
  intro hK
  rcases hK.exists_localizing with ⟨σ, hσ, hσmart⟩
  have hzero_all : ∀ᵐ ω ∂counterexampleMeasureCompletion, ∀ n,
      stoppedProcess counterexampleStoppedProcess (σ n) 1 ω -
        counterexampleStoppedProcess 0 ω = 0 :=
    ae_all_iff.2 fun n =>
      counterexampleStoppedProcess_stopped_martingale_ae_zero n (hσmart n)
  have hcomb : ∀ᵐ ω ∂counterexampleMeasureCompletion,
      (∀ n, stoppedProcess counterexampleStoppedProcess (σ n) 1 ω -
        counterexampleStoppedProcess 0 ω = 0) ∧
      Tendsto (fun n => σ n ω) atTop (𝓝 ⊤) ∧
      counterexampleStoppedProcess 0 ω = 0 ∧
      counterexampleStoppedProcess 1 ω = 1 := by
    filter_upwards [hzero_all, hσ.tendsto_top,
      counterexampleStoppedProcess_ae_zero, counterexampleStoppedProcess_ae_one]
      with ω hZ hL h0 h1
    exact ⟨hZ, hL, h0, h1⟩
  obtain ⟨ω, hZ, hL, h0, h1⟩ := hcomb.exists
  have hge : ∀ᶠ n in atTop, (1 : ℝ≥0) < σ n ω :=
    (WithTop.tendsto_nhds_top_iff (fun n => σ n ω)).1 hL 1
  obtain ⟨N, hN⟩ := eventually_atTop.1 hge
  have hle : (1 : WithTop ℝ≥0) ≤ σ N ω := le_of_lt (hN N le_rfl)
  have hstop : stoppedProcess counterexampleStoppedProcess (σ N) 1 ω =
      counterexampleStoppedProcess 1 ω :=
    stoppedProcess_eq_of_le (u := counterexampleStoppedProcess) (τ := σ N) (i := 1) (ω := ω) hle
  have hz := hZ N
  rw [hstop, h1, h0] at hz
  norm_num at hz

/-- Without right-continuity of the paths, a local martingale stopped at an optional time
need not be a local martingale. -/
theorem exists_isLocalMartingale_not_stoppedProcess :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (M : ℝ≥0 → Ω → ℝ)
      (τ : ℕ → Ω → WithTop ℝ≥0), IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧
        IsLocalizingSequence 𝓕 τ P ∧ IsLocalMartingale 𝓕 P M ∧
          ∃ n, ¬ IsLocalMartingale 𝓕 P (stoppedProcess M (τ n)) := by
  refine ⟨counterexampleSpace, counterexampleMeasurableSpace, counterexampleMeasureCompletion,
    counterexampleFiltration, counterexampleProcess, counterexampleTimes, ?_⟩
  refine ⟨counterexampleProbability, counterexampleFiltration_isRightContinuous,
    counterexampleFiltration_isCompleteFor, isLocalizingSequence_counterexampleTimes,
    isLocalMartingale_counterexampleProcess, ?_⟩
  exact ⟨0, by
    change ¬ IsLocalMartingale counterexampleFiltration counterexampleMeasureCompletion
      counterexampleStoppedProcess
    exact not_isLocalMartingale_counterexampleStoppedProcess⟩

end Kallenberg.Internal.StochasticCalculus
