/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.LiveCompletion
public import Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeInfinity
import Kallenberg.Internal.Semimartingales.RationalTimes
-- `import all` for the private `continuous_of_stoppedProcess_tendsto_top`, `isAnnouncedBy_top_const_nat`, `isLocalizingSequence_of_isAnnouncedBy_top`
import all Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeInfinity

/-! # Auxiliary results: Bounded centered announcements and infinite lifetime

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.BeforeLifetime`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

open Kallenberg.Internal.BrownianCalculus Kallenberg.Internal.StochasticCalculus

local instance boundedStopsProbabilityMeasureCompletion {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] :
    IsProbabilityMeasure P.completion :=
  Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion P

local instance boundedStopsRightContinuousCompleted {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] :
    (𝓕.completed P).IsRightContinuous :=
  (Kallenberg.Internal.BrownianCalculus.isRightContinuous_and_isCompleteFor_completed (Q := P) (𝓕 := 𝓕)).1

/-- The first rational time at which the process `N - N 0` exceeds level `n + 1` in absolute value.
-/
private noncomputable def crossingTime {Ω : Type*} (N : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  ⨅ q : ℚ≥0, if (n : ℝ) + 1 < |N (q : ℝ≥0) ω - N 0 ω| then ((q : ℝ≥0) : WithTop ℝ≥0) else ⊤

private lemma crossingTime_mono {Ω : Type*} (N : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Monotone fun n : ℕ ↦ crossingTime N n ω := by
  intro m n hmn
  unfold crossingTime
  refine iInf_mono ?_
  intro q
  by_cases h : (n : ℝ) + 1 < |N (q : ℝ≥0) ω - N 0 ω|
  · have hm : (m : ℝ) + 1 < |N (q : ℝ≥0) ω - N 0 ω| := by
      have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      exact lt_of_le_of_lt hle h
    rw [ite_eq_left hm, ite_eq_left h]
  · rw [ite_eq_right h]
    exact le_top

private lemma isStoppingTime_crossingTerm {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {N : ℝ≥0 → Ω → ℝ} (hN : IsStronglyProgressive 𝓕 N) (n : ℕ) (q : ℚ≥0) :
    IsStoppingTime 𝓕 (fun ω ↦
      if (n : ℝ) + 1 < |N (q : ℝ≥0) ω - N 0 ω| then ((q : ℝ≥0) : WithTop ℝ≥0) else ⊤) := by
  intro s
  by_cases hs : s < (q : ℝ≥0)
  · have hempty : {ω | (if (n : ℝ) + 1 < |N (q : ℝ≥0) ω - N 0 ω|
        then ((q : ℝ≥0) : WithTop ℝ≥0) else ⊤) ≤ (s : WithTop ℝ≥0)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      by_cases h : (n : ℝ) + 1 < |N (q : ℝ≥0) ω - N 0 ω|
      · rw [ite_eq_left h]
        exact not_le_of_gt (WithTop.coe_lt_coe.2 hs)
      · rw [ite_eq_right h]
        exact not_le_of_gt (WithTop.coe_lt_top s)
    rw [hempty]
    exact @MeasurableSet.empty Ω (𝓕 s)
  · have hset : {ω | (if (n : ℝ) + 1 < |N (q : ℝ≥0) ω - N 0 ω|
        then ((q : ℝ≥0) : WithTop ℝ≥0) else ⊤) ≤ (s : WithTop ℝ≥0)} =
        {ω | (n : ℝ) + 1 < |N (q : ℝ≥0) ω - N 0 ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      by_cases h : (n : ℝ) + 1 < |N (q : ℝ≥0) ω - N 0 ω|
      · rw [ite_eq_left h]
        exact ⟨fun _ ↦ h, fun _ ↦ WithTop.coe_le_coe.2 (le_of_not_gt hs)⟩
      · rw [ite_eq_right h]
        exact ⟨fun hle ↦ absurd hle (not_le_of_gt (WithTop.coe_lt_top s)), fun h' ↦ absurd h' h⟩
    rw [hset]
    have hqad : StronglyMeasurable[𝓕 (q : ℝ≥0)] (fun ω ↦ N (q : ℝ≥0) ω) := hN.stronglyAdapted (q : ℝ≥0)
    have h0ad : StronglyMeasurable[𝓕 (q : ℝ≥0)] (fun ω ↦ N 0 ω) :=
      (hN.stronglyAdapted 0).mono (𝓕.mono zero_le)
    have hmeas : MeasurableSet[𝓕 (q : ℝ≥0)]
        {ω | (n : ℝ) + 1 < |N (q : ℝ≥0) ω - N 0 ω|} := by
      have hdiff : Measurable[𝓕 (q : ℝ≥0)] (fun ω ↦ N (q : ℝ≥0) ω - N 0 ω) :=
        hqad.measurable.sub h0ad.measurable
      have hof : Measurable[𝓕 (q : ℝ≥0)] (fun ω ↦ |N (q : ℝ≥0) ω - N 0 ω|) :=
        (continuous_abs.measurable.comp hdiff)
      exact measurableSet_lt (mδ := 𝓕 (q : ℝ≥0)) measurable_const hof
    exact 𝓕.mono (le_of_not_gt hs) _ hmeas

private lemma isStoppingTime_crossingTime {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {N : ℝ≥0 → Ω → ℝ} (hN : IsStronglyProgressive 𝓕 N) (n : ℕ) :
    IsStoppingTime 𝓕 (crossingTime N n) := by
  unfold crossingTime
  exact IsStoppingTime.iInf (fun q ↦ isStoppingTime_crossingTerm hN n q)

private lemma abs_sub_initial_le_of_le_crossingTime {Ω : Type*} {N : ℝ≥0 → Ω → ℝ}
    {σ : Ω → WithTop ℝ≥0} {n : ℕ} {ω : Ω} {s : ℝ≥0}
    (hcont : Continuous fun t ↦ stoppedProcess N σ t ω)
    (hs : (s : WithTop ℝ≥0) ≤ min (σ ω) (crossingTime N n ω)) :
    |N s ω - N 0 ω| ≤ (n : ℝ) + 1 := by
  have hsσ : (s : WithTop ℝ≥0) ≤ σ ω := hs.trans (min_le_left _ _)
  have hsρ : (s : WithTop ℝ≥0) ≤ crossingTime N n ω := hs.trans (min_le_right _ _)
  by_contra hnot
  have hgt : (n : ℝ) + 1 < |N s ω - N 0 ω| := lt_of_not_ge hnot
  have hNs : stoppedProcess N σ s ω = N s ω := stoppedProcess_eq_of_le hsσ
  have hdiff : (n : ℝ) + 1 < |stoppedProcess N σ s ω - N 0 ω| := by
    simpa [hNs] using hgt
  have hs0 : 0 < s := by
    by_cases h0 : s = 0
    · exfalso
      subst s
      rw [stoppedProcess_zero_time] at hdiff
      simp at hdiff
      linarith
    · exact pos_iff_ne_zero.2 h0
  have hev : ∀ᶠ t in 𝓝 s, (n : ℝ) + 1 < |stoppedProcess N σ t ω - N 0 ω| :=
    ((hcont.sub continuous_const).abs.continuousAt).eventually (Ioi_mem_nhds hdiff)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.1 hev
  let δnn : ℝ≥0 := Real.toNNReal δ
  have hδnn : (δnn : ℝ) = δ := Real.coe_toNNReal δ hδpos.le
  let δ' : ℝ≥0 := min δnn (s / 2)
  have hδ'pos : 0 < δ' := lt_min (Real.toNNReal_pos.2 hδpos) (half_pos hs0)
  have hsub : s - δ' < s := tsub_lt_self hs0 hδ'pos
  obtain ⟨q, hq1, hq2⟩ := Kallenberg.Internal.Semimartingales.exists_nnrat_between hsub
  have hdist : dist (q : ℝ≥0) s < δ := by
    rw [NNReal.dist_eq]
    have hq_le : ((q : ℝ≥0) : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.2 hq2.le
    have h1 : |((q : ℝ≥0) : ℝ) - (s : ℝ)| = (s : ℝ) - ((q : ℝ≥0) : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.2 hq_le), neg_sub]
    rw [h1]
    have hδ'le : δ' ≤ s := (min_le_right _ _).trans (NNReal.half_le_self s)
    have h2 : (s : ℝ) - ((q : ℝ≥0) : ℝ) < (δ' : ℝ) := by
      have hq1r : (s : ℝ) - (δ' : ℝ) < ((q : ℝ≥0) : ℝ) := by
        have h := NNReal.coe_lt_coe.2 hq1
        rwa [NNReal.coe_sub hδ'le] at h
      linarith
    have h3 : (δ' : ℝ) ≤ (δ : ℝ) := by
      have h4 : (δ' : ℝ) ≤ (δnn : ℝ) := by exact_mod_cast min_le_left δnn (s / 2)
      linarith
    linarith
  have hgtq := hδ hdist
  have hqσ : ((q : ℝ≥0) : WithTop ℝ≥0) ≤ σ ω :=
    (WithTop.coe_lt_coe.2 hq2).le.trans hsσ
  rw [stoppedProcess_eq_of_le hqσ] at hgtq
  have hleρ : crossingTime N n ω ≤ ((q : ℝ≥0) : WithTop ℝ≥0) := by
    unfold crossingTime
    refine (iInf_le (fun q : ℚ≥0 =>
      if (n : ℝ) + 1 < |N (q : ℝ≥0) ω - N 0 ω| then ((q : ℝ≥0) : WithTop ℝ≥0) else ⊤) q).trans_eq ?_
    exact ite_eq_left hgtq
  have hcontra : (s : WithTop ℝ≥0) < (s : WithTop ℝ≥0) :=
    calc (s : WithTop ℝ≥0) ≤ crossingTime N n ω := hsρ
      _ ≤ ((q : ℝ≥0) : WithTop ℝ≥0) := hleρ
      _ < (s : WithTop ℝ≥0) := WithTop.coe_lt_coe.2 hq2
  exact lt_irrefl _ hcontra

private lemma eventually_lt_crossingTime {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {N : ℝ≥0 → Ω → ℝ} {σ : ℕ → Ω → WithTop ℝ≥0} {ζ : Ω → WithTop ℝ≥0}
    (hσ : IsAnnouncedBy 𝓕 P ζ σ)
    (hNloc : ∀ n, IsContinuousLocalMartingale 𝓕 P (stoppedProcess N (σ n)))
    (u : ℝ≥0) :
    ∀ᵐ ω ∂P, (u : WithTop ℝ≥0) < ζ ω → ∃ N₀ : ℕ, ∀ n ≥ N₀, (u : WithTop ℝ≥0) < crossingTime N n ω := by
  filter_upwards [hσ.tendsto, ae_all_iff.2 (fun m ↦ (hNloc m).continuous)] with ω hlim hcont
  intro hu
  obtain ⟨m, hm⟩ := (hlim.eventually (Ioi_mem_nhds hu)).exists
  have hv : ∃ v : ℝ≥0, u < v ∧ (v : WithTop ℝ≥0) < σ m ω := by
    cases hσm : σ m ω with
    | top => exact ⟨(u + 1 : ℝ≥0), lt_add_one u, WithTop.coe_lt_top (u + 1)⟩
    | coe c =>
      have huc : u < c := by
        rw [hσm] at hm
        exact WithTop.coe_lt_coe.1 hm
      obtain ⟨v, huv, hvc⟩ := exists_between huc
      exact ⟨v, huv, WithTop.coe_lt_coe.2 hvc⟩
  obtain ⟨v, huv, hvσ⟩ := hv
  have hNcontv : ContinuousOn (fun t ↦ N t ω) (Set.Icc 0 v) := by
    have heq : ∀ t ∈ Set.Icc (0:ℝ≥0) v, N t ω = stoppedProcess N (σ m) t ω := by
      intro t ht
      exact (stoppedProcess_eq_of_le ((WithTop.coe_le_coe.2 ht.2).trans hvσ.le)).symm
    exact (hcont m).continuousOn.congr heq
  have hAbsCont : ContinuousOn (fun t ↦ |N t ω - N 0 ω|) (Set.Icc 0 v) :=
    (hNcontv.sub continuousOn_const).abs
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := v)).bddAbove_image hAbsCont
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt B
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hle : (v : WithTop ℝ≥0) ≤ crossingTime N n ω := by
    unfold crossingTime
    refine le_iInf fun q ↦ ?_
    by_cases hq : (q : ℝ≥0) ≤ v
    · have hqI : (q : ℝ≥0) ∈ Set.Icc (0:ℝ≥0) v := ⟨zero_le, hq⟩
      have hqB : |N (q : ℝ≥0) ω - N 0 ω| ≤ B := hB ⟨(q:ℝ≥0), hqI, rfl⟩
      have hN₀' : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnot : ¬ ((n : ℝ) + 1 < |N (q : ℝ≥0) ω - N 0 ω|) := by
        linarith [hN₀, hqB, hN₀']
      rw [ite_eq_right hnot]
      exact le_top
    · have hvq : v < (q : ℝ≥0) := lt_of_not_ge hq
      have hvq' : (v : WithTop ℝ≥0) < ((q : ℝ≥0) : WithTop ℝ≥0) := WithTop.coe_lt_coe.2 hvq
      by_cases hcond : (n : ℝ) + 1 < |N (q : ℝ≥0) ω - N 0 ω|
      · rw [ite_eq_left hcond]
        exact hvq'.le
      · rw [ite_eq_right hcond]
        exact le_top
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 huv) hle

private theorem exists_bounded_martingale_announcing {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {ζ : Ω → WithTop ℝ≥0} {N : ℝ≥0 → Ω → ℝ} {σ : ℕ → Ω → WithTop ℝ≥0}
    (hNprog : IsStronglyProgressive 𝓕 N)
    (hσ : IsAnnouncedBy 𝓕 P ζ σ)
    (hNloc : ∀ n, IsContinuousLocalMartingale 𝓕 P (stoppedProcess N (σ n))) :
    ∃ σ' : ℕ → Ω → WithTop ℝ≥0, IsAnnouncedBy 𝓕 P ζ σ' ∧
      ∀ n, StronglyAdapted 𝓕 (stoppedProcess N (σ' n)) ∧
        Martingale (fun t ω ↦ stoppedProcess N (σ' n) t ω - N 0 ω) 𝓕 P ∧
        (∀ᵐ ω ∂P, Continuous fun t ↦ stoppedProcess N (σ' n) t ω) ∧
        ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ t, |stoppedProcess N (σ' n) t ω - N 0 ω| ≤ C := by
  let σ' : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (crossingTime N n ω) (σ n ω)
  have hρ_all : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, ((q : ℝ≥0) : WithTop ℝ≥0) < ζ ω →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ((q : ℝ≥0) : WithTop ℝ≥0) < crossingTime N n ω :=
    ae_all_iff.2 fun q ↦ eventually_lt_crossingTime hσ hNloc (q : ℝ≥0)
  have hσ' : IsAnnouncedBy 𝓕 P ζ σ' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n
      exact (isStoppingTime_crossingTime hNprog n).min (hσ.isStoppingTime n)
    · filter_upwards [hσ.mono] with ω hmono
      intro m n hmn
      exact min_le_min (crossingTime_mono N ω hmn) (hmono hmn)
    · filter_upwards [hσ.tendsto, hρ_all] with ω hσlim hρlim
      rw [tendsto_order]
      constructor
      · intro a ha
        cases a with
        | top => exact absurd ha (not_lt_of_ge le_top)
        | coe u =>
          have hq : ∃ q : ℚ≥0, (u : WithTop ℝ≥0) < ((q : ℝ≥0) : WithTop ℝ≥0) ∧
              ((q : ℝ≥0) : WithTop ℝ≥0) < ζ ω := by
            cases hζ : ζ ω with
            | top =>
              obtain ⟨q, h1, _⟩ := Kallenberg.Internal.Semimartingales.exists_nnrat_between (lt_add_one u)
              exact ⟨q, WithTop.coe_lt_coe.2 h1, WithTop.coe_lt_top (q : ℝ≥0)⟩
            | coe c =>
              have huc : u < c := by
                rw [hζ] at ha
                exact WithTop.coe_lt_coe.1 ha
              obtain ⟨q, h1, h2⟩ := Kallenberg.Internal.Semimartingales.exists_nnrat_between huc
              exact ⟨q, WithTop.coe_lt_coe.2 h1, WithTop.coe_lt_coe.2 h2⟩
          obtain ⟨q, huq, hqζ⟩ := hq
          have hσ_low : ∀ᶠ n : ℕ in atTop, (u : WithTop ℝ≥0) < σ n ω :=
            (tendsto_order.1 hσlim).1 (u : WithTop ℝ≥0) ha
          have hρ_q : ∀ᶠ n : ℕ in atTop, ((q : ℝ≥0) : WithTop ℝ≥0) < crossingTime N n ω := by
            obtain ⟨N₀, hN₀⟩ := hρlim q hqζ
            exact eventually_atTop.2 ⟨N₀, hN₀⟩
          have hρ_low : ∀ᶠ n : ℕ in atTop, (u : WithTop ℝ≥0) < crossingTime N n ω :=
            hρ_q.mono fun n hn ↦ lt_trans huq hn
          filter_upwards [hσ_low, hρ_low] with n hnσ hnρ
          exact lt_min hnρ hnσ
      · intro a ha
        have hupper := (tendsto_order.1 hσlim).2 a ha
        filter_upwards [hupper] with n hn
        exact lt_of_le_of_lt (min_le_right _ _) hn
    · filter_upwards [hσ.lt] with ω hlt hpos n
      exact lt_of_le_of_lt (min_le_right _ _) (hlt hpos n)
  refine ⟨σ', hσ', fun n ↦ ?_⟩
  have hσ'st : IsStoppingTime 𝓕 (σ' n) :=
    (isStoppingTime_crossingTime hNprog n).min (hσ.isStoppingTime n)
  have heq : stoppedProcess N (σ' n) =
      stoppedProcess (stoppedProcess N (σ n)) (crossingTime N n) := by
    rw [stoppedProcess_stoppedProcess']
  have hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ stoppedProcess N (σ' n) t ω := by
    filter_upwards [hNloc n |>.continuous] with ω hω
    rw [heq]
    exact continuous_stoppedProcess hω (crossingTime N n)
  have hbound : ∀ᵐ ω ∂P, ∀ t,
      |stoppedProcess N (σ' n) t ω - N 0 ω| ≤ (n : ℝ) + 1 := by
    filter_upwards [hNloc n |>.continuous] with ω hω t
    have hs : (((min (t : WithTop ℝ≥0) (σ' n ω)).untopA : ℝ≥0) : WithTop ℝ≥0) ≤
        min (σ n ω) (crossingTime N n ω) := by
      rw [coe_untopA_min]
      have hmin : σ' n ω = min (σ n ω) (crossingTime N n ω) := min_comm _ _
      rw [hmin]
      exact min_le_right _ _
    have hNs : stoppedProcess N (σ' n) t ω =
        N (((min (t : WithTop ℝ≥0) (σ' n ω)).untopA : ℝ≥0)) ω := rfl
    rw [hNs]
    exact abs_sub_initial_le_of_le_crossingTime hω hs
  have hMart_completed : Martingale (fun t ω ↦ stoppedProcess N (σ' n) t ω - N 0 ω)
      (𝓕.completed P) P.completion := by
    have hG_comp : (𝓕.completed P).IsCompleteFor P.completion :=
      (Kallenberg.Internal.BrownianCalculus.isRightContinuous_and_isCompleteFor_completed (Q := P) (𝓕 := 𝓕)).2
    have hNcomp : IsContinuousLocalMartingale (𝓕.completed P) P.completion
        (stoppedProcess N (σ n)) :=
      Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_completed (Q := P) (𝓕 := 𝓕) (hNloc n)
    have hrcQ : ∀ᵐ ω ∂P.completion, IsRightContinuous fun t ↦ stoppedProcess N (σ n) t ω := by
      filter_upwards [hNloc n |>.continuous] with ω hω
      exact hω.isRightContinuous
    have hτQ : IsStoppingTime (𝓕.completed P) (crossingTime N n) :=
      Kallenberg.Internal.BrownianCalculus.isStoppingTime_completed (Q := P) (𝓕 := 𝓕)
        (isStoppingTime_crossingTime hNprog n)
    have hLM : IsLocalMartingale (𝓕.completed P) P.completion (stoppedProcess N (σ' n)) := by
      have hLM' : IsLocalMartingale (𝓕.completed P) P.completion
          (stoppedProcess (stoppedProcess N (σ n)) (crossingTime N n)) :=
        Kallenberg.Internal.StochasticCalculus.isLocalMartingale_stoppedProcess (P := P.completion)
          (𝓕 := 𝓕.completed P) hG_comp hNcomp.toIsLocalMartingale hrcQ hτQ
      convert hLM' using 1
      exact heq
    have hCenteredLM : IsLocalMartingale (𝓕.completed P) P.completion
        (fun t ω ↦ stoppedProcess N (σ' n) t ω - N 0 ω) := by
      have h := Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.sub_initial hLM
      convert h using 1
      funext t ω
      exact congrArg (fun x ↦ stoppedProcess N (σ' n) t ω - x)
        (stoppedProcess_zero_time N (σ' n) ω).symm
    have hboundQ : ∀ᵐ ω ∂P.completion, ∀ t,
        |stoppedProcess N (σ' n) t ω - N 0 ω| ≤ (n : ℝ) + 1 :=
      Kallenberg.Internal.BrownianCalculus.ae_completion_iff.2 hbound
    exact Kallenberg.martingale_of_isLocalMartingale_of_bounded (P := P.completion) hCenteredLM hboundQ
  have hStoppedStrong : StronglyAdapted 𝓕 (stoppedProcess N (σ' n)) :=
    hNprog.stronglyAdapted_stoppedProcess hσ'st
  have hN0Strong : StronglyAdapted 𝓕 (fun _ ω ↦ N 0 ω) := fun t ↦
    (hNprog.stronglyAdapted 0).mono (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t))
  have hCenteredStrong : StronglyAdapted 𝓕
      (fun t ω ↦ stoppedProcess N (σ' n) t ω - N 0 ω) :=
    hStoppedStrong.sub hN0Strong
  exact ⟨hStoppedStrong,
    Kallenberg.Internal.BrownianCalculus.martingale_of_completed hCenteredStrong hMart_completed,
    hcont, ⟨(n : ℝ) + 1, hbound⟩⟩

private theorem isContinuousLocalMartingale_of_bounded_martingale {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {N : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
    (hStrong : StronglyAdapted 𝓕 (stoppedProcess N τ))
    (hMart : Martingale (fun t ω ↦ stoppedProcess N τ t ω - N 0 ω) 𝓕 P)
    (hCont : ∀ᵐ ω ∂P, Continuous fun t ↦ stoppedProcess N τ t ω) :
    IsContinuousLocalMartingale 𝓕 P (stoppedProcess N τ) := by
  refine ⟨⟨hStrong, ?_⟩, hCont⟩
  refine ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun n ↦ ?_⟩
  simpa only [stoppedProcess_const_top, stoppedProcess_zero_time] using hMart

section Before

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} {ζ : Ω → WithTop ℝ≥0}

/-- Check of `IsContinuousLocalMartingaleBefore`: for a right-continuous filtration, the times
announcing `ζ` can be chosen so that the stopped and centered processes are bounded martingales. -/
theorem isContinuousLocalMartingaleBefore_iff_exists_bounded_martingale [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    {M : ℝ≥0 → Ω → ℝ} :
    IsContinuousLocalMartingaleBefore 𝓕 P ζ M ↔
      ∃ (N : ℝ≥0 → Ω → ℝ) (σ : ℕ → Ω → WithTop ℝ≥0), IsAnnouncedBy 𝓕 P ζ σ ∧
        (∀ n, StronglyAdapted 𝓕 (stoppedProcess N (σ n)) ∧ Martingale (fun t ω ↦ stoppedProcess N (σ n) t ω - N 0 ω) 𝓕 P ∧
          (∀ᵐ ω ∂P, Continuous fun t ↦ stoppedProcess N (σ n) t ω) ∧ ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ t, |stoppedProcess N (σ n) t ω - N 0 ω| ≤ C) ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → M t ω = N t ω := by
  constructor
  · intro h
    obtain ⟨N, σ, hNprog, hσ, hNloc, hMN⟩ := LiveCompletion.progressive h
    obtain ⟨σ', hσ', hprops⟩ := exists_bounded_martingale_announcing hNprog hσ hNloc
    exact ⟨N, σ', hσ', hprops, hMN⟩
  · rintro ⟨N, σ, hσ, hprops, hMN⟩
    refine ⟨N, σ, hσ, fun n ↦ ?_, hMN⟩
    exact isContinuousLocalMartingale_of_bounded_martingale (hprops n).1 (hprops n).2.1 (hprops n).2.2.1

/-- Check of `IsContinuousLocalMartingaleBefore`: for `ζ = ∞` and a right-continuous filtration, it
is the usual notion, up to indistinguishability. -/
theorem isContinuousLocalMartingaleBefore_top_iff [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    {M : ℝ≥0 → Ω → ℝ} :
    IsContinuousLocalMartingaleBefore 𝓕 P (fun _ ↦ ⊤) M ↔ ∃ N, IsContinuousLocalMartingale 𝓕 P N ∧ Indistinguishable P M N := by
  constructor
  · intro h
    obtain ⟨N, σ, hNprog, hσ, hNloc, hMN⟩ := LiveCompletion.progressive h
    obtain ⟨σ', hσ', hprops⟩ := exists_bounded_martingale_announcing hNprog hσ hNloc
    have hNLocal : IsLocalMartingale 𝓕 P N := by
      refine ⟨hNprog.stronglyAdapted, σ', ?_, fun n ↦ ?_⟩
      · exact Kallenberg.Internal.StochasticCalculus.isLocalizingSequence_of_isAnnouncedBy_top hσ'
      · exact (hprops n).2.1
    have hNcont : ∀ᵐ ω ∂P, Continuous fun t ↦ N t ω :=
      Kallenberg.Internal.StochasticCalculus.continuous_of_stoppedProcess_tendsto_top hσ'.tendsto
        (fun n ↦ (hprops n).2.2.1)
    refine ⟨N, ⟨hNLocal, hNcont⟩, ?_⟩
    filter_upwards [hMN] with ω hω t
    exact hω t (WithTop.coe_lt_top t)
  · rintro ⟨N, hN, hMN⟩
    have hBeforeComp : IsContinuousLocalMartingaleBefore (𝓕.completed P) P.completion (fun _ ↦ ⊤) N := by
      refine ⟨N, fun n _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0), ?_, ?_, ?_⟩
      · exact Kallenberg.Internal.StochasticCalculus.isAnnouncedBy_top_const_nat
      · intro n
        have hNcomp : IsContinuousLocalMartingale (𝓕.completed P) P.completion N :=
          Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_completed (Q := P) (𝓕 := 𝓕) hN
        have hGcomp : (𝓕.completed P).IsCompleteFor P.completion :=
          (Kallenberg.Internal.BrownianCalculus.isRightContinuous_and_isCompleteFor_completed (Q := P) (𝓕 := 𝓕)).2
        have hrc : ∀ᵐ ω ∂P.completion, IsRightContinuous fun t ↦ N t ω := by
          filter_upwards [hN.continuous] with ω hω
          exact hω.isRightContinuous
        have hτ : IsStoppingTime (𝓕.completed P) (fun _ : Ω ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) :=
          Kallenberg.Internal.BrownianCalculus.isStoppingTime_completed (Q := P) (𝓕 := 𝓕)
            (isStoppingTime_const 𝓕 (n : ℝ≥0))
        have hLM : IsLocalMartingale (𝓕.completed P) P.completion
            (stoppedProcess N (fun _ : Ω ↦ ((n : ℝ≥0) : WithTop ℝ≥0))) :=
          Kallenberg.Internal.StochasticCalculus.isLocalMartingale_stoppedProcess (P := P.completion)
            (𝓕 := 𝓕.completed P) hGcomp hNcomp.toIsLocalMartingale hrc hτ
        have hcont : ∀ᵐ ω ∂P.completion, Continuous fun t ↦
            stoppedProcess N (fun _ : Ω ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) t ω := by
          filter_upwards [hN.continuous] with ω hω
          exact Kallenberg.Internal.StochasticCalculus.continuous_stoppedProcess hω _
        exact ⟨hLM, hcont⟩
      · exact Filter.Eventually.of_forall fun ω t _ ↦ rfl
    have hBefore : IsContinuousLocalMartingaleBefore 𝓕 P (fun _ ↦ ⊤) N :=
      LiveCompletion.live_iff.2 hBeforeComp
    obtain ⟨N', σ', hσ', hNloc', hEqN'⟩ := hBefore
    refine ⟨N', σ', hσ', hNloc', ?_⟩
    filter_upwards [hEqN', hMN] with ω h1 h2 t ht
    exact (h2 t).trans (h1 t ht)

end Before

end Kallenberg.Internal.PotentialTheory
