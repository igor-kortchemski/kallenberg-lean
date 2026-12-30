/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticIntegrators.DisjointIntegralConvergence
public import Kallenberg.Internal.StochasticIntegrators.ExchangeableSemimartingales
public import Kallenberg.Internal.StochasticIntegrators.PredictableImageChecks
public import Kallenberg.Internal.StochasticIntegrators.PredictablePaths
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.Compensator.PredictableSigmaField
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Stochastic integrators and predictable transformations helpers: predictable invariance on the half-line

Lemmas for the proofs of the statements of `Kallenberg.StochasticIntegrators.PredictableInvariance`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

namespace Kallenberg.Internal.StochasticIntegrators

open Kallenberg.Internal.Semimartingales Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- The predictable set of times mapped into `Iic t`. -/
private def timePreimage (V : ℝ≥0 → Ω → ℝ≥0) (t : ℝ≥0) : Set (ℝ≥0 × Ω) :=
  {p | V p.1 p.2 ≤ t}

private lemma measurableSet_timePreimage {𝓕 : Filtration ℝ≥0 m}
    {V : ℝ≥0 → Ω → ℝ≥0} (hV : IsStronglyPredictable 𝓕 V) (t : ℝ≥0) :
    MeasurableSet[𝓕.predictable] (timePreimage V t) := by
  exact hV.measurable measurableSet_Iic

private lemma measure_timePreimage {𝓕 : Filtration ℝ≥0 m}
    {V : ℝ≥0 → Ω → ℝ≥0} (hV : IsStronglyPredictable 𝓕 V) {ω : Ω}
    (hω : lebesgueNNReal.map (fun s ↦ V s ω) = lebesgueNNReal) (t : ℝ≥0) :
    lebesgueNNReal {s | (s, ω) ∈ timePreimage V t} = t := by
  have hm : MeasurableSet {s : ℝ≥0 | V s ω ≤ t} :=
    (measurable_path_of_isStronglyPredictable hV ω) measurableSet_Iic
  have h := congrArg (fun μ : Measure ℝ≥0 ↦ μ (Set.Iic t)) hω
  rw [Measure.map_apply (measurable_path_of_isStronglyPredictable hV ω) measurableSet_Iic,
    Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic] at h
  exact h

private lemma tendsto_measure_timePreimage_inter_Ioi {𝓕 : Filtration ℝ≥0 m}
    {V : ℝ≥0 → Ω → ℝ≥0} (hV : IsStronglyPredictable 𝓕 V) {ω : Ω}
    (hω : lebesgueNNReal.map (fun s ↦ V s ω) = lebesgueNNReal) (t : ℝ≥0) :
    Tendsto (fun u : ℝ≥0 ↦ lebesgueNNReal ({s | (s, ω) ∈ timePreimage V t} ∩ Set.Ioi u))
      atTop (𝓝 0) := by
  let B : Set ℝ≥0 := {s | (s, ω) ∈ timePreimage V t}
  have hB : MeasurableSet B := (measurable_path_of_isStronglyPredictable hV ω) measurableSet_Iic
  have hanti : Antitone (fun u : ℝ≥0 ↦ B ∩ Set.Ioi u) := by
    intro u v huv
    exact Set.inter_subset_inter_right _ (Set.Ioi_subset_Ioi huv)
  have hfin : ∃ u, lebesgueNNReal (B ∩ Set.Ioi u) ≠ ∞ := by
    refine ⟨0, ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_left)⟩
    rw [show B = {s | (s, ω) ∈ timePreimage V t} from rfl,
      measure_timePreimage hV hω t]
    exact ENNReal.coe_ne_top
  have hlim := tendsto_measure_iInter_atTop (μ := lebesgueNNReal)
    (fun u ↦ (hB.inter measurableSet_Ioi).nullMeasurableSet) hanti hfin
  have hempty : (⋂ u : ℝ≥0, B ∩ Set.Ioi u) = ∅ := by
    ext s
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_Ioi, Set.notMem_empty, iff_false]
    intro h
    exact (not_lt_of_ge (le_add_of_nonneg_right zero_le_one)) (h (s + 1)).2
  rw [hempty, measure_empty] at hlim
  exact hlim

open Classical in
/-- The first exceedance in a nonempty finite set, defaulting to its maximum. -/
private noncomputable def finiteFirstHit {E : Type*} [NormedAddCommGroup E]
    (X : ℝ≥0 → Ω → E) (n : ℝ) (F : Finset ℝ≥0) (hF : F.Nonempty) (ω : Ω) : ℝ≥0 :=
  if h : (F.filter fun t ↦ n < ‖X t ω‖).Nonempty then
    (F.filter fun t ↦ n < ‖X t ω‖).min' h
  else F.max' hF

private lemma finiteFirstHit_mem {E : Type*} [NormedAddCommGroup E]
    {X : ℝ≥0 → Ω → E} {n : ℝ} {F : Finset ℝ≥0} {hF : F.Nonempty} {ω : Ω} :
    finiteFirstHit X n F hF ω ∈ F := by
  classical
  unfold finiteFirstHit
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
  · exact Finset.max'_mem _ hF

private lemma finiteFirstHit_le_of_mem {E : Type*} [NormedAddCommGroup E]
    {X : ℝ≥0 → Ω → E} {n : ℝ} {F : Finset ℝ≥0} {hF : F.Nonempty} {ω : Ω} {t : ℝ≥0}
    (ht : t ∈ F) (hnt : n < ‖X t ω‖) : finiteFirstHit X n F hF ω ≤ t := by
  classical
  unfold finiteFirstHit
  split_ifs with h
  · exact Finset.min'_le _ t (Finset.mem_filter.mpr ⟨ht, hnt⟩)
  · exact (h (Finset.filter_nonempty_iff.mpr ⟨t, ht, hnt⟩)).elim

private lemma finiteFirstHit_hit_of_exists {E : Type*} [NormedAddCommGroup E]
    {X : ℝ≥0 → Ω → E} {n : ℝ} {F : Finset ℝ≥0} {hF : F.Nonempty} {ω : Ω}
    (h : ∃ t ∈ F, n < ‖X t ω‖) : n < ‖X (finiteFirstHit X n F hF ω) ω‖ := by
  classical
  have hne : (F.filter fun t ↦ n < ‖X t ω‖).Nonempty := Finset.filter_nonempty_iff.mpr h
  simp only [finiteFirstHit, hne]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

private lemma finiteFirstHit_eq_max_of_not_exists {E : Type*} [NormedAddCommGroup E]
    {X : ℝ≥0 → Ω → E} {n : ℝ} {F : Finset ℝ≥0} {hF : F.Nonempty} {ω : Ω}
    (h : ¬ ∃ t ∈ F, n < ‖X t ω‖) : finiteFirstHit X n F hF ω = F.max' hF := by
  classical
  have hne : ¬ (F.filter fun t ↦ n < ‖X t ω‖).Nonempty := by
    simpa only [Finset.filter_nonempty_iff] using h
  unfold finiteFirstHit
  split_ifs
  rfl

private lemma finiteFirstHit_le_iff {E : Type*} [NormedAddCommGroup E]
    {X : ℝ≥0 → Ω → E} {n : ℝ} {F : Finset ℝ≥0} {hF : F.Nonempty} {ω : Ω} {t : ℝ≥0} :
    (finiteFirstHit X n F hF ω : WithTop ℝ≥0) ≤ t ↔
      (∃ s ∈ F, s ≤ t ∧ n < ‖X s ω‖) ∨
        (F.max' hF ≤ t ∧ ¬ ∃ s ∈ F, n < ‖X s ω‖) := by
  classical
  constructor
  · intro hle
    by_cases hex : ∃ s ∈ F, n < ‖X s ω‖
    · left
      exact ⟨finiteFirstHit X n F hF ω, finiteFirstHit_mem, by exact_mod_cast hle,
        finiteFirstHit_hit_of_exists hex⟩
    · right
      refine ⟨?_, hex⟩
      rw [← finiteFirstHit_eq_max_of_not_exists hex]
      exact_mod_cast hle
  · rintro (⟨s, hs, hst, hns⟩ | ⟨hmax, hnone⟩)
    · have hle := (finiteFirstHit_le_of_mem (hF := hF) hs hns).trans hst
      exact_mod_cast hle
    · rw [finiteFirstHit_eq_max_of_not_exists hnone]
      exact_mod_cast hmax

private lemma isStoppingTime_finiteFirstHit {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {𝓕 : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → E} (hX : Adapted 𝓕 X) {n : ℝ}
    {F : Finset ℝ≥0} {hF : F.Nonempty} :
    IsStoppingTime 𝓕 (fun ω ↦ (finiteFirstHit X n F hF ω : WithTop ℝ≥0)) := by
  classical
  intro t
  have hhit (s : ℝ≥0) (hst : s ≤ t) : MeasurableSet[𝓕 t] {ω | n < ‖X s ω‖} := by
    have hs_norm : Measurable[𝓕 s] (fun ω ↦ ‖X s ω‖) := @Measurable.norm E Ω _ _ _ (𝓕 s) _ (hX s)
    have hs_meas : MeasurableSet[𝓕 s] {ω | n < ‖X s ω‖} := hs_norm measurableSet_Ioi
    exact 𝓕.mono hst _ hs_meas
  have hUnion : MeasurableSet[𝓕 t]
      (⋃ s ∈ F.filter (· ≤ t), {ω | n < ‖X s ω‖}) := by
    exact Finset.measurableSet_biUnion _ fun s hs ↦ hhit s (Finset.mem_filter.mp hs).2
  have hNone (hmax : F.max' hF ≤ t) : MeasurableSet[𝓕 t]
      {ω | ¬ ∃ s ∈ F, n < ‖X s ω‖} := by
    have heq : {ω | ¬ ∃ s ∈ F, n < ‖X s ω‖} =
        ⋂ s ∈ F, {ω | n < ‖X s ω‖}ᶜ := by
      ext ω
      simp
    rw [heq]
    exact Finset.measurableSet_biInter _ fun s hs ↦
      (hhit s ((Finset.le_max' F s hs).trans hmax)).compl
  by_cases hmax : F.max' hF ≤ t
  · have hset : {ω | (finiteFirstHit X n F hF ω : WithTop ℝ≥0) ≤ t} =
        (⋃ s ∈ F.filter (· ≤ t), {ω | n < ‖X s ω‖}) ∪
          {ω | ¬ ∃ s ∈ F, n < ‖X s ω‖} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Finset.mem_filter]
      rw [finiteFirstHit_le_iff]
      constructor
      · rintro (⟨s, hs, hst, hns⟩ | ⟨_, hnone⟩)
        · exact Or.inl ⟨s, ⟨hs, hst⟩, hns⟩
        · exact Or.inr hnone
      · rintro (⟨s, ⟨hs, hst⟩, hns⟩ | hnone)
        · exact Or.inl ⟨s, hs, hst, hns⟩
        · exact Or.inr ⟨hmax, hnone⟩
    rw [hset]
    exact hUnion.union (hNone hmax)
  · have hset : {ω | (finiteFirstHit X n F hF ω : WithTop ℝ≥0) ≤ t} =
        ⋃ s ∈ F.filter (· ≤ t), {ω | n < ‖X s ω‖} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter]
      rw [finiteFirstHit_le_iff]
      constructor
      · rintro (⟨s, hs, hst, hns⟩ | ⟨hmax', _⟩)
        · exact ⟨s, ⟨hs, hst⟩, hns⟩
        · exact (hmax hmax').elim
      · rintro ⟨s, ⟨hs, hst⟩, hns⟩
        exact Or.inl ⟨s, hs, hst, hns⟩
    rw [hset]
    exact hUnion

/-- The stochastic interval `(u, κ]`. -/
private def stochasticIoc (u : ℝ≥0) (κ : Ω → WithTop ℝ≥0) : Set (ℝ≥0 × Ω) :=
  {p | u < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ κ p.2}

private lemma measurableSet_stochasticIoc {𝓕 : Filtration ℝ≥0 m} {u : ℝ≥0}
    {κ : Ω → WithTop ℝ≥0} (hκ : IsStoppingTime 𝓕 κ) :
    MeasurableSet[𝓕.predictable] (stochasticIoc u κ) := by
  have hleft : MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | u < p.1} := by
    convert (measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (i := u)
      (s := (Set.univ : Set Ω)) MeasurableSet.univ) using 1
    ext p
    simp
  have hright : MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ κ p.2} := by
    have h := (Kallenberg.Internal.Compensator.measurableSet_predictable_lt_time hκ).compl
    convert h using 1
    ext p
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  exact hleft.inter hright

private lemma isSetIntegral_stopped_sub {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {A : Set (ℝ≥0 × Ω)} (hA : MeasurableSet[𝓕.predictable] A)
    {J : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hJ : IsSetIntegral 𝓕 P X A J)
    (u : ℝ≥0) {κ : Ω → WithTop ℝ≥0} (hκ : IsStoppingTime 𝓕 κ)
    (huκ : ∀ ω, (u : WithTop ℝ≥0) ≤ κ ω) :
    IsSetIntegral 𝓕 P X (A ∩ stochasticIoc u κ)
      (fun s ω ↦ stoppedProcess J κ s ω -
        stoppedProcess J (fun _ ↦ (u : WithTop ℝ≥0)) s ω) := by
  intro i
  have hstopκ := (isPredictableIntegral_stoppedProcess h𝓕 (hJ i) hκ).2
  have hstopu := (isPredictableIntegral_stoppedProcess h𝓕 (hJ i)
    (isStoppingTime_const 𝓕 u)).2
  have hlin := (isPredictableIntegral_linear h𝓕 hstopκ hstopu hstopu 1 (-1)).1
  refine IsPredictableIntegral.congr h𝓕 hlin (Indistinguishable.refl P _)
    (isLocallyBoundedPredictable_indicator
      (hA.inter (measurableSet_stochasticIoc hκ))).isPredictableProcess
    (.of_forall fun ω t _ ↦ ?_) (.of_forall fun ω t ↦ by simp [stoppedProcess, sub_eq_add_neg])
  simp only [one_mul, neg_one_mul, Set.indicator]
  by_cases hu : u < t
  · have hut : ¬(t : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) := fun h ↦
      (not_le_of_gt hu) (WithTop.coe_le_coe.1 h)
    by_cases hA' : (t, ω) ∈ A
    · simp only [hA', ite_true]
      by_cases hκ' : (t : WithTop ℝ≥0) ≤ κ ω
      · rw [ite_eq_left (show ω ∈ {ω | (t : WithTop ℝ≥0) ≤ κ ω} from hκ'), ite_eq_right (show ω ∉ {ω | (t : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)} from hut),
          ite_eq_left (show (t, ω) ∈ A ∩ stochasticIoc u κ from ⟨hA', hu, hκ'⟩)]
        norm_num
      · rw [ite_eq_right (show ω ∉ {ω | (t : WithTop ℝ≥0) ≤ κ ω} from hκ'), ite_eq_right (show ω ∉ {ω | (t : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)} from hut),
          ite_eq_right (show (t, ω) ∉ A ∩ stochasticIoc u κ from fun h ↦ hκ' h.2.2)]
        norm_num
    · simp only [hA', ite_false, ite_self, neg_zero, add_zero,
        show (t, ω) ∉ A ∩ stochasticIoc u κ from fun h ↦ hA' h.1]
  · have hut : (t : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) :=
      WithTop.coe_le_coe.2 (le_of_not_gt hu)
    have hB : (t, ω) ∉ A ∩ stochasticIoc u κ := fun h ↦ hu h.2.1
    by_cases hA' : (t, ω) ∈ A
    · simp only [hA', ite_true]
      by_cases hκ' : (t : WithTop ℝ≥0) ≤ κ ω
      · rw [ite_eq_left (show ω ∈ {ω | (t : WithTop ℝ≥0) ≤ κ ω} from hκ'), ite_eq_left (show ω ∈ {ω | (t : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)} from hut), ite_eq_right hB]
        norm_num
      · exact (hκ' (hut.trans (huκ ω))).elim
    · simp only [hA', ite_false, ite_self, neg_zero, add_zero, ite_eq_right hB]

private lemma measure_finite_grid_tail {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {v : ℝ≥0} (hX : IsFiltrationExchangeableUpTo 𝓕 X v P)
    (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    {A : Set (ℝ≥0 × Ω)} (hA : MeasurableSet[𝓕.predictable] A)
    {J : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hJ : IsSetIntegral 𝓕 P X A J)
    {u : ℝ≥0} {F : Finset ℝ≥0} (hF : F.Nonempty)
    (hFuv : ∀ s ∈ F, u < s ∧ s ≤ v) (δ : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ∃ s ∈ F, ε < ‖J s ω - J u ω‖} ≤
      P {ω | (δ : ℝ≥0∞) ≤ lebesgueNNReal ({s | (s, ω) ∈ A} ∩ Set.Ioi u)} +
        initialTail X P (2 * δ) (ε / 2) := by
  classical
  let D : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦
    J s ω - stoppedProcess J (fun _ ↦ (u : WithTop ℝ≥0)) s ω
  let κ : Ω → WithTop ℝ≥0 := fun ω ↦ (finiteFirstHit D ε F hF ω : WithTop ℝ≥0)
  have hJad : Adapted 𝓕 J := hJ.adapted h𝓕
  have hDad : Adapted 𝓕 D := by
    intro s
    exact (hJad s).sub ((hJad (min s u)).mono (𝓕.mono (min_le_left _ _)) le_rfl)
  have hκ : IsStoppingTime 𝓕 κ := isStoppingTime_finiteFirstHit hDad
  let B : Set (ℝ≥0 × Ω) := A ∩ stochasticIoc u κ
  let K : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦
    stoppedProcess J κ s ω - stoppedProcess J (fun _ ↦ (u : WithTop ℝ≥0)) s ω
  have huκ : ∀ ω, (u : WithTop ℝ≥0) ≤ κ ω := by
    intro ω
    exact WithTop.coe_le_coe.2 (hFuv _ (finiteFirstHit_mem (X := D) (n := ε) (F := F)
      (hF := hF) (ω := ω))).1.le
  have hK : IsSetIntegral 𝓕 P X B K := isSetIntegral_stopped_sub h𝓕 hA hJ u hκ huκ
  have hbound := measure_setDuration_lt_and_lt_norm_le_initialTail
    (T := v) h𝓕 hX hXc hXsemi (hA.inter (measurableSet_stochasticIoc hκ)) K hK δ hε
  have hsub : {ω | ∃ s ∈ F, ε < ‖J s ω - J u ω‖} ⊆
      {ω | (δ : ℝ≥0∞) ≤ lebesgueNNReal ({s | (s, ω) ∈ A} ∩ Set.Ioi u)} ∪
        {ω | setDuration v B ω < (δ : ℝ≥0∞) ∧ ε < ‖K v ω‖} := by
    intro ω hω
    obtain ⟨s, hsF, hs⟩ := hω
    have hsD : ε < ‖D s ω‖ := by
      change ε < ‖J s ω - J (min (s : WithTop ℝ≥0) (u : WithTop ℝ≥0)).untopA ω‖
      rw [← WithTop.coe_min, WithTop.untopA_coe_nnreal, min_eq_right (hFuv s hsF).1.le]
      exact hs
    have hhit : ε < ‖D (finiteFirstHit D ε F hF ω) ω‖ :=
      finiteFirstHit_hit_of_exists ⟨s, hsF, hsD⟩
    have hκmem := finiteFirstHit_mem (X := D) (n := ε) (F := F) (hF := hF) (ω := ω)
    have hκuv := hFuv _ hκmem
    have hKv : K v ω = J (finiteFirstHit D ε F hF ω) ω - J u ω := by
      change J (min (v : WithTop ℝ≥0)
          (finiteFirstHit D ε F hF ω : WithTop ℝ≥0)).untopA ω -
        J (min (v : WithTop ℝ≥0) (u : WithTop ℝ≥0)).untopA ω = _
      have huv : u ≤ v := (hFuv s hsF).1.le.trans (hFuv s hsF).2
      rw [← WithTop.coe_min, ← WithTop.coe_min, WithTop.untopA_coe_nnreal,
        WithTop.untopA_coe_nnreal, min_eq_right hκuv.2, min_eq_right huv]
    have hhit' : ε < ‖K v ω‖ := by
      rw [hKv]
      change ε < ‖J (finiteFirstHit D ε F hF ω) ω -
        J (min (finiteFirstHit D ε F hF ω : WithTop ℝ≥0) (u : WithTop ℝ≥0)).untopA ω‖ at hhit
      rw [← WithTop.coe_min, WithTop.untopA_coe_nnreal, min_eq_right hκuv.1.le] at hhit
      exact hhit
    by_cases hdur : (δ : ℝ≥0∞) ≤ lebesgueNNReal ({s | (s, ω) ∈ A} ∩ Set.Ioi u)
    · exact Or.inl hdur
    · right
      refine ⟨lt_of_le_of_lt ?_ (lt_of_not_ge hdur), hhit'⟩
      apply measure_mono
      intro r hr
      exact ⟨hr.2.1, hr.2.2.1⟩
  calc
    P {ω | ∃ s ∈ F, ε < ‖J s ω - J u ω‖} ≤
        P ({ω | (δ : ℝ≥0∞) ≤ lebesgueNNReal ({s | (s, ω) ∈ A} ∩ Set.Ioi u)} ∪
          {ω | setDuration v B ω < (δ : ℝ≥0∞) ∧ ε < ‖K v ω‖}) := measure_mono hsub
    _ ≤ P {ω | (δ : ℝ≥0∞) ≤ lebesgueNNReal ({s | (s, ω) ∈ A} ∩ Set.Ioi u)} +
        P {ω | setDuration v B ω < (δ : ℝ≥0∞) ∧ ε < ‖K v ω‖} := measure_union_le _ _
    _ ≤ _ := add_le_add_right hbound _

private noncomputable def rationalTime (n : ℕ) : ℚ≥0 :=
  (Encodable.decode (α := ℚ≥0) n).getD 0

private lemma rationalTime_encode (q : ℚ≥0) : rationalTime (Encodable.encode q) = q := by
  simp [rationalTime]

private noncomputable def tailHorizon (u : ℝ≥0) (n : ℕ) : ℝ≥0 := n + (u + 1)

private noncomputable def tailGrid (u : ℝ≥0) (n : ℕ) : Finset ℝ≥0 :=
  {u + 1} ∪ (((Finset.range n).image (fun k ↦ (rationalTime k : ℝ≥0))).filter fun r ↦ u < r ∧ r ≤ tailHorizon u n)

private lemma tailGrid_nonempty (u : ℝ≥0) (n : ℕ) : (tailGrid u n).Nonempty := by
  exact ⟨u + 1, Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩

private lemma mem_tailGrid_bounds {u r : ℝ≥0} {n : ℕ} (hr : r ∈ tailGrid u n) :
    u < r ∧ r ≤ tailHorizon u n := by
  classical
  rw [tailGrid, Finset.mem_union] at hr
  rcases hr with hr | hr
  · rw [Finset.mem_singleton] at hr
    subst r
    exact ⟨lt_add_one u, by simp [tailHorizon]⟩
  · exact (Finset.mem_filter.mp hr).2

private lemma tailGrid_mono (u : ℝ≥0) : Monotone (tailGrid u) := by
  classical
  intro n k hnk r hr
  rw [tailGrid, Finset.mem_union] at hr ⊢
  rcases hr with hr | hr
  · exact Or.inl hr
  · right
    rw [Finset.mem_filter] at hr ⊢
    refine ⟨?_, hr.2.1, hr.2.2.trans ?_⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr.1
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp hj) hnk), rfl⟩
    · unfold tailHorizon
      gcongr

private lemma measure_real_tail {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ v, IsFiltrationExchangeableUpTo 𝓕 X v P)
    (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    {A : Set (ℝ≥0 × Ω)} (hA : MeasurableSet[𝓕.predictable] A)
    {J : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hJ : IsSetIntegral 𝓕 P X A J)
    (u : ℝ≥0) (δ : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ∃ s : ℝ≥0, u < s ∧ ε < ‖J s ω - J u ω‖} ≤
      P {ω | (δ : ℝ≥0∞) ≤ lebesgueNNReal ({s | (s, ω) ∈ A} ∩ Set.Ioi u)} +
        initialTail X P (2 * δ) (ε / 2) := by
  classical
  let E : Set Ω := {ω | ∃ s : ℝ≥0, u < s ∧ ε < ‖J s ω - J u ω‖}
  let G : ℕ → Set Ω := fun n ↦ {ω | ∃ s ∈ tailGrid u n, ε < ‖J s ω - J u ω‖}
  have hGbound (n : ℕ) : P (G n) ≤
      P {ω | (δ : ℝ≥0∞) ≤ lebesgueNNReal ({s | (s, ω) ∈ A} ∩ Set.Ioi u)} +
        initialTail X P (2 * δ) (ε / 2) := by
    exact measure_finite_grid_tail h𝓕 (hX (tailHorizon u n)) hXc hXsemi hA hJ
      (tailGrid_nonempty u n) (fun _ hr ↦ mem_tailGrid_bounds hr) δ hε
  have hGmono : Monotone G := by
    intro n k hnk ω hω
    obtain ⟨s, hs, hεs⟩ := hω
    exact ⟨s, tailGrid_mono u hnk hs, hεs⟩
  have hEsub : E ⊆ (⋃ n, G n) ∪ {ω | ¬ IsCadlag fun t ↦ J t ω} := by
    intro ω hω
    by_cases hc : IsCadlag fun t ↦ J t ω
    · left
      obtain ⟨s, hus, hs⟩ := hω
      have hlim : Tendsto (fun r ↦ ‖J r ω - J u ω‖) (𝓝[>] s) (𝓝 ‖J s ω - J u ω‖) :=
        ((hc.isRightContinuous s).sub_const (J u ω)).norm
      obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhdsWithin_iff.1
        (hlim.eventually (Ioi_mem_nhds hs))
      let r : ℝ≥0 := s + Real.toNNReal (η / 2)
      have hpos : 0 < Real.toNNReal (η / 2) := Real.toNNReal_pos.mpr (half_pos hη)
      have hsr : s < r := lt_add_of_pos_right _ hpos
      obtain ⟨q, hqs, hqr⟩ := exists_nnrat_between hsr
      have hdist : dist (q : ℝ≥0) s < η := by
        rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (by exact_mod_cast hqs))]
        have hr : (r : ℝ) = (s : ℝ) + η / 2 := by
          simp [r, Real.coe_toNNReal _ (half_pos hη).le]
        have hqrR : ((q : ℝ≥0) : ℝ) < (r : ℝ) := by exact_mod_cast hqr
        linarith
      have hnorm : ε < ‖J (q : ℝ≥0) ω - J u ω‖ := hηsub ⟨hdist, hqs⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (r : ℝ)
      let n := max N (Encodable.encode q + 1)
      have hrn : r ≤ tailHorizon u n := by
        have hNr : r ≤ (N : ℝ≥0) := by exact_mod_cast hN.le
        have hNn : (N : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast le_max_left _ _
        exact hNr.trans (hNn.trans (by simp [tailHorizon]))
      have hqgrid : (q : ℝ≥0) ∈ tailGrid u n := by
        apply Finset.mem_union_right
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_image.mpr ⟨Encodable.encode q, ?_, by rw [rationalTime_encode]⟩,
          hus.trans hqs, hqr.le.trans hrn⟩
        exact Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self _)
          (le_max_right _ _))
      exact Set.mem_iUnion.mpr ⟨n, ⟨q, hqgrid, hnorm⟩⟩
    · exact Or.inr hc
  have hnull : P {ω | ¬ IsCadlag fun t ↦ J t ω} = 0 := by
    rw [← ae_iff]
    exact hJ.ae_isCadlag h𝓕
  have hmeasure : P E ≤ P (⋃ n, G n) := by
    calc
      P E ≤ P ((⋃ n, G n) ∪ {ω | ¬ IsCadlag fun t ↦ J t ω}) := measure_mono hEsub
      _ ≤ P (⋃ n, G n) + P {ω | ¬ IsCadlag fun t ↦ J t ω} := measure_union_le _ _
      _ = P (⋃ n, G n) := by rw [hnull, add_zero]
  have hlim : Tendsto (fun n ↦ P (G n)) atTop (𝓝 (P (⋃ n, G n))) :=
    tendsto_measure_iUnion_atTop hGmono
  have hunion : P (⋃ n, G n) ≤
      P {ω | (δ : ℝ≥0∞) ≤ lebesgueNNReal ({s | (s, ω) ∈ A} ∩ Set.Ioi u)} +
        initialTail X P (2 * δ) (ε / 2) := by
    exact le_of_tendsto hlim (Eventually.of_forall hGbound)
  change P E ≤ _
  exact hmeasure.trans hunion

private noncomputable def tailDuration (A : Set (ℝ≥0 × Ω)) (u : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  lebesgueNNReal ({s | (s, ω) ∈ A} ∩ Set.Ioi u)

private lemma measurable_tailDuration {𝓕 : Filtration ℝ≥0 m}
    {A : Set (ℝ≥0 × Ω)} (hA : MeasurableSet[𝓕.predictable] A) (u : ℝ≥0) :
    Measurable (tailDuration A u) := by
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  let S : Set (ℝ≥0 × Ω) := A ∩ (Set.Ioi u ×ˢ Set.univ)
  have hSp : MeasurableSet[𝓕.predictable] S := hA.inter
    (measurableSet_predictable_Ioi_prod MeasurableSet.univ)
  have hS : MeasurableSet S :=
    predictable_le_prod 𝓕 S hSp
  have h := measurable_measure_prodMk_right (μ := lebesgueNNReal) hS
  convert h using 1
  ext ω
  apply congrArg lebesgueNNReal
  ext r
  simp [S]

private lemma exists_start_tail_probability_lt {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ v, IsFiltrationExchangeableUpTo 𝓕 X v P)
    (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    {V : ℝ≥0 → Ω → ℝ≥0} (hV : IsStronglyPredictable 𝓕 V)
    (hVmap : ∀ᵐ ω ∂P, lebesgueNNReal.map (fun s ↦ V s ω) = lebesgueNNReal)
    {t : ℝ≥0} {J : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ : IsSetIntegral 𝓕 P X (timePreimage V t) J)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ u : ℝ≥0, P {ω | ∃ s : ℝ≥0, u < s ∧ ε < ‖J s ω - J u ω‖} < ENNReal.ofReal η := by
  have hTIMnat : TendstoInMeasure P (fun n : ℕ ↦ tailDuration (timePreimage V t) n) atTop
      (fun _ ↦ 0) := by
    apply tendstoInMeasure_zero_of_ae
      (fun n ↦ (measurable_tailDuration (measurableSet_timePreimage hV t) n).aemeasurable)
    filter_upwards [hVmap] with ω hω
    exact (tendsto_measure_timePreimage_inter_Ioi hV hω t).comp tendsto_natCast_atTop_atTop
  have hTIM : TendstoInMeasure P (fun u ↦ tailDuration (timePreimage V t) u) atTop (fun _ ↦ 0) := by
    intro η hη
    have hnat := hTIMnat η hη
    have hcomp := hnat.comp (tendsto_nat_floor_atTop (α := ℝ≥0))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcomp
      (fun _ ↦ zero_le) (fun u ↦ measure_mono ?_)
    intro ω hω
    simp only [ENNReal.edist_zero_right] at hω ⊢
    exact hω.trans (measure_mono (Set.inter_subset_inter_right _
      (Set.Ioi_subset_Ioi (Nat.floor_le (show 0 ≤ u from zero_le)))))
  have hid : Tendsto (fun δ : ℝ≥0 ↦ δ) (𝓝 0) (𝓝 0) := tendsto_id
  have htwo : Tendsto (fun δ : ℝ≥0 ↦ 2 * δ) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ≥0))).mul hid
  have hinit : Tendsto (fun δ : ℝ≥0 ↦ initialTail X P (2 * δ) (ε / 2)) (𝓝 0) (𝓝 0) :=
    (tendsto_initialTail_nhds_zero (hX 0).measurable hXc (half_pos hε)).comp htwo
  have hinitGT := hinit.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ≥0)))
  obtain ⟨δ, hδinit, hδpos⟩ := (hinitGT.eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη)))).and self_mem_nhdsWithin |>.exists
  have hprob := hTIM (δ : ℝ≥0∞) (by exact_mod_cast hδpos)
  obtain ⟨u, hu⟩ := (hprob.eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη)))).exists
  have hu' : P {ω | (δ : ℝ≥0∞) ≤ tailDuration (timePreimage V t) u ω} < ENNReal.ofReal (η / 2) := by
    simpa only [ENNReal.edist_zero_right] using hu
  refine ⟨u, ?_⟩
  calc
    P {ω | ∃ s : ℝ≥0, u < s ∧ ε < ‖J s ω - J u ω‖} ≤
        P {ω | (δ : ℝ≥0∞) ≤ tailDuration (timePreimage V t) u ω} +
          initialTail X P (2 * δ) (ε / 2) :=
      measure_real_tail h𝓕 hX hXc hXsemi (measurableSet_timePreimage hV t) hJ u δ hε
    _ < ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := ENNReal.add_lt_add hu' hδinit
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

private lemma ae_exists_tendsto_timePreimage {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ v, IsFiltrationExchangeableUpTo 𝓕 X v P)
    (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    {V : ℝ≥0 → Ω → ℝ≥0} (hV : IsStronglyPredictable 𝓕 V)
    (hVmap : ∀ᵐ ω ∂P, lebesgueNNReal.map (fun s ↦ V s ω) = lebesgueNNReal)
    {t : ℝ≥0} {J : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ : IsSetIntegral 𝓕 P X (timePreimage V t) J) :
    ∀ᵐ ω ∂P, ∃ z, Tendsto (fun s ↦ J s ω) atTop (𝓝 z) := by
  classical
  have hex (k : ℕ) := exists_start_tail_probability_lt h𝓕 hX hXc hXsemi hV hVmap hJ
    (ε := (1 / ((k : ℝ) + 1))) (η := (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ))
    (by positivity) (by positivity)
  choose u hu using hex
  let bad : ℕ → Set Ω := fun k ↦
    {ω | ∃ s : ℝ≥0, u k < s ∧ (1 / ((k : ℝ) + 1)) < ‖J s ω - J (u k) ω‖}
  have hsum : ∑' k, P (bad k) ≠ ∞ := by
    apply ne_top_of_le_ne_top (ENNReal.tsum_coe_ne_top_iff_summable.2
      (NNReal.summable_geometric (r := 2⁻¹) (by norm_num)))
    apply ENNReal.tsum_le_tsum
    intro k
    simpa only [bad, ENNReal.ofReal_coe_nnreal] using (hu k).le
  filter_upwards [ae_finite_setOfPred_mem hsum] with ω hω
  rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hω.bddAbove
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  let k := max (N + 1) n
  have hNk : N < k := lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_left _ _)
  have hnotbad : ω ∉ bad k := fun hmem ↦ (not_lt_of_ge (hN hmem)) hNk
  have hkn : n ≤ k := le_max_right _ _
  have hkε : (1 / ((k : ℝ) + 1)) < ε / 2 := by
    have hle : (1 / ((k : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hkn 1
    exact hle.trans_lt hn
  refine ⟨(fun s ↦ J s ω) '' Set.Ici (u k), ?_, ?_⟩
  · show (fun s ↦ J s ω) ⁻¹' ((fun s ↦ J s ω) '' Set.Ici (u k)) ∈ atTop
    exact mem_of_superset (Ici_mem_atTop (u k)) fun s hs ↦ ⟨s, hs, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨r, hr, rfl⟩
    have htail (q : ℝ≥0) (hq : u k ≤ q) : ‖J q ω - J (u k) ω‖ ≤ 1 / ((k : ℝ) + 1) := by
      rcases eq_or_lt_of_le hq with heq | hlt
      · rw [← heq, sub_self, norm_zero]
        positivity
      · exact le_of_not_gt fun h ↦ hnotbad ⟨q, hlt, h⟩
    have hs' := htail s hs
    have hr' := htail r hr
    rw [dist_eq_norm]
    calc
      ‖J s ω - J r ω‖ = ‖(J s ω - J (u k) ω) - (J r ω - J (u k) ω)‖ := by
        congr 1
        abel
      _ ≤ ‖J s ω - J (u k) ω‖ + ‖J r ω - J (u k) ω‖ := norm_sub_le _ _
      _ ≤ 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := add_le_add hs' hr'
      _ < ε := by linarith

private lemma exists_measurable_predictableImage {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ v, IsFiltrationExchangeableUpTo 𝓕 X v P)
    (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    {V : ℝ≥0 → Ω → ℝ≥0} (hV : IsStronglyPredictable 𝓕 V)
    (hVmap : ∀ᵐ ω ∂P, lebesgueNNReal.map (fun s ↦ V s ω) = lebesgueNNReal) :
    ∃ (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
      (J : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)), IsPredictableImage 𝓕 P X V Y ∧
      (∀ t, Measurable (Y t)) ∧ (∀ t, IsSetIntegral 𝓕 P X (timePreimage V t) (J t)) ∧
      (∀ t, ∀ᵐ ω ∂P, Tendsto (fun s ↦ J t s ω) atTop (𝓝 (Y t ω))) := by
  choose J hJ using fun t ↦ exists_isSetIntegral h𝓕 hXsemi (measurableSet_timePreimage hV t)
  have hex (t : ℝ≥0) (i : Fin d) : ∀ᵐ ω ∂P, ∃ z : ℝ,
      Tendsto (fun s ↦ J t s ω i) atTop (𝓝 z) := by
    filter_upwards [ae_exists_tendsto_timePreimage h𝓕 hX hXc hXsemi hV hVmap (hJ t)] with ω hω
    obtain ⟨z, hz⟩ := hω
    exact ⟨z i, (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto z |>.comp hz⟩
  choose Z hZm hZlim using fun t i ↦ measurable_limit_of_tendsto_metrizable_ae
    (μ := P) (L := atTop) (f := fun s ω ↦ J t s ω i)
    (fun s ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp (IsSetIntegral.measurable h𝓕 (hJ t) s)).aemeasurable) (hex t i)
  let Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
    WithLp.toLp 2 (fun i ↦ Z t i ω)
  have hYmeas (t : ℝ≥0) : Measurable (Y t) := by
    have hpi : Measurable (fun ω ↦ (Y t ω).ofLp) := measurable_pi_iff.2 (fun i ↦ hZm t i)
    exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp hpi
  have hYlim (t : ℝ≥0) : ∀ᵐ ω ∂P, Tendsto (fun s ↦ J t s ω) atTop (𝓝 (Y t ω)) := by
    filter_upwards [ae_all_iff.2 (hZlim t)] with ω hω
    have hc : Tendsto (fun s ↦ (J t s ω).ofLp) atTop (𝓝 (Y t ω).ofLp) := tendsto_pi_nhds.2 hω
    have h := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).tendsto (Y t ω).ofLp |>.comp hc
    simpa only [Function.comp_def, WithLp.toLp_ofLp] using h
  refine ⟨Y, J, ?_, hYmeas, hJ, hYlim⟩
  intro t i
  exact ⟨fun s ω ↦ J t s ω i, hJ t i, hZlim t i⟩

private def finPred {p : ℕ} (l : Fin p) (hl : l.val ≠ 0) : Fin p :=
  ⟨l.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hl) Nat.zero_lt_one).trans l.isLt⟩

private noncomputable def timeStart {p : ℕ} (t : Fin p → ℝ≥0) (l : Fin p) : ℝ≥0 :=
  if h : l.val = 0 then 0 else t (finPred l h)

private noncomputable def timeStep {p : ℕ} (t : Fin p → ℝ≥0) (l : Fin p) : ℝ≥0 :=
  if h : l.val = 0 then t l else t l - t (finPred l h)

private lemma timeStart_add_timeStep {p : ℕ} {t : Fin p → ℝ≥0}
    (ht : Monotone t) (l : Fin p) : timeStart t l + timeStep t l = t l := by
  by_cases hl : l.val = 0
  · simp [timeStart, timeStep, hl]
  · simp only [timeStart, timeStep, hl, dite_false]
    rw [add_comm]
    apply tsub_add_cancel_of_le
    apply ht
    exact Nat.sub_le _ _

private lemma prefixSum_succ {p : ℕ} (b : Fin (p + 1) → ℝ≥0) (l : Fin p) :
    prefixSum b l.succ = prefixSum b l.castSucc + b l.castSucc := by
  classical
  have hfilter : (Finset.univ.filter (fun i : Fin (p + 1) ↦ i < l.succ)) =
      insert l.castSucc (Finset.univ.filter (fun i : Fin (p + 1) ↦ i < l.castSucc)) := by
    ext i
    by_cases hi : i = l.castSucc
    · subst i
      simp
    · have hv : i.val ≠ l.val := fun h ↦ hi (Fin.ext h)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
      omega
  rw [prefixSum, prefixSum, hfilter, Finset.sum_insert (by simp), add_comm]

private lemma prefixSum_timeStep {p : ℕ} {t : Fin p → ℝ≥0}
    (ht : Monotone t) (l : Fin p) : prefixSum (timeStep t) l = timeStart t l := by
  cases p with
  | zero => exact Fin.elim0 l
  | succ p =>
      induction l using Fin.induction with
      | zero => simp [prefixSum, timeStart]
      | succ k ih =>
          rw [prefixSum_succ, ih]
          exact timeStart_add_timeStep ht k.castSucc

private noncomputable def incrementPreimage {p : ℕ} (V : ℝ≥0 → Ω → ℝ≥0)
    (t : Fin p → ℝ≥0) (l : Fin p) : Set (ℝ≥0 × Ω) :=
  timePreimage V (t l) \ (if l.val = 0 then ∅ else timePreimage V (timeStart t l))

private lemma measurableSet_incrementPreimage {𝓕 : Filtration ℝ≥0 m}
    {V : ℝ≥0 → Ω → ℝ≥0} (hV : IsStronglyPredictable 𝓕 V)
    {p : ℕ} (t : Fin p → ℝ≥0) (l : Fin p) :
    MeasurableSet[𝓕.predictable] (incrementPreimage V t l) := by
  change MeasurableSet[𝓕.predictable]
    (timePreimage V (t l) \ (if l.val = 0 then ∅ else timePreimage V (timeStart t l)))
  refine (measurableSet_timePreimage hV (t l)).diff ?_
  by_cases hl : l.val = 0
  · simp only [hl, ite_true]
    exact @MeasurableSet.empty _ 𝓕.predictable
  · simp only [hl, ite_false]
    exact measurableSet_timePreimage hV _

private lemma initial_subset_timePreimage {V : ℝ≥0 → Ω → ℝ≥0} {p : ℕ} {t : Fin p → ℝ≥0}
    (ht : Monotone t) (l : Fin p) :
    (if l.val = 0 then ∅ else timePreimage V (timeStart t l)) ⊆ timePreimage V (t l) := by
  by_cases hl : l.val = 0
  · simp [hl]
  · simp only [hl, ite_false]
    intro p hp
    have hle : timeStart t l ≤ t l := by
      rw [← timeStart_add_timeStep ht l]
      exact le_add_right le_rfl
    change V p.1 p.2 ≤ timeStart t l at hp
    change V p.1 p.2 ≤ t l
    exact hp.trans hle

omit [IsProbabilityMeasure P] in
private lemma tendsto_setDuration_incrementPreimage {𝓕 : Filtration ℝ≥0 m}
    {V : ℝ≥0 → Ω → ℝ≥0} (hV : IsStronglyPredictable 𝓕 V)
    (hVmap : ∀ᵐ ω ∂P, lebesgueNNReal.map (fun s ↦ V s ω) = lebesgueNNReal)
    {p : ℕ} {t : Fin p → ℝ≥0} (l : Fin p)
    {T : ℕ → ℝ≥0} (hT : Monotone T) (hTtop : Tendsto T atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ setDuration (T n)
      (incrementPreimage V t l ∩ (Set.Ioc 0 (T n) ×ˢ Set.univ)) ω) atTop
      (𝓝 (timeStep t l : ℝ≥0∞)) := by
  filter_upwards [hVmap] with ω hω
  have hm : Measurable (fun s : ℝ≥0 ↦ V s ω) := measurable_path_of_isStronglyPredictable hV ω
  have hmap (S : Set ℝ≥0) (hS : MeasurableSet S) :
      lebesgueNNReal ((fun s ↦ V s ω) ⁻¹' S) = lebesgueNNReal S := by
    rw [← Measure.map_apply hm hS, hω]
  have hmap0 (S : Set ℝ≥0) (hS : MeasurableSet S) :
      lebesgueNNReal ((fun s ↦ V s ω) ⁻¹' S ∩ Set.Ioi 0) = lebesgueNNReal S := by
    have heq : (fun s ↦ V s ω) ⁻¹' S ∩ Set.Ioi 0 = (fun s ↦ V s ω) ⁻¹' S \ {0} := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_sdiff,
        Set.mem_singleton_iff]
      exact and_congr_right fun _ ↦ pos_iff_ne_zero
    rw [heq, measure_sdiff_null (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0), hmap S hS]
  let B : Set ℝ≥0 := {s | (s, ω) ∈ incrementPreimage V t l}
  have hfun : (fun n ↦ setDuration (T n)
      (incrementPreimage V t l ∩ (Set.Ioc 0 (T n) ×ˢ Set.univ)) ω) =
      (fun n ↦ lebesgueNNReal (B ∩ Set.Ioc 0 (T n))) := by
    funext n
    apply congrArg lebesgueNNReal
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc, B]
    tauto
  rw [hfun]
  have hmono : Monotone (fun n ↦ B ∩ Set.Ioc 0 (T n)) := by
    intro n k hnk
    exact Set.inter_subset_inter_right _ (Set.Ioc_subset_Ioc le_rfl (hT hnk))
  have hlim := tendsto_measure_iUnion_atTop (μ := lebesgueNNReal) hmono
  have hunion : (⋃ n, B ∩ Set.Ioc 0 (T n)) = B ∩ Set.Ioi 0 := by
    ext s
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨n, hB, h0, -⟩
      exact ⟨hB, h0⟩
    · rintro ⟨hB, h0⟩
      have hev : ∀ᶠ n in atTop, s ≤ T n := hTtop (eventually_ge_atTop s)
      obtain ⟨n, hn⟩ := hev.exists
      exact ⟨n, hB, h0, hn⟩
  rw [hunion] at hlim
  by_cases hl : l.val = 0
  · have hB : B ∩ Set.Ioi 0 = (fun s ↦ V s ω) ⁻¹' (Set.Iic (t l)) ∩ Set.Ioi 0 := by
      ext s
      simp [B, incrementPreimage, timePreimage, hl]
    rw [hB, hmap0 _ measurableSet_Iic, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic] at hlim
    rw [show timeStep t l = t l by simp [timeStep, hl]]
    simpa only [Function.comp_def] using hlim
  · have hB : B ∩ Set.Ioi 0 =
        (fun s ↦ V s ω) ⁻¹' (Set.Ioc (t (finPred l hl)) (t l)) ∩ Set.Ioi 0 := by
      ext s
      simp [B, incrementPreimage, timePreimage, timeStart, hl, and_comm]
    rw [hB, hmap0 _ measurableSet_Ioc, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc] at hlim
    rw [show timeStep t l = t l - t (finPred l hl) by simp [timeStep, hl]]
    simpa only [Function.comp_def, ENNReal.coe_sub] using hlim

private noncomputable def incrementProcess {p : ℕ}
    (J : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : Fin p → ℝ≥0) (l : Fin p) :
    ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
  J (t l) - (if l.val = 0 then 0 else J (timeStart t l))

private lemma isSetIntegral_incrementProcess {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {V : ℝ≥0 → Ω → ℝ≥0} (hV : IsStronglyPredictable 𝓕 V)
    {J : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ : ∀ t, IsSetIntegral 𝓕 P X (timePreimage V t) (J t))
    {p : ℕ} {t : Fin p → ℝ≥0} (ht : Monotone t) (l : Fin p) :
    IsSetIntegral 𝓕 P X (incrementPreimage V t l) (incrementProcess J t l) := by
  unfold incrementProcess incrementPreimage
  by_cases hl : l.val = 0
  · simp only [hl, ite_true, Set.sdiff_empty, sub_zero]
    exact hJ (t l)
  · simp only [hl, ite_false]
    exact IsSetIntegral.diff h𝓕
      (measurableSet_timePreimage hV (t l)) (measurableSet_timePreimage hV (timeStart t l))
      (hJ (t l)) (hJ (timeStart t l)) (by simpa [hl] using initial_subset_timePreimage ht l)

private lemma disjoint_incrementPreimage {V : ℝ≥0 → Ω → ℝ≥0}
    {p : ℕ} {t : Fin p → ℝ≥0} (ht : Monotone t) :
    Pairwise fun l k ↦ Disjoint (incrementPreimage V t l) (incrementPreimage V t k) := by
  have hdisj (l k : Fin p) (hlk : l < k) :
      Disjoint (incrementPreimage V t l) (incrementPreimage V t k) := by
    have hk : k.val ≠ 0 := by omega
    apply Set.disjoint_left.2
    rintro ⟨s, ω⟩ hs hkmem
    have hsend : V s ω ≤ t l := hs.1
    have hkstart : ¬ V s ω ≤ timeStart t k := by
      have h := hkmem.2
      simp only [hk, ite_false] at h
      change (s, ω) ∉ timePreimage V (timeStart t k) at h
      exact h
    apply hkstart
    have hle : t l ≤ timeStart t k := by
      simp only [timeStart, hk, dite_false]
      apply ht
      exact Nat.le_sub_one_of_lt hlk
    exact hsend.trans hle
  intro l k hlk
  rcases lt_or_gt_of_ne hlk with h | h
  · exact hdisj l k h
  · exact (hdisj k l h).symm

private lemma timeStep_le {p : ℕ} {t : Fin p → ℝ≥0} (l : Fin p) : timeStep t l ≤ t l := by
  by_cases hl : l.val = 0
  · simp [timeStep, hl]
  · simp [timeStep, hl]

private lemma identDistrib_increments {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ v, IsFiltrationExchangeableUpTo 𝓕 X v P)
    (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    {V : ℝ≥0 → Ω → ℝ≥0} (hV : IsStronglyPredictable 𝓕 V)
    (hVmap : ∀ᵐ ω ∂P, lebesgueNNReal.map (fun s ↦ V s ω) = lebesgueNNReal)
    {J : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ : ∀ t, IsSetIntegral 𝓕 P X (timePreimage V t) (J t))
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hY : ∀ t, Measurable (Y t))
    (hYlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun s ↦ J t s ω) atTop (𝓝 (Y t ω)))
    {p : ℕ} {t : Fin p → ℝ≥0} (ht : Monotone t) :
    IdentDistrib
      (fun ω l ↦ Y (t l) ω - (if l.val = 0 then 0 else Y (timeStart t l) ω))
      (fun ω l ↦ X (t l) ω - X (timeStart t l) ω) P P := by
  classical
  let T : ℕ → ℝ≥0 := fun n ↦ n + ∑ l, t l
  let A : ℕ → Fin p → Set (ℝ≥0 × Ω) := fun n l ↦
    incrementPreimage V t l ∩ (Set.Ioc 0 (T n) ×ˢ Set.univ)
  let K : ℕ → Fin p → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun n l ↦
    stoppedProcess (incrementProcess J t l) (fun _ ↦ (T n : WithTop ℝ≥0))
  have hTmono : Monotone T := by
    intro n k hnk
    dsimp [T]
    gcongr
  have hTtop : Tendsto T atTop atTop := by
    dsimp [T]
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop
    exact tendsto_atTop_mono (fun n ↦ le_add_right le_rfl) hnat
  have hb (n : ℕ) : ∑ l, timeStep t l ≤ T n := by
    calc
      ∑ l, timeStep t l ≤ ∑ l, t l := Finset.sum_le_sum fun l _ ↦ timeStep_le l
      _ ≤ (n : ℝ≥0) + ∑ l, t l := le_add_left le_rfl
  have hA (n : ℕ) (l : Fin p) : MeasurableSet[𝓕.predictable] (A n l) :=
    (measurableSet_incrementPreimage hV t l).inter
      (measurableSet_predictable_Ioc_prod 0 (T n) MeasurableSet.univ)
  have hAdisj (n : ℕ) : Pairwise fun l k ↦ Disjoint (A n l) (A n k) := by
    intro l k hlk
    exact (disjoint_incrementPreimage ht hlk).mono Set.inter_subset_left Set.inter_subset_left
  have hAIoc (n : ℕ) (l : Fin p) : A n l ⊆ Set.Ioc 0 (T n) ×ˢ Set.univ := Set.inter_subset_right
  have hK (n : ℕ) (l : Fin p) : IsSetIntegral 𝓕 P X (A n l) (K n l) := by
    exact IsSetIntegral.restrictIoc h𝓕 (measurableSet_incrementPreimage hV t l)
      (isSetIntegral_incrementProcess h𝓕 hV hJ ht l) (T := T n)
  have hduration (l : Fin p) : TendstoInMeasure P (fun n ↦ setDuration (T n) (A n l)) atTop
      (fun _ ↦ (timeStep t l : ℝ≥0∞)) := by
    have hz : ∀ᵐ ω ∂P, Tendsto (fun n ↦ edist (setDuration (T n) (A n l) ω)
        (timeStep t l : ℝ≥0∞)) atTop (𝓝 0) := by
      filter_upwards [tendsto_setDuration_incrementPreimage hV hVmap l hTmono hTtop] with ω hω
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      have hev := (ENNReal.tendsto_nhds ENNReal.coe_ne_top).1 hω ε hε
      filter_upwards [hev] with n hn
      exact (ENNReal.edist_le_iff_le_add_right _ _ _).2 ⟨hn.2, tsub_le_iff_right.1 hn.1⟩
    have hmeas (n : ℕ) : AEMeasurable (fun ω ↦ edist (setDuration (T n) (A n l) ω)
        (timeStep t l : ℝ≥0∞)) P := by
      simp only [ENNReal.edist_eq_max]
      exact ((measurable_setDuration (hA n l)).sub measurable_const).max
        (measurable_const.sub (measurable_setDuration (hA n l))) |>.aemeasurable
    have htim := tendstoInMeasure_zero_of_ae hmeas hz
    intro ε hε
    simpa only [ENNReal.edist_zero_right] using htim ε hε
  have hEval (l : Fin p) (n : ℕ) (ω : Ω) : K n l (T n) ω = incrementProcess J t l (T n) ω := by
    change incrementProcess J t l (min (T n : WithTop ℝ≥0) (T n : WithTop ℝ≥0)).untopA ω = _
    rw [min_self, WithTop.untopA_coe_nnreal]
  have hlimOne (l : Fin p) : ∀ᵐ ω ∂P, Tendsto (fun n ↦ K n l (T n) ω) atTop
      (𝓝 (Y (t l) ω - (if l.val = 0 then 0 else Y (timeStart t l) ω))) := by
    by_cases hl : l.val = 0
    · filter_upwards [hYlim (t l)] with ω hω
      simp only [hEval, incrementProcess, hl, ite_true, sub_zero]
      exact hω.comp hTtop
    · filter_upwards [hYlim (t l), hYlim (timeStart t l)] with ω h₁ h₂
      simp only [hEval, incrementProcess, hl, ite_false]
      exact (h₁.comp hTtop).sub (h₂.comp hTtop)
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ fun l ↦ K n l (T n) ω) atTop
      (𝓝 (fun l ↦ Y (t l) ω - (if l.val = 0 then 0 else Y (timeStart t l) ω))) := by
    filter_upwards [ae_all_iff.2 hlimOne] with ω hω
    exact tendsto_pi_nhds.2 hω
  have hKm (n : ℕ) : Measurable (fun ω l ↦ K n l (T n) ω) := by
    rw [measurable_pi_iff]
    intro l
    exact IsSetIntegral.measurable h𝓕 (hK n l) (T n)
  have hYm : Measurable (fun ω l ↦ Y (t l) ω - (if l.val = 0 then 0 else Y (timeStart t l) ω)) := by
    rw [measurable_pi_iff]
    intro l
    exact (hY (t l)).sub (by split_ifs; exact measurable_const; exact hY _)
  have hXm : Measurable (fun ω l ↦ X (t l) ω - X (timeStart t l) ω) := by
    rw [measurable_pi_iff]
    intro l
    exact ((hX 0).measurable _).sub ((hX 0).measurable _)
  apply identDistrib_of_ae_tendsto_and_integral_tendsto hKm hXm hYm hae
  intro f
  have hlim := tendsto_integral_setIntegral_of_tendstoInMeasure_setDuration
    h𝓕 hXc hXsemi (fun n ↦ hX (T n)) hb hA hAdisj hAIoc hK hduration f
  simpa only [prefixSum_timeStep ht, timeStart_add_timeStep ht] using hlim

private def partialSum {E : Type*} [AddCommGroup E] {p : ℕ} (z : Fin p → E) (l : Fin p) : E :=
  ∑ k ∈ Finset.univ.filter (fun k ↦ k ≤ l), z k

private lemma partialSum_succ {E : Type*} [AddCommGroup E] {p : ℕ}
    (z : Fin (p + 1) → E) (l : Fin p) :
    partialSum z l.succ = partialSum z l.castSucc + z l.succ := by
  classical
  have hfilter : (Finset.univ.filter (fun i : Fin (p + 1) ↦ i ≤ l.succ)) =
      insert l.succ (Finset.univ.filter (fun i : Fin (p + 1) ↦ i ≤ l.castSucc)) := by
    ext i
    by_cases hi : i = l.succ
    · subst i
      simp
    · have hv : i.val ≠ l.val + 1 := fun h ↦ hi (Fin.ext h)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      omega
  rw [partialSum, partialSum, hfilter, Finset.sum_insert (by simp), add_comm]

private lemma partialSum_zero {E : Type*} [AddCommGroup E] {p : ℕ}
    (z : Fin (p + 1) → E) : partialSum z 0 = z 0 := by
  classical
  have hfilter : (Finset.univ.filter (fun k : Fin (p + 1) ↦ k ≤ 0)) = {0} := by
    ext i
    simp
  rw [partialSum, hfilter]
  simp

private lemma measurable_partialSum {E : Type*} [MeasurableSpace E] [AddCommGroup E]
    [MeasurableAdd₂ E] {p : ℕ} {z : Ω → Fin p → E}
    (hz : ∀ l, Measurable fun ω ↦ z ω l) : Measurable (fun ω l ↦ partialSum (z ω) l) := by
  rw [measurable_pi_iff]
  intro l
  exact Finset.measurable_sum _ fun k _ ↦ hz k

private lemma partialSum_incrementY {p : ℕ} {t : Fin p → ℝ≥0}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (ω : Ω) (l : Fin p) :
    partialSum (fun k ↦ Y (t k) ω - (if k.val = 0 then 0 else Y (timeStart t k) ω)) l = Y (t l) ω := by
  cases p with
  | zero => exact Fin.elim0 l
  | succ p =>
      induction l using Fin.induction with
      | zero => rw [partialSum_zero]; simp
      | succ k ih =>
          rw [partialSum_succ, ih]
          change Y (t k.castSucc) ω + (Y (t k.succ) ω - Y (t k.castSucc) ω) = _
          abel

private lemma partialSum_incrementX {p : ℕ} {t : Fin p → ℝ≥0}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (ω : Ω) (l : Fin p) :
    partialSum (fun k ↦ X (t k) ω - X (timeStart t k) ω) l = X (t l) ω - X 0 ω := by
  cases p with
  | zero => exact Fin.elim0 l
  | succ p =>
      induction l using Fin.induction with
      | zero => rw [partialSum_zero]; simp [timeStart]
      | succ k ih =>
          rw [partialSum_succ, ih]
          change X (t k.castSucc) ω - X 0 ω + (X (t k.succ) ω - X (t k.castSucc) ω) = _
          abel

private lemma identDistrib_ordered_values {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ v, IsFiltrationExchangeableUpTo 𝓕 X v P)
    (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    (hXzero : ∀ᵐ ω ∂P, X 0 ω = 0)
    {V : ℝ≥0 → Ω → ℝ≥0} (hV : IsStronglyPredictable 𝓕 V)
    (hVmap : ∀ᵐ ω ∂P, lebesgueNNReal.map (fun s ↦ V s ω) = lebesgueNNReal)
    {J : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ : ∀ t, IsSetIntegral 𝓕 P X (timePreimage V t) (J t))
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hY : ∀ t, Measurable (Y t))
    (hYlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun s ↦ J t s ω) atTop (𝓝 (Y t ω)))
    {p : ℕ} {t : Fin p → ℝ≥0} (ht : Monotone t) :
    IdentDistrib (fun ω l ↦ Y (t l) ω) (fun ω l ↦ X (t l) ω) P P := by
  have hinc := identDistrib_increments h𝓕 hX hXc hXsemi hV hVmap hJ hY hYlim ht
  have hcomp := hinc.comp (measurable_partialSum (fun l ↦ measurable_pi_apply l))
  have hYX : IdentDistrib (fun ω l ↦ Y (t l) ω) (fun ω l ↦ X (t l) ω - X 0 ω) P P := by
    refine ⟨?_, ?_, ?_⟩
    · exact (measurable_pi_iff.2 fun l ↦ hY (t l)).aemeasurable
    · exact (measurable_pi_iff.2 fun l ↦ ((hX 0).measurable _).sub ((hX 0).measurable _)).aemeasurable
    · calc
        P.map (fun ω l ↦ Y (t l) ω) = P.map ((fun z l ↦ partialSum z l) ∘
            (fun ω l ↦ Y (t l) ω - (if l.val = 0 then 0 else Y (timeStart t l) ω))) := by
          apply Measure.map_congr
          exact .of_forall fun ω ↦ funext fun l ↦ (partialSum_incrementY ω l).symm
        _ = P.map ((fun z l ↦ partialSum z l) ∘
            (fun ω l ↦ X (t l) ω - X (timeStart t l) ω)) := hcomp.map_eq
        _ = P.map (fun ω l ↦ X (t l) ω - X 0 ω) := by
          apply Measure.map_congr
          exact .of_forall fun ω ↦ funext fun l ↦ partialSum_incrementX ω l
  refine ⟨hYX.aemeasurable_fst, (measurable_pi_iff.2 fun l ↦ (hX 0).measurable _).aemeasurable, ?_⟩
  apply hYX.map_eq.trans
  apply Measure.map_congr
  filter_upwards [hXzero] with ω hω
  funext l
  rw [hω, sub_zero]

/-- [kallenberg2021], Theorem 27.16, for `I = ℝ₊`: a predictable measure-preserving time
transformation of a regular filtration-exchangeable process has a predictable image, and every such
image has the law of the original process. -/
theorem exists_isPredictableImage_and_identDistrib {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsFiltrationExchangeableProcess 𝓕 X P)
    (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    {V : ℝ≥0 → Ω → ℝ≥0} (hV : IsStronglyPredictable 𝓕 V)
    (hVmap : ∀ᵐ ω ∂P, lebesgueNNReal.map (fun s ↦ V s ω) = lebesgueNNReal) :
    (∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), IsPredictableImage 𝓕 P X V Y) ∧
      ∀ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), IsPredictableImage 𝓕 P X V Y →
        IdentDistrib (fun ω t ↦ Y t ω) (fun ω t ↦ X t ω) P P := by
  have hXup : ∀ v, IsFiltrationExchangeableUpTo 𝓕 X v P :=
    fun v ↦ isFiltrationExchangeableUpTo_of_isFiltrationExchangeableProcess hX v
  have hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i :=
    isVectorSemimartingale_of_isFiltrationExchangeableProcess h𝓕 hX hXc
  obtain ⟨Y₀, J, hY₀, hY₀m, hJ, hY₀lim⟩ :=
    exists_measurable_predictableImage h𝓕 hXup hXc hXsemi hV hVmap
  refine ⟨⟨Y₀, hY₀⟩, ?_⟩
  intro Y hY
  have hVersion : IsVersion P Y Y₀ := isVersion_of_isPredictableImage h𝓕 hY hY₀
  have : P.IsComplete := h𝓕.isComplete
  have hYm (t : ℝ≥0) : Measurable (Y t) := by
    apply (aemeasurable_iff_measurable (μ := P)).mp
    exact (hY₀m t).aemeasurable.congr (hVersion t).symm
  have hXm (t : ℝ≥0) : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  rw [identDistrib_iff_forall_finset_identDistrib
    (measurable_pi_iff.2 hYm).aemeasurable (measurable_pi_iff.2 hXm).aemeasurable]
  intro K
  let e := K.orderIsoOfFin rfl
  let t : Fin K.card → ℝ≥0 := fun i ↦ (e i : ℝ≥0)
  have ht : Monotone t := e.strictMono.monotone
  have hOrdered := identDistrib_ordered_values h𝓕 hXup hXc hXsemi hX.zero hV hVmap hJ hY₀m hY₀lim ht
  have hfin : IdentDistrib (fun ω ↦ K.restrict (Y₀ · ω)) (fun ω ↦ K.restrict (X · ω)) P P := by
    have h := hOrdered.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (e.symm i))
    have hi (i : K) : t (e.symm i) = i := congrArg Subtype.val (e.apply_symm_apply i)
    simp only [Function.comp_def, hi] at h
    exact h
  have hmapVersion : P.map (fun ω ↦ K.restrict (Y · ω)) = P.map (fun ω ↦ K.restrict (Y₀ · ω)) := by
    apply Measure.map_congr
    have hall : ∀ᵐ ω ∂P, ∀ i : K, Y i ω = Y₀ i ω := by
      rw [ae_all_iff]
      intro i
      exact hVersion i
    filter_upwards [hall] with ω hω
    exact funext hω
  exact ⟨(Finset.measurable_restrict K).comp (measurable_pi_iff.2 hYm) |>.aemeasurable,
    (Finset.measurable_restrict K).comp (measurable_pi_iff.2 hXm) |>.aemeasurable,
    hmapVersion.trans hfin.map_eq⟩

end Kallenberg.Internal.StochasticIntegrators
