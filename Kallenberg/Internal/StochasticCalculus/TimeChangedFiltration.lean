/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.StochasticCalculus.DefinitionsIntegral

/-! # Auxiliary results: the time-changed filtration is right-continuous and complete

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.Approximation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {τ : ℝ≥0 → Ω → ℝ≥0}

/-- [kallenberg2021], before Theorem 18.24: an event belongs to the time-changed σ-field
`hτ.filtration s` iff it is measurable and `A ∩ {τ s ≤ t} ∈ 𝓕 t` for every `t`. -/
lemma mem_filtration_iff (hτ : IsFiniteTimeChange 𝓕 τ) {s : ℝ≥0} {A : Set Ω} :
    MeasurableSet[hτ.filtration s] A ↔
      MeasurableSet[m] A ∧ ∀ t : ℝ≥0, MeasurableSet[𝓕 t] (A ∩ {ω | τ s ω ≤ t}) := by
  change MeasurableSet[(hτ.isStoppingTime s).ambientSpace] A ↔ _
  constructor
  · rintro ⟨hA, h⟩
    exact ⟨hA, fun t ↦ by simpa only [WithTop.coe_le_coe] using h t⟩
  · rintro ⟨hA, h⟩
    exact ⟨hA, fun t ↦ by simpa only [WithTop.coe_le_coe] using h t⟩

/-- The sequence `s + 1 / (n + 1)` tends to `s` from the right in `ℝ≥0`. -/
private lemma tendsto_add_step (s : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ s + 1 / ((n : ℝ≥0) + 1)) atTop (𝓝[>] s) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 (0 : ℝ≥0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h.const_add s
  · exact Eventually.of_forall fun n ↦ lt_add_of_pos_right s (by positivity)

/-- Right-continuity of `τ` identifies `{τ s < v}` as the union of the events
`{τ (s + 1 / (n + 1)) < v}`. -/
private lemma lt_timeChange_union (hτ : IsFiniteTimeChange 𝓕 τ) (s v : ℝ≥0) :
    {ω | τ s ω < v} = ⋃ n : ℕ, {ω | τ (s + 1 / ((n : ℝ≥0) + 1)) ω < v} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro h
    have hcont : Tendsto (fun r : ℝ≥0 ↦ τ r ω) (𝓝[>] s) (𝓝 (τ s ω)) :=
      hτ.isRightContinuous ω s
    have hlim : Tendsto (fun n : ℕ ↦ τ (s + 1 / ((n : ℝ≥0) + 1)) ω) atTop (𝓝 (τ s ω)) :=
      hcont.comp (tendsto_add_step s)
    exact (hlim.eventually (gt_mem_nhds h)).exists
  · rintro ⟨n, hn⟩
    exact (hτ.mono ω (lt_add_of_pos_right s (by positivity)).le).trans_lt hn

/-- If `A ∈ hτ.filtration s`, then `A ∩ {τ s < t} ∈ 𝓕 t`. -/
private lemma measurableSet_lt_of_mem_filtration (hτ : IsFiniteTimeChange 𝓕 τ) {s : ℝ≥0} {A : Set Ω}
    (hA : MeasurableSet[hτ.filtration s] A) (t : ℝ≥0) :
    MeasurableSet[𝓕 t] (A ∩ {ω | τ s ω < t}) := by
  have hA_le : ∀ q : ℝ≥0, MeasurableSet[𝓕 q] (A ∩ {ω | τ s ω ≤ q}) :=
    (mem_filtration_iff hτ).1 hA |>.2
  have hset : A ∩ {ω | τ s ω < t} =
      ⋃ q : {q : ℚ // 0 ≤ q ∧ Real.toNNReal q < t},
        A ∩ {ω | τ s ω ≤ Real.toNNReal q} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hA, hlt⟩
      obtain ⟨q, hq0, hltq, qlt⟩ := (NNReal.lt_iff_exists_rat_btwn (τ s ω) t).1 hlt
      exact ⟨⟨q, hq0, qlt⟩, hA, hltq.le⟩
    · rintro ⟨q, hA, hle⟩
      exact ⟨hA, lt_of_le_of_lt hle q.2.2⟩
  rw [hset]
  exact MeasurableSet.iUnion fun q ↦ 𝓕.mono q.2.2.le _ (hA_le (Real.toNNReal q.1))

/-- [kallenberg2021], before Theorem 18.24: a right-continuous filtration induces a
right-continuous filtration under a finite time change. -/
private lemma isRightContinuous_filtration (hτ : IsFiniteTimeChange 𝓕 τ) (h𝓕 : 𝓕.IsRightContinuous) :
    hτ.filtration.IsRightContinuous := by
  refine ⟨fun s A hA ↦ ?_⟩
  rw [Filtration.rightCont_eq] at hA
  simp only [MeasurableSpace.measurableSet_iInf] at hA
  apply (mem_filtration_iff hτ).2
  constructor
  · exact ((mem_filtration_iff hτ).1 (hA (s + 1) (lt_add_of_pos_right s one_pos))).1
  · intro t
    have hlt : ∀ v : ℝ≥0, MeasurableSet[𝓕 v] (A ∩ {ω | τ s ω < v}) := by
      intro v
      have hset : A ∩ {ω | τ s ω < v} =
          ⋃ n : ℕ, A ∩ {ω | τ (s + 1 / ((n : ℝ≥0) + 1)) ω < v} := by
        rw [lt_timeChange_union hτ s v, Set.inter_iUnion]
      rw [hset]
      exact MeasurableSet.iUnion fun n ↦
        measurableSet_lt_of_mem_filtration hτ
          (hA (s + 1 / ((n : ℝ≥0) + 1)) (lt_add_of_pos_right s (by positivity))) v
    have hrc : MeasurableSet[𝓕.rightCont t] (A ∩ {ω | τ s ω ≤ t}) := by
      rw [Filtration.rightCont_eq]
      simp only [MeasurableSpace.measurableSet_iInf]
      intro v hv
      have hle_v : MeasurableSet[𝓕 v] {ω | τ s ω ≤ t} :=
        𝓕.mono hv.le _ (by simpa only [WithTop.coe_le_coe] using hτ.isStoppingTime s t)
      have hset : A ∩ {ω | τ s ω ≤ t} =
          (A ∩ {ω | τ s ω < v}) ∩ {ω | τ s ω ≤ t} := by
        ext ω
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, lt_of_le_of_lt h2 hv⟩, h2⟩
        · rintro ⟨⟨h1, _⟩, h2⟩
          exact ⟨h1, h2⟩
      rw [hset]
      exact (hlt v).inter hle_v
    exact h𝓕.RC t _ hrc

/-- [kallenberg2021], before Theorem 18.24: a filtration complete for `P` induces a
filtration complete for `P` under a finite time change. -/
private lemma isCompleteFor_filtration (hτ : IsFiniteTimeChange 𝓕 τ)
    (h𝓕 : 𝓕.IsCompleteFor P) : hτ.filtration.IsCompleteFor P := by
  refine ⟨h𝓕.isComplete, fun s A hA0 ↦ ?_⟩
  apply (mem_filtration_iff hτ).2
  constructor
  · exact h𝓕.isComplete.out A hA0
  · intro t
    exact h𝓕.measurableSet_of_null t (A ∩ {ω | τ s ω ≤ t})
      (measure_mono_null Set.inter_subset_left hA0)

/-- [kallenberg2021], before Theorem 18.24: if `𝓕` is right-continuous, so is the induced filtration
`𝓖 s = 𝓕_{τ s}` of a finite random time change. If `𝓕` is complete, so is `𝓖`. -/
theorem isRightContinuous_and_isCompleteFor_timeChange (hτ : IsFiniteTimeChange 𝓕 τ) :
    (𝓕.IsRightContinuous → hτ.filtration.IsRightContinuous) ∧
      (𝓕.IsCompleteFor P → hτ.filtration.IsCompleteFor P) :=
  ⟨isRightContinuous_filtration hτ, isCompleteFor_filtration hτ⟩

end Kallenberg.Internal.StochasticCalculus
