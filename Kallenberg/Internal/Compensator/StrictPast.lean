/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions

/-! # Auxiliary results ([kallenberg2021], 10.1)

Lemmas for the proofs of the statements of `Kallenberg.Compensator.PredictableTimes`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Compensator

section Helpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Repairing a set by null sets inside any σ-field that contains all `P`-null sets. -/
private lemma node_measurableSet_of_ae_iff_of_null {C : MeasurableSpace Ω}
    (hnull : ∀ A : Set Ω, P A = 0 → MeasurableSet[C] A) {A B : Set Ω}
    (hB : MeasurableSet[C] B) (h : ∀ᵐ ω ∂P, ω ∈ A ↔ ω ∈ B) :
    MeasurableSet[C] A := by
  have hbad : P {ω | ¬ (ω ∈ A ↔ ω ∈ B)} = 0 := ae_iff.mp h
  have hAB : P (A \ B) = 0 := by
    refine measure_mono_null ?_ hbad
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff] at hω ⊢
    intro hiff
    exact hω.2 (hiff.mp hω.1)
  have hBA : P (B \ A) = 0 := by
    refine measure_mono_null ?_ hbad
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff] at hω ⊢
    intro hiff
    exact hω.2 (hiff.mpr hω.1)
  have h1 : MeasurableSet[C] (B \ (B \ A)) := hB.diff (hnull _ hBA)
  have h2 : MeasurableSet[C] (A \ B) := hnull _ hAB
  have heq : A = (B \ (B \ A)) ∪ (A \ B) := by
    ext ω
    simp only [Set.mem_union, Set.mem_sdiff]
    tauto
  rw [heq]
  exact h1.union h2

/-- For a complete filtration, every `P`-null set belongs to the σ-field `𝓕_τ` of an optional time.
-/
private lemma node_measurableSet_ambientSpace_of_null (h𝓕 : 𝓕.IsCompleteFor P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {A : Set Ω} (hA : P A = 0) :
    MeasurableSet[hτ.ambientSpace] A := by
  refine ⟨h𝓕.isComplete.out A hA, fun t ↦ ?_⟩
  exact h𝓕.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_left hA)

/-- The initial σ-field always lies in a strict past. -/
private lemma node_filtration_zero_le_strictPast (𝓕 : Filtration ℝ≥0 m) (τ : Ω → WithTop ℝ≥0) :
    𝓕 0 ≤ 𝓕.strictPast τ := by
  have hbot : (0 : ℝ≥0) = ⊥ := rfl
  rw [hbot]
  exact le_sup_left

/-- For a complete filtration, every `P`-null set belongs to every strict past. -/
private lemma node_measurableSet_strictPast_of_null (h𝓕 : 𝓕.IsCompleteFor P)
    (τ : Ω → WithTop ℝ≥0) {A : Set Ω} (hA : P A = 0) :
    MeasurableSet[𝓕.strictPast τ] A :=
  node_filtration_zero_le_strictPast 𝓕 τ _ (h𝓕.measurableSet_of_null 0 A hA)

/-- The book's σ-field at an optional time is non-decreasing in the time. -/
private lemma node_ambientSpace_mono {σ τ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) (h : ∀ ω, σ ω ≤ τ ω) :
    hσ.ambientSpace ≤ hτ.ambientSpace := by
  refine fun A hA => ⟨hA.1, fun t => ?_⟩
  have hset : A ∩ {ω | τ ω ≤ t} = (A ∩ {ω | σ ω ≤ t}) ∩ {ω | τ ω ≤ t} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hAω, hτt⟩
      exact ⟨⟨hAω, (h ω).trans hτt⟩, hτt⟩
    · rintro ⟨⟨hAω, _⟩, hτt⟩
      exact ⟨hAω, hτt⟩
  rw [hset]
  exact (hA.2 t).inter (hτ t)

/-- A rational strictly above a nonnegative real. -/
private noncomputable def nodeRatNN (q : ℚ) : ℝ≥0 :=
  Real.toNNReal (q : ℝ)

/-- Between two ordered values in `WithTop ℝ≥0`, there is a nonnegative rational value. -/
private lemma node_exists_rat_le_lt {a b : WithTop ℝ≥0} (h : a < b) :
    ∃ q : ℚ, a ≤ (nodeRatNN q : WithTop ℝ≥0) ∧ (nodeRatNN q : WithTop ℝ≥0) < b := by
  cases b with
  | top =>
    cases a with
    | top => exact absurd h (not_top_lt)
    | coe a =>
      obtain ⟨q, _, haq, _⟩ := (NNReal.lt_iff_exists_rat_btwn a (a + 1)).mp (lt_add_one a)
      refine ⟨q, ?_, WithTop.coe_lt_top _⟩
      exact WithTop.coe_le_coe.mpr haq.le
  | coe b =>
    cases a with
    | top => exact absurd h (not_top_lt)
    | coe a =>
      have hab : a < b := WithTop.coe_lt_coe.mp h
      obtain ⟨q, _, haq, hqb⟩ := (NNReal.lt_iff_exists_rat_btwn a b).mp hab
      refine ⟨q, ?_, ?_⟩
      · exact WithTop.coe_le_coe.mpr haq.le
      · exact WithTop.coe_lt_coe.mpr hqb

/-- Off a null set, the zero set of an announced time is the intersection of the zero sets of its
announcers. -/
private lemma node_ae_eq_zero_set {τ : Ω → WithTop ℝ≥0} {τ' : ℕ → Ω → WithTop ℝ≥0}
    (hτ : IsAnnouncedBy 𝓕 P τ τ') :
    ∀ᵐ ω ∂P, ω ∈ {ω | τ ω = 0} ↔ ω ∈ ⋂ n, {ω | τ' n ω = 0} := by
  filter_upwards [hτ.mono, hτ.tendsto] with ω hmono htend
  simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  constructor
  · intro h0 n
    have hle : τ' n ω ≤ τ ω := hmono.ge_of_tendsto htend n
    rw [h0] at hle
    exact le_antisymm hle zero_le
  · intro hall
    have hle : τ ω ≤ (0 : WithTop ℝ≥0) := le_of_tendsto' htend (fun n => by rw [hall n])
    exact le_antisymm hle zero_le

/-- For an announced time and a complete filtration, its zero set belongs to every strict past. -/
private lemma node_measurableSet_strictPast_zero (h𝓕 : 𝓕.IsCompleteFor P)
    {τ : Ω → WithTop ℝ≥0} {τ' : ℕ → Ω → WithTop ℝ≥0}
    (hτ : IsAnnouncedBy 𝓕 P τ τ') (σ : Ω → WithTop ℝ≥0) :
    MeasurableSet[𝓕.strictPast σ] {ω | τ ω = 0} := by
  have hB : MeasurableSet[𝓕.strictPast σ] (⋂ n, {ω | τ' n ω = 0}) := by
    refine node_filtration_zero_le_strictPast 𝓕 σ _ ?_
    exact MeasurableSet.iInter fun n => (hτ.isStoppingTime n).measurableSet_eq 0
  exact node_measurableSet_of_ae_iff_of_null
    (fun A hA => node_measurableSet_strictPast_of_null h𝓕 σ hA) hB (node_ae_eq_zero_set hτ)

end Helpers

section StrictPast

set_option linter.unusedSectionVars false

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {σ τ : Ω → WithTop ℝ≥0}

/-- [kallenberg2021], before Lemma 10.1: for a complete filtration, predictable times are optional.
-/
theorem isStoppingTime_of_isPredictableTime (h𝓕 : 𝓕.IsCompleteFor P) (hτ : IsPredictableTime 𝓕 P τ) :
    IsStoppingTime 𝓕 τ := by
  obtain ⟨σ, hσ⟩ := hτ
  intro t
  have hB : MeasurableSet[𝓕 t] (⋂ n, {ω | σ n ω ≤ (t : WithTop ℝ≥0)}) :=
    MeasurableSet.iInter fun n => hσ.isStoppingTime n t
  refine node_measurableSet_of_ae_iff_of_null
    (fun A hA => h𝓕.measurableSet_of_null t A hA) hB ?_
  filter_upwards [hσ.mono, hσ.tendsto, hσ.lt] with ω hmono htend hlt
  simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  constructor
  · intro hle n
    by_cases h0 : τ ω = 0
    · have hle0 : σ n ω ≤ τ ω := hmono.ge_of_tendsto htend n
      rw [h0] at hle0
      exact hle0.trans (zero_le)
    · have hpos : (0 : WithTop ℝ≥0) < τ ω := lt_of_le_of_ne zero_le (Ne.symm h0)
      exact (hlt hpos n).le.trans hle
  · intro hall
    exact le_of_tendsto' htend hall

/-- [kallenberg2021], Lemma 10.1 (i): for optional times, the trace on `{σ < τ}` of an event of
`𝓕_σ` belongs to `𝓕_{τ-}`, and `𝓕_{τ-} ⊆ 𝓕_τ`. -/
theorem measurableSet_strictPast_inter_lt (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) :
    (∀ A, MeasurableSet[hσ.ambientSpace] A → MeasurableSet[𝓕.strictPast τ] (A ∩ {ω | σ ω < τ ω})) ∧
      𝓕.strictPast τ ≤ hτ.ambientSpace := by
  constructor
  · intro A hA
    have hset : A ∩ {ω | σ ω < τ ω} =
        ⋃ q : ℚ, (A ∩ {ω | σ ω ≤ (nodeRatNN q : WithTop ℝ≥0)}) ∩
          {ω | (nodeRatNN q : WithTop ℝ≥0) < τ ω} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨hAω, hltω⟩
        obtain ⟨q, hq1, hq2⟩ := node_exists_rat_le_lt hltω
        exact ⟨q, ⟨⟨hAω, hq1⟩, hq2⟩⟩
      · rintro ⟨q, ⟨⟨hAω, hle⟩, hltq⟩⟩
        exact ⟨hAω, lt_of_le_of_lt hle hltq⟩
    rw [hset]
    refine MeasurableSet.iUnion fun q => ?_
    have hgen : MeasurableSet[MeasurableSpace.generateFrom
        {B | ∃ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A ∧
          B = A ∩ {ω | (t : WithTop ℝ≥0) < τ ω}}]
        ((A ∩ {ω | σ ω ≤ (nodeRatNN q : WithTop ℝ≥0)}) ∩
          {ω | (nodeRatNN q : WithTop ℝ≥0) < τ ω}) :=
      MeasurableSpace.measurableSet_generateFrom ⟨nodeRatNN q, _, hA.2 (nodeRatNN q), rfl⟩
    have hle : MeasurableSpace.generateFrom
        {B | ∃ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A ∧
          B = A ∩ {ω | (t : WithTop ℝ≥0) < τ ω}} ≤ 𝓕.strictPast τ := le_sup_right
    exact hle _ hgen
  · rw [Filtration.strictPast]
    refine sup_le ?_ ?_
    · have h0 : 𝓕 0 ≤ hτ.ambientSpace := by
        intro B hB
        refine ⟨𝓕.le 0 B hB, fun t => ?_⟩
        have hBt : MeasurableSet[𝓕 t] B := 𝓕.mono zero_le B hB
        exact hBt.inter (hτ t)
      exact (𝓕.mono (bot_le : (⊥ : ℝ≥0) ≤ 0)).trans h0
    · refine MeasurableSpace.generateFrom_le fun B hB => ?_
      rcases hB with ⟨s, A, hA, rfl⟩
      refine ⟨?_, fun t => ?_⟩
      · have hmA : MeasurableSet[m] A := 𝓕.le s A hA
        have hmτs : MeasurableSet[m] {ω | τ ω ≤ (s : WithTop ℝ≥0)} :=
          𝓕.le s _ (hτ s)
        have hltcomp : MeasurableSet[m] {ω | (s : WithTop ℝ≥0) < τ ω} := by
          have : {ω | (s : WithTop ℝ≥0) < τ ω} = {ω | τ ω ≤ (s : WithTop ℝ≥0)}ᶜ := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
          rw [this]
          exact hmτs.compl
        exact hmA.inter hltcomp
      · by_cases hst : s ≤ t
        · have hAt : MeasurableSet[𝓕 t] A := 𝓕.mono hst A hA
          have h_st : MeasurableSet[𝓕 t] {ω | τ ω ≤ (s : WithTop ℝ≥0)} :=
            𝓕.mono hst _ (hτ s)
          have h_t : MeasurableSet[𝓕 t] {ω | τ ω ≤ (t : WithTop ℝ≥0)} := hτ t
          have hset : (A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}) ∩
                {ω | τ ω ≤ (t : WithTop ℝ≥0)} =
              A ∩ ({ω | τ ω ≤ (s : WithTop ℝ≥0)}ᶜ ∩
                {ω | τ ω ≤ (t : WithTop ℝ≥0)}) := by
            ext ω
            simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
            tauto
          rw [hset]
          exact hAt.inter (h_st.compl.inter h_t)
        · have hempty : (A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}) ∩
              {ω | τ ω ≤ (t : WithTop ℝ≥0)} = ∅ := by
            ext ω
            constructor
            · intro hω
              simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hω
              have hlt : (s : WithTop ℝ≥0) < τ ω := hω.1.2
              have hle : τ ω ≤ (t : WithTop ℝ≥0) := hω.2
              exact hst (WithTop.coe_le_coe.mp (le_trans (le_of_lt hlt) hle))
            · intro hω
              exact absurd hω (Set.notMem_empty ω)
          rw [hempty]
          exact @MeasurableSet.empty Ω (𝓕 t)

/-- [kallenberg2021], Lemma 10.1 (ii): the event `{σ < τ}` belongs to `𝓕_{σ-}` and to `𝓕_{τ-}` for
`σ` optional and `τ` predictable. -/
theorem measurableSet_strictPast_lt (h𝓕 : 𝓕.IsCompleteFor P) (hσ : IsStoppingTime 𝓕 σ)
    (hτ : IsPredictableTime 𝓕 P τ) :
    MeasurableSet[𝓕.strictPast σ] {ω | σ ω < τ ω} ∧ MeasurableSet[𝓕.strictPast τ] {ω | σ ω < τ ω} := by
  obtain ⟨τ', hτ'⟩ := hτ
  have hτs : IsStoppingTime 𝓕 τ := isStoppingTime_of_isPredictableTime h𝓕 ⟨τ', hτ'⟩
  constructor
  · have hB0 : MeasurableSet[𝓕.strictPast σ] (⋂ n, {ω | τ' n ω = 0}) := by
      refine node_filtration_zero_le_strictPast 𝓕 σ _ ?_
      exact MeasurableSet.iInter fun n => (hτ'.isStoppingTime n).measurableSet_eq 0
    have hB1 : MeasurableSet[𝓕.strictPast σ] (⋃ n, {ω | σ ω ≤ τ' n ω}) := by
      refine MeasurableSet.iUnion fun n => ?_
      have hlt : MeasurableSet[𝓕.strictPast σ] {ω | τ' n ω < σ ω} := by
        have h := (measurableSet_strictPast_inter_lt (hτ'.isStoppingTime n) hσ).1 Set.univ
          MeasurableSet.univ
        simpa using h
      have hset : {ω | σ ω ≤ τ' n ω} = {ω | τ' n ω < σ ω}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
      rw [hset]
      exact hlt.compl
    have hB : MeasurableSet[𝓕.strictPast σ]
        ((⋂ n, {ω | τ' n ω = 0})ᶜ ∩ ⋃ n, {ω | σ ω ≤ τ' n ω}) := hB0.compl.inter hB1
    refine node_measurableSet_of_ae_iff_of_null
      (fun A hA => node_measurableSet_strictPast_of_null h𝓕 σ hA) hB ?_
    filter_upwards [hτ'.mono, hτ'.tendsto, hτ'.lt] with ω hmono htend hlt
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iInter,
      Set.mem_iUnion]
    constructor
    · intro hστ
      have hpos : (0 : WithTop ℝ≥0) < τ ω := lt_of_le_of_lt zero_le hστ
      refine ⟨?_, ?_⟩
      · intro hall
        have hτle : τ ω ≤ (0 : WithTop ℝ≥0) := le_of_tendsto' htend (fun n => by rw [hall n])
        exact (not_lt_of_ge hτle) hpos
      · by_contra hno
        push Not at hno
        have hτleσ : τ ω ≤ σ ω := le_of_tendsto' htend (fun n => (hno n).le)
        exact (not_le_of_gt hστ) hτleσ
    · rintro ⟨hnotB0, n, hn⟩
      have hτne : τ ω ≠ 0 := by
        intro h0
        exact hnotB0 (by
          intro k
          have hle : τ' k ω ≤ τ ω := hmono.ge_of_tendsto htend k
          rw [h0] at hle
          exact le_antisymm hle zero_le)
      have hpos : (0 : WithTop ℝ≥0) < τ ω := lt_of_le_of_ne zero_le (Ne.symm hτne)
      exact lt_of_le_of_lt hn (hlt hpos n)
  · have h := (measurableSet_strictPast_inter_lt hσ hτs).1 Set.univ MeasurableSet.univ
    simpa using h

/-- [kallenberg2021], Lemma 10.1 (iii): the σ-fields `𝓕_{τ_n}` generate `𝓕_{τ-}`, for every sequence
`τ_n` announcing `τ`. -/
theorem iSup_ambientSpace_eq_strictPast (h𝓕 : 𝓕.IsCompleteFor P) {τ' : ℕ → Ω → WithTop ℝ≥0}
    (hτ : IsAnnouncedBy 𝓕 P τ τ') : ⨆ n, (hτ.isStoppingTime n).ambientSpace = 𝓕.strictPast τ := by
  have hτs : IsStoppingTime 𝓕 τ := isStoppingTime_of_isPredictableTime h𝓕 ⟨τ', hτ⟩
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n => ?_
    intro A hA
    have hE1 : MeasurableSet[𝓕.strictPast τ] (A ∩ {ω | τ' n ω < τ ω}) :=
      (measurableSet_strictPast_inter_lt (hτ.isStoppingTime n) hτs).1 A hA
    have hC0 : MeasurableSet[𝓕 0] (A ∩ {ω | τ' n ω = 0}) := by
      have h := hA.2 (0 : ℝ≥0)
      have hset : (A ∩ {ω | τ' n ω = 0}) =
          (A ∩ {ω | τ' n ω ≤ (0 : ℝ≥0)}) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hAω, h0⟩
          exact ⟨hAω, le_of_eq h0⟩
        · rintro ⟨hAω, hle⟩
          exact ⟨hAω, le_antisymm hle zero_le⟩
      rw [hset]
      exact h
    have hD : MeasurableSet[𝓕.strictPast τ] {ω | τ ω = 0} :=
      node_measurableSet_strictPast_zero h𝓕 hτ τ
    have hE2 : MeasurableSet[𝓕.strictPast τ]
        ((A ∩ {ω | τ' n ω = 0}) ∩ {ω | τ ω = 0}) :=
      (node_filtration_zero_le_strictPast 𝓕 τ _ hC0).inter hD
    have hE : MeasurableSet[𝓕.strictPast τ]
        ((A ∩ {ω | τ' n ω < τ ω}) ∪
          ((A ∩ {ω | τ' n ω = 0}) ∩ {ω | τ ω = 0})) := hE1.union hE2
    refine node_measurableSet_of_ae_iff_of_null
      (fun B hB => node_measurableSet_strictPast_of_null h𝓕 τ hB) hE ?_
    filter_upwards [hτ.mono, hτ.tendsto, hτ.lt] with ω hmono htend hlt
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
    constructor
    · intro hAω
      by_cases h0 : τ ω = 0
      · right
        have hle := hmono.ge_of_tendsto htend n
        rw [h0] at hle
        exact ⟨⟨hAω, le_antisymm hle zero_le⟩, h0⟩
      · left
        have hpos : (0 : WithTop ℝ≥0) < τ ω := lt_of_le_of_ne zero_le (Ne.symm h0)
        exact ⟨hAω, hlt hpos n⟩
    · rintro (⟨hAω, _⟩ | ⟨⟨hAω, _⟩, _⟩) <;> exact hAω
  · rw [Filtration.strictPast]
    refine sup_le ?_ ?_
    · have h0 : 𝓕 0 ≤ (⨆ n, (hτ.isStoppingTime n).ambientSpace) := by
        refine le_trans ?_ (le_iSup (fun n => (hτ.isStoppingTime n).ambientSpace) 0)
        intro B hB
        refine ⟨𝓕.le 0 B hB, fun u => ?_⟩
        have hBu : MeasurableSet[𝓕 u] B := 𝓕.mono zero_le B hB
        exact hBu.inter (hτ.isStoppingTime 0 u)
      exact (𝓕.mono (bot_le : (⊥ : ℝ≥0) ≤ 0)).trans h0
    · refine MeasurableSpace.generateFrom_le fun B hB => ?_
      rcases hB with ⟨t, A, hA, rfl⟩
      have h_ae : ∀ᵐ ω ∂P, ω ∈ A ∩ {ω | (t : WithTop ℝ≥0) < τ ω} ↔
          ω ∈ ⋃ n, (A ∩ {ω | (t : WithTop ℝ≥0) < τ' n ω}) := by
        filter_upwards [hτ.mono, hτ.tendsto] with ω hmono htend
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
        constructor
        · rintro ⟨hAω, htτ⟩
          have hex : ∃ n, (t : WithTop ℝ≥0) < τ' n ω := by
            by_contra hno
            push Not at hno
            have hτle : τ ω ≤ (t : WithTop ℝ≥0) := le_of_tendsto' htend hno
            exact (not_le_of_gt htτ) hτle
          obtain ⟨n, hn⟩ := hex
          exact ⟨n, hAω, hn⟩
        · rintro ⟨n, hAω, htn⟩
          have hmono_n : τ' n ω ≤ τ ω := hmono.ge_of_tendsto htend n
          exact ⟨hAω, lt_of_lt_of_le htn hmono_n⟩
      have hmem : ∀ n, MeasurableSet[(hτ.isStoppingTime n).ambientSpace]
          (A ∩ {ω | (t : WithTop ℝ≥0) < τ' n ω}) := fun n => by
        refine ⟨?_, fun u => ?_⟩
        · have hAm : MeasurableSet[m] A := 𝓕.le t A hA
          have hτm : MeasurableSet[m] {ω | (t : WithTop ℝ≥0) < τ' n ω} := by
            have hle : MeasurableSet[m] {ω | τ' n ω ≤ (t : WithTop ℝ≥0)} :=
              𝓕.le t _ (hτ.isStoppingTime n t)
            have hset : {ω | (t : WithTop ℝ≥0) < τ' n ω} =
                {ω | τ' n ω ≤ (t : WithTop ℝ≥0)}ᶜ := by
              ext ω
              simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
            rw [hset]
            exact hle.compl
          exact hAm.inter hτm
        · by_cases htu : t ≤ u
          · have hAu : MeasurableSet[𝓕 u] A := 𝓕.mono htu A hA
            have hltmeas : MeasurableSet[𝓕 u] {ω | (t : WithTop ℝ≥0) < τ' n ω} := by
              have hle_t : MeasurableSet[𝓕 u] {ω | τ' n ω ≤ (t : WithTop ℝ≥0)} :=
                𝓕.mono htu _ (hτ.isStoppingTime n t)
              have hset : {ω | (t : WithTop ℝ≥0) < τ' n ω} =
                  {ω | τ' n ω ≤ (t : WithTop ℝ≥0)}ᶜ := by
                ext ω
                simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
              rw [hset]
              exact hle_t.compl
            have hule : MeasurableSet[𝓕 u] {ω | τ' n ω ≤ (u : WithTop ℝ≥0)} :=
              hτ.isStoppingTime n u
            exact (hAu.inter hltmeas).inter hule
          · have hempty : (A ∩ {ω | (t : WithTop ℝ≥0) < τ' n ω}) ∩
                {ω | τ' n ω ≤ (u : WithTop ℝ≥0)} = ∅ := by
              ext ω
              constructor
              · intro hω
                simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hω
                have hlt : (t : WithTop ℝ≥0) < τ' n ω := hω.1.2
                have hle : τ' n ω ≤ (u : WithTop ℝ≥0) := hω.2
                have hle' : (t : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) :=
                  le_trans (le_of_lt hlt) hle
                exact htu (WithTop.coe_le_coe.mp hle')
              · intro hω
                exact absurd hω (Set.notMem_empty ω)
            rw [hempty]
            exact @MeasurableSet.empty Ω (𝓕 u)
      have hUnion : MeasurableSet[⨆ n, (hτ.isStoppingTime n).ambientSpace]
          (⋃ n, A ∩ {ω | (t : WithTop ℝ≥0) < τ' n ω}) := by
        refine MeasurableSet.iUnion fun n => ?_
        have hle : (hτ.isStoppingTime n).ambientSpace ≤
            ⨆ k, (hτ.isStoppingTime k).ambientSpace :=
          le_iSup (fun k => (hτ.isStoppingTime k).ambientSpace) n
        exact hle _ (hmem n)
      have hnullH : ∀ B : Set Ω, P B = 0 →
          MeasurableSet[⨆ n, (hτ.isStoppingTime n).ambientSpace] B := by
        intro B hB
        have hle : (hτ.isStoppingTime 0).ambientSpace ≤
            ⨆ k, (hτ.isStoppingTime k).ambientSpace :=
          le_iSup (fun k => (hτ.isStoppingTime k).ambientSpace) 0
        exact hle _ (node_measurableSet_ambientSpace_of_null h𝓕 (hτ.isStoppingTime 0) hB)
      exact node_measurableSet_of_ae_iff_of_null hnullH hUnion h_ae

/-- [kallenberg2021], Lemma 10.1 (iv): the supremum `τ` of countably many predictable times is
predictable, and its strict past is generated by theirs. The family is nonempty, since
`𝓕_{0-} = 𝓕 0`. -/
theorem isPredictableTime_iSup {κ : Type*} [Countable κ] [Nonempty κ] (h𝓕 : 𝓕.IsCompleteFor P)
    {τ : κ → Ω → WithTop ℝ≥0} (hτ : ∀ n, IsPredictableTime 𝓕 P (τ n)) :
    IsPredictableTime 𝓕 P (fun ω ↦ ⨆ n, τ n ω) ∧
      ⨆ n, 𝓕.strictPast (τ n) = 𝓕.strictPast fun ω ↦ ⨆ n, τ n ω := by
  choose σ hσ using hτ
  obtain ⟨e, he⟩ := exists_surjective_nat κ
  let τsup : Ω → WithTop ℝ≥0 := fun ω => ⨆ k, τ k ω
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ω =>
    Finset.sup (Finset.range (n + 1)) (fun m => σ (e (Nat.unpair m).1) (Nat.unpair m).2 ω)
  have hτ_stop : ∀ k, IsStoppingTime 𝓕 (τ k) := fun k =>
    isStoppingTime_of_isPredictableTime h𝓕 ⟨σ k, hσ k⟩
  have hρ_stop : ∀ n, IsStoppingTime 𝓕 (ρ n) := by
    intro n t
    have hset : {ω | ρ n ω ≤ (t : WithTop ℝ≥0)} =
        ⋂ m ∈ Finset.range (n + 1),
          {ω | σ (e (Nat.unpair m).1) (Nat.unpair m).2 ω ≤ (t : WithTop ℝ≥0)} := by
      ext ω
      dsimp [ρ]
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact Finset.sup_le_iff
    rw [hset]
    exact Finset.measurableSet_biInter _ fun m _ =>
      (hσ (e (Nat.unpair m).1)).isStoppingTime (Nat.unpair m).2 t
  have hρ_mono_all : ∀ ω, Monotone fun n => ρ n ω := by
    intro ω n m hnm
    dsimp [ρ]
    refine Finset.sup_mono ?_
    exact Finset.range_mono (Nat.add_le_add_right hnm 1)
  have hmono_ae : ∀ᵐ ω ∂P, ∀ k, Monotone fun j => σ k j ω :=
    ae_all_iff.2 fun k => (hσ k).mono
  have htend_ae : ∀ᵐ ω ∂P, ∀ k, Tendsto (fun j => σ k j ω) atTop (𝓝 (τ k ω)) :=
    ae_all_iff.2 fun k => (hσ k).tendsto
  have hlt_ae : ∀ᵐ ω ∂P, ∀ k, 0 < τ k ω → ∀ j, σ k j ω < τ k ω :=
    ae_all_iff.2 fun k => (hσ k).lt
  have hρ_tend : ∀ᵐ ω ∂P, Tendsto (fun n => ρ n ω) atTop (𝓝 (τsup ω)) := by
    filter_upwards [hmono_ae, htend_ae] with ω hmono_ω htend_ω
    have hρ_le_sup : ∀ n, ρ n ω ≤ τsup ω := fun n => by
      dsimp [ρ, τsup]
      refine Finset.sup_le fun m _ => ?_
      have h1 : σ (e (Nat.unpair m).1) (Nat.unpair m).2 ω ≤
          τ (e (Nat.unpair m).1) ω :=
        (hmono_ω (e (Nat.unpair m).1)).ge_of_tendsto (htend_ω (e (Nat.unpair m).1))
          (Nat.unpair m).2
      have h2 : τ (e (Nat.unpair m).1) ω ≤ ⨆ k, τ k ω :=
        le_iSup (fun k => τ k ω) (e (Nat.unpair m).1)
      exact h1.trans h2
    rw [tendsto_order]
    constructor
    · intro a ha
      dsimp [τsup] at ha
      have hex : ∃ k, a < τ k ω := by
        by_contra hno
        push Not at hno
        have hsup_le : (⨆ k, τ k ω) ≤ a := iSup_le fun k => hno k
        exact (not_le_of_gt ha) hsup_le
      obtain ⟨k, hk⟩ := hex
      have hev : ∀ᶠ j in atTop, a < σ k j ω :=
        (tendsto_order.1 (htend_ω k)).1 a hk
      obtain ⟨j0, hj0⟩ := eventually_atTop.1 hev
      obtain ⟨i0, hi0⟩ := he k
      let m0 := Nat.pair i0 j0
      refine eventually_atTop.2 ⟨m0, fun n hn => ?_⟩
      have hm_mem : m0 ∈ Finset.range (n + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
      have hle : σ (e (Nat.unpair m0).1) (Nat.unpair m0).2 ω ≤ ρ n ω := by
        dsimp [ρ]
        exact Finset.le_sup (f := fun m =>
          σ (e (Nat.unpair m).1) (Nat.unpair m).2 ω) hm_mem
      have hterm : σ (e (Nat.unpair m0).1) (Nat.unpair m0).2 ω = σ k j0 ω := by
        simp [m0, Nat.unpair_pair, hi0]
      rw [hterm] at hle
      exact lt_of_lt_of_le (hj0 j0 le_rfl) hle
    · intro a ha
      refine eventually_atTop.2 ⟨0, fun n _ => ?_⟩
      exact lt_of_le_of_lt (hρ_le_sup n) ha
  have hρ_lt : ∀ᵐ ω ∂P, 0 < τsup ω → ∀ n, ρ n ω < τsup ω := by
    filter_upwards [hmono_ae, htend_ae, hlt_ae] with ω hmono_ω htend_ω hlt_ω hpos n
    dsimp [τsup] at hpos
    dsimp [ρ]
    refine (Finset.sup_lt_iff ?_).2 ?_
    · simpa [bot_eq_zero] using hpos
    · intro m _
      let k := e (Nat.unpair m).1
      let j := (Nat.unpair m).2
      by_cases hk0 : τ k ω = 0
      · have hle : σ k j ω ≤ τ k ω :=
          (hmono_ω k).ge_of_tendsto (htend_ω k) j
        rw [hk0] at hle
        have hzero : σ k j ω = 0 := le_antisymm hle zero_le
        rw [hzero]
        exact hpos
      · have hkpos : (0 : WithTop ℝ≥0) < τ k ω := lt_of_le_of_ne zero_le (Ne.symm hk0)
        have hlt1 : σ k j ω < τ k ω := hlt_ω k hkpos j
        have hle2 : τ k ω ≤ ⨆ k, τ k ω := le_iSup (fun k => τ k ω) k
        exact lt_of_lt_of_le hlt1 hle2
  have hann : IsAnnouncedBy 𝓕 P τsup ρ :=
    { isStoppingTime := hρ_stop
      mono := Filter.Eventually.of_forall hρ_mono_all
      tendsto := hρ_tend
      lt := hρ_lt }
  change IsPredictableTime 𝓕 P τsup ∧
    ⨆ k, 𝓕.strictPast (τ k) = 𝓕.strictPast τsup
  constructor
  · exact ⟨ρ, hann⟩
  · have hle1 : (⨆ k, 𝓕.strictPast (τ k)) ≤ 𝓕.strictPast τsup := by
      refine iSup_le fun k => ?_
      rw [← iSup_ambientSpace_eq_strictPast h𝓕 (hσ k)]
      refine iSup_le fun j => ?_
      obtain ⟨i0, hi0⟩ := he k
      let m0 := Nat.pair i0 j
      have hmem : m0 ∈ Finset.range (m0 + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_self m0)
      have hle_point : ∀ ω, σ k j ω ≤ ρ m0 ω := by
        intro ω
        have hle : σ (e (Nat.unpair m0).1) (Nat.unpair m0).2 ω ≤ ρ m0 ω := by
          dsimp [ρ]
          exact Finset.le_sup (f := fun m =>
            σ (e (Nat.unpair m).1) (Nat.unpair m).2 ω) hmem
        have hterm : σ (e (Nat.unpair m0).1) (Nat.unpair m0).2 ω = σ k j ω := by
          simp [m0, Nat.unpair_pair, hi0]
        rwa [hterm] at hle
      have hmono : ((hσ k).isStoppingTime j).ambientSpace ≤
          (hann.isStoppingTime m0).ambientSpace :=
        node_ambientSpace_mono ((hσ k).isStoppingTime j) (hann.isStoppingTime m0) hle_point
      rw [← iSup_ambientSpace_eq_strictPast h𝓕 hann]
      exact hmono.trans (le_iSup (fun n => (hann.isStoppingTime n).ambientSpace) m0)
    have hle2 : 𝓕.strictPast τsup ≤ (⨆ k, 𝓕.strictPast (τ k)) := by
      rw [← iSup_ambientSpace_eq_strictPast h𝓕 hann]
      refine iSup_le fun n => ?_
      intro A hA
      have hpiece : ∀ k, MeasurableSet[⨆ j, 𝓕.strictPast (τ j)]
          (A ∩ {ω | ρ n ω < τ k ω}) := fun k => by
        have h := (measurableSet_strictPast_inter_lt (hann.isStoppingTime n) (hτ_stop k)).1 A hA
        have hle : 𝓕.strictPast (τ k) ≤ ⨆ j, 𝓕.strictPast (τ j) :=
          le_iSup (fun j => 𝓕.strictPast (τ j)) k
        exact hle _ h
      have hzero0 : MeasurableSet[𝓕 0] (A ∩ {ω | ρ n ω = 0}) := by
        have h := hA.2 (0 : ℝ≥0)
        have hset : (A ∩ {ω | ρ n ω = 0}) =
            (A ∩ {ω | ρ n ω ≤ (0 : ℝ≥0)}) := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hAω, h0⟩
            exact ⟨hAω, le_of_eq h0⟩
          · rintro ⟨hAω, hle⟩
            exact ⟨hAω, le_antisymm hle zero_le⟩
        rw [hset]
        exact h
      have hzero : MeasurableSet[⨆ j, 𝓕.strictPast (τ j)] (A ∩ {ω | ρ n ω = 0}) := by
        let k0 : κ := Classical.arbitrary κ
        have hz : MeasurableSet[𝓕.strictPast (τ k0)] (A ∩ {ω | ρ n ω = 0}) :=
          node_filtration_zero_le_strictPast 𝓕 (τ k0) _ hzero0
        have hle : 𝓕.strictPast (τ k0) ≤ ⨆ j, 𝓕.strictPast (τ j) :=
          le_iSup (fun j => 𝓕.strictPast (τ j)) k0
        exact hle _ hz
      have hB : MeasurableSet[⨆ j, 𝓕.strictPast (τ j)]
          ((A ∩ {ω | ρ n ω = 0}) ∪ ⋃ k, (A ∩ {ω | ρ n ω < τ k ω})) :=
        hzero.union (MeasurableSet.iUnion hpiece)
      refine node_measurableSet_of_ae_iff_of_null (P := P)
        (C := ⨆ j, 𝓕.strictPast (τ j)) ?_ hB ?_
      · intro B hB
        let k0 : κ := Classical.arbitrary κ
        have hle : 𝓕.strictPast (τ k0) ≤ ⨆ j, 𝓕.strictPast (τ j) :=
          le_iSup (fun j => 𝓕.strictPast (τ j)) k0
        exact hle _ (node_measurableSet_strictPast_of_null h𝓕 (τ k0) hB)
      · filter_upwards [hmono_ae, htend_ae, hlt_ae] with ω hmono_ω htend_ω hlt_ω
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion]
        constructor
        · intro hAω
          by_cases h0 : ρ n ω = 0
          · exact Or.inl ⟨hAω, h0⟩
          · have hpos : (0 : WithTop ℝ≥0) < ρ n ω :=
              lt_of_le_of_ne zero_le (Ne.symm h0)
            let F := Finset.range (n + 1)
            have hFne : F.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
            obtain ⟨m, hm_mem, hm_eq⟩ := Finset.exists_mem_eq_sup F hFne
              (fun m => σ (e (Nat.unpair m).1) (Nat.unpair m).2 ω)
            have hm_eq' : ρ n ω = σ (e (Nat.unpair m).1) (Nat.unpair m).2 ω := by
              simpa [ρ, F] using hm_eq
            let k := e (Nat.unpair m).1
            let j := (Nat.unpair m).2
            have hterm_pos : (0 : WithTop ℝ≥0) < σ k j ω := by
              rw [← hm_eq']
              exact hpos
            have hterm_le : σ k j ω ≤ τ k ω :=
              (hmono_ω k).ge_of_tendsto (htend_ω k) j
            have hkpos : (0 : WithTop ℝ≥0) < τ k ω := lt_of_lt_of_le hterm_pos hterm_le
            have hltterm : σ k j ω < τ k ω := hlt_ω k hkpos j
            refine Or.inr ⟨k, hAω, ?_⟩
            rw [hm_eq']
            exact hltterm
        · rintro (⟨hAω, _⟩ | ⟨k, hAω, _⟩) <;> exact hAω
    exact le_antisymm hle1 hle2

/-- [kallenberg2021], Lemma 10.1 (v): the minimum of two predictable times is predictable, and its
strict past is contained in both of theirs. -/
theorem isPredictableTime_min (h𝓕 : 𝓕.IsCompleteFor P) (hσ : IsPredictableTime 𝓕 P σ)
    (hτ : IsPredictableTime 𝓕 P τ) :
    IsPredictableTime 𝓕 P (fun ω ↦ min (σ ω) (τ ω)) ∧
      𝓕.strictPast (fun ω ↦ min (σ ω) (τ ω)) ≤ 𝓕.strictPast σ ⊓ 𝓕.strictPast τ := by
  obtain ⟨σ', hσ'⟩ := hσ
  obtain ⟨τ', hτ'⟩ := hτ
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ω => min (σ' n ω) (τ' n ω)
  have hρ_stop : ∀ n, IsStoppingTime 𝓕 (ρ n) := fun n =>
    (hσ'.isStoppingTime n).min (hτ'.isStoppingTime n)
  have hρ_mono : ∀ᵐ ω ∂P, Monotone fun n => ρ n ω := by
    filter_upwards [hσ'.mono, hτ'.mono] with ω hσm hτm n m hnm
    exact min_le_min (hσm hnm) (hτm hnm)
  have hρ_tend : ∀ᵐ ω ∂P, Tendsto (fun n => ρ n ω) atTop (𝓝 (min (σ ω) (τ ω))) := by
    filter_upwards [hσ'.tendsto, hτ'.tendsto] with ω hσt hτt
    simpa [ρ] using hσt.min hτt
  have hρ_lt : ∀ᵐ ω ∂P, 0 < min (σ ω) (τ ω) → ∀ n, ρ n ω < min (σ ω) (τ ω) := by
    filter_upwards [hσ'.lt, hτ'.lt] with ω hσlt hτlt hpos n
    have hσpos : (0 : WithTop ℝ≥0) < σ ω := lt_of_lt_of_le hpos (min_le_left _ _)
    have hτpos : (0 : WithTop ℝ≥0) < τ ω := lt_of_lt_of_le hpos (min_le_right _ _)
    have h1 : σ' n ω < σ ω := hσlt hσpos n
    have h2 : τ' n ω < τ ω := hτlt hτpos n
    dsimp [ρ]
    rcases le_total (σ ω) (τ ω) with hστ | hτσ
    · have hmin : min (σ ω) (τ ω) = σ ω := min_eq_left hστ
      rw [hmin]
      exact lt_of_le_of_lt (min_le_left _ _) h1
    · have hmin : min (σ ω) (τ ω) = τ ω := min_eq_right hτσ
      rw [hmin]
      exact lt_of_le_of_lt (min_le_right _ _) h2
  have hann : IsAnnouncedBy 𝓕 P (fun ω => min (σ ω) (τ ω)) ρ :=
    { isStoppingTime := hρ_stop
      mono := hρ_mono
      tendsto := hρ_tend
      lt := hρ_lt }
  constructor
  · exact ⟨ρ, hann⟩
  · have hEqMin := iSup_ambientSpace_eq_strictPast h𝓕 hann
    have hEqσ := iSup_ambientSpace_eq_strictPast h𝓕 hσ'
    have hEqτ := iSup_ambientSpace_eq_strictPast h𝓕 hτ'
    refine le_inf ?_ ?_
    · rw [← hEqMin]
      refine iSup_le fun n => ?_
      rw [← hEqσ]
      exact (node_ambientSpace_mono (hann.isStoppingTime n) (hσ'.isStoppingTime n)
        (fun ω => min_le_left _ _)).trans
        (le_iSup (fun n => (hσ'.isStoppingTime n).ambientSpace) n)
    · rw [← hEqMin]
      refine iSup_le fun n => ?_
      rw [← hEqτ]
      exact (node_ambientSpace_mono (hann.isStoppingTime n) (hτ'.isStoppingTime n)
        (fun ω => min_le_right _ _)).trans
        (le_iSup (fun n => (hτ'.isStoppingTime n).ambientSpace) n)

end StrictPast

end Kallenberg.Internal.Compensator
