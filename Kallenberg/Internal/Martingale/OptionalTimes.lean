/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Martingale.Base

/-! # Auxiliary results ([kallenberg2021], 9.1–9.5)

Lemmas for the proofs of the statements of `Kallenberg.Martingale.OptionalTimes`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Martingale

/-! ### 9.1: optional times -/

section OptionalTimes

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [LinearOrder ι] {𝓕 : Filtration ι m}
  {σ τ : Ω → WithTop ι}

/-- Mathlib's σ-field at an optional time is contained in the book's. -/
theorem measurableSpace_le_ambientSpace (hτ : IsStoppingTime 𝓕 τ) :
    hτ.measurableSpace ≤ hτ.ambientSpace :=
  fun A hA ↦ ⟨hτ.measurableSpace_le A hA, hA.2⟩

/-- The book's σ-field at an optional time is non-decreasing in the time. -/
theorem ambientSpace_mono (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ)
    (h : ∀ ω, σ ω ≤ τ ω) : hσ.ambientSpace ≤ hτ.ambientSpace := by
  refine fun A hA ↦ ⟨hA.1, fun t ↦ ?_⟩
  have h' : A ∩ {ω | τ ω ≤ t} = A ∩ {ω | σ ω ≤ t} ∩ {ω | τ ω ≤ t} := by
    ext ω
    exact ⟨fun hω ↦ ⟨⟨hω.1, (h ω).trans hω.2⟩, hω.2⟩, fun hω ↦ ⟨hω.1.1, hω.2⟩⟩
  rw [h']
  exact (hA.2 t).inter (hτ t)

/-- [kallenberg2021], Lemma 9.1 (i): the maximum and the minimum of two optional times are optional.
-/
theorem isStoppingTime_max_and_min (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) :
    IsStoppingTime 𝓕 (fun ω ↦ max (σ ω) (τ ω)) ∧ IsStoppingTime 𝓕 (fun ω ↦ min (σ ω) (τ ω)) :=
  ⟨hσ.max hτ, hσ.min hτ⟩

/-- [kallenberg2021], Lemma 9.1 (ii), the inclusion: `A ∩ {σ ≤ τ} ∈ 𝓕_{σ ∧ τ}` for `A ∈ 𝓕_σ`. -/
theorem measurableSet_ambientSpace_min_inter_le [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) {A : Set Ω}
    (hA : MeasurableSet[hσ.ambientSpace] A) :
    MeasurableSet[(hσ.min hτ).ambientSpace] (A ∩ {ω | σ ω ≤ τ ω}) := by
  refine ⟨hA.1.inter (measurableSet_le hσ.measurable' hτ.measurable'), fun t ↦ ?_⟩
  have h : A ∩ {ω | σ ω ≤ τ ω} ∩ {ω | min (σ ω) (τ ω) ≤ t} =
      A ∩ {ω | σ ω ≤ t} ∩ ({ω | σ ω ≤ τ ω} ∩ {ω | σ ω ≤ t}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [min_eq_left h2] at h3
      exact ⟨⟨h1, h3⟩, h2, h3⟩
    · rintro ⟨⟨h1, h3⟩, h2, -⟩
      exact ⟨⟨h1, h2⟩, (min_le_left _ _).trans h3⟩
  rw [h]
  exact (hA.2 t).inter ((hσ.measurableSet_le_stopping_time hτ).2 t)

/-- [kallenberg2021], Lemma 9.1 (ii), the equality: `𝓕_{σ ∧ τ} = 𝓕_σ ∩ 𝓕_τ`. -/
theorem ambientSpace_min (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) :
    (hσ.min hτ).ambientSpace = hσ.ambientSpace ⊓ hτ.ambientSpace := by
  refine le_antisymm (le_inf (ambientSpace_mono _ hσ fun _ ↦ min_le_left _ _)
    (ambientSpace_mono _ hτ fun _ ↦ min_le_right _ _)) fun A hA ↦ ?_
  obtain ⟨h1, h2⟩ := MeasurableSpace.measurableSet_inf.1 hA
  refine ⟨h1.1, fun t ↦ ?_⟩
  have h : A ∩ {ω | min (σ ω) (τ ω) ≤ t} = A ∩ {ω | σ ω ≤ t} ∪ A ∩ {ω | τ ω ≤ t} := by
    rw [← Set.inter_union_distrib_left]
    ext ω
    simp
  rw [h]
  exact (h1.2 t).union (h2.2 t)

/-- [kallenberg2021], Lemma 9.1 (iii): `𝓕_σ ⊆ 𝓕_τ` on `{σ ≤ τ}`. The event belongs to both σ-fields,
and the trace on it of an event of `𝓕_σ` belongs to `𝓕_τ`. -/
theorem measurableSet_ambientSpace_inter_le [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[hσ.ambientSpace] {ω | σ ω ≤ τ ω} ∧
      MeasurableSet[hτ.ambientSpace] {ω | σ ω ≤ τ ω} ∧
      ∀ A, MeasurableSet[hσ.ambientSpace] A →
        MeasurableSet[hτ.ambientSpace] (A ∩ {ω | σ ω ≤ τ ω}) := by
  have h : MeasurableSet[(hσ.min hτ).ambientSpace] {ω | σ ω ≤ τ ω} := by
    simpa only [Set.univ_inter] using measurableSet_ambientSpace_min_inter_le hσ hτ
      (@MeasurableSet.univ _ hσ.ambientSpace)
  exact ⟨ambientSpace_mono _ hσ (fun _ ↦ min_le_left _ _) _ h,
    ambientSpace_mono _ hτ (fun _ ↦ min_le_right _ _) _ h,
    fun A hA ↦ ambientSpace_mono _ hτ (fun _ ↦ min_le_right _ _) _
      (measurableSet_ambientSpace_min_inter_le hσ hτ hA)⟩

/-- [kallenberg2021], Lemma 9.1 (iv): an optional time `τ` is `𝓕_τ`-measurable. -/
theorem measurable_ambientSpace [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    (hτ : IsStoppingTime 𝓕 τ) : Measurable[hτ.ambientSpace] τ :=
  hτ.measurable.mono (measurableSpace_le_ambientSpace hτ) le_rfl

/-- [kallenberg2021], Lemma 9.1 (v), for `t` in the index set: the constant time `t` is optional,
with σ-field `𝓕 t`. -/
theorem ambientSpace_const (𝓕 : Filtration ι m) (t : ι) :
    ∃ h : IsStoppingTime 𝓕 (fun _ ↦ (t : WithTop ι)), h.ambientSpace = 𝓕 t := by
  refine ⟨isStoppingTime_const 𝓕 t, le_antisymm (fun A hA ↦ ?_) ?_⟩
  · simpa using hA.2 t
  · exact (IsStoppingTime.measurableSpace_const 𝓕 t).symm.le.trans
      (measurableSpace_le_ambientSpace _)

/-- [kallenberg2021], Lemma 9.1 (v), at the endpoint added to the index set: the constant time `⊤`
is optional, and its σ-field is the ambient one, which can be larger than `⨆ t, 𝓕 t`. -/
theorem ambientSpace_top (𝓕 : Filtration ι m) :
    ∃ h : IsStoppingTime 𝓕 (fun _ ↦ (⊤ : WithTop ι)), h.ambientSpace = m := by
  refine ⟨fun t ↦ by simp, le_antisymm (fun A hA ↦ hA.1) fun A hA ↦ ⟨hA, fun t ↦ by simp⟩⟩

/-- Mathlib's σ-field at an optional time is made of the events of the book's σ-field that belong to
the generated terminal σ-field `⨆ t, 𝓕 t`. -/
theorem measurableSpace_eq_ambientSpace_inf (hτ : IsStoppingTime 𝓕 τ) :
    hτ.measurableSpace = hτ.ambientSpace ⊓ ⨆ t, 𝓕 t := by
  refine le_antisymm (le_inf (measurableSpace_le_ambientSpace hτ) hτ.measurableSpace_le')
    fun A hA ↦ ?_
  obtain ⟨h1, h2⟩ := MeasurableSpace.measurableSet_inf.1 hA
  exact ⟨h2, h1.2⟩

/-- The book's and Mathlib's σ-fields at an optional time have the same trace on `{τ < ⊤}`, and the
trace of the book's on `{τ = ⊤}` is that of the ambient σ-field. -/
theorem measurableSet_ambientSpace_iff [(atTop : Filter ι).IsCountablyGenerated]
    (hτ : IsStoppingTime 𝓕 τ) (A : Set Ω) :
    MeasurableSet[hτ.ambientSpace] A ↔
      MeasurableSet[hτ.measurableSpace] (A ∩ {ω | τ ω < ⊤}) ∧
        MeasurableSet[m] (A ∩ {ω | τ ω = ⊤}) := by
  have hcut (t : ι) : A ∩ {ω | τ ω < ⊤} ∩ {ω | τ ω ≤ t} = A ∩ {ω | τ ω ≤ t} := by
    ext ω
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, lt_of_le_of_lt h.2 (WithTop.coe_lt_top t)⟩, h.2⟩⟩
  constructor
  · intro hA
    have h1 : MeasurableSet[⨆ t, 𝓕 t] (A ∩ {ω | τ ω < ⊤}) := by
      rcases isEmpty_or_nonempty ι with hι | hι
      · have h : A ∩ {ω | τ ω < ⊤} = ∅ := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_and]
          intro _ h
          exact hι.elim ((τ ω).untop h.ne)
        rw [h]
        exact @MeasurableSet.empty _ (⨆ t, 𝓕 t)
      · obtain ⟨u, hu⟩ := exists_seq_tendsto (atTop : Filter ι)
        have h : A ∩ {ω | τ ω < ⊤} = ⋃ n, A ∩ {ω | τ ω ≤ u n} := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
          constructor
          · rintro ⟨h1, h2⟩
            obtain ⟨n, hn⟩ := (hu.eventually_ge_atTop ((τ ω).untop h2.ne)).exists
            exact ⟨n, h1, (WithTop.untop_le_iff h2.ne).1 hn⟩
          · rintro ⟨n, h1, h2⟩
            exact ⟨h1, lt_of_le_of_lt h2 (WithTop.coe_lt_top _)⟩
        rw [h]
        exact MeasurableSet.iUnion fun n ↦ le_iSup (fun t ↦ (𝓕 t : MeasurableSpace Ω)) (u n) _
          (hA.2 (u n))
    refine ⟨⟨h1, fun t ↦ ?_⟩, ?_⟩
    · rw [hcut]
      exact hA.2 t
    · have h : A ∩ {ω | τ ω = ⊤} = A \ (A ∩ {ω | τ ω < ⊤}) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff, lt_top_iff_ne_top]
        tauto
      rw [h]
      exact hA.1.diff (iSup_le 𝓕.le _ h1)
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun t ↦ ?_⟩
    · have h : A = A ∩ {ω | τ ω < ⊤} ∪ A ∩ {ω | τ ω = ⊤} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, lt_top_iff_ne_top]
        tauto
      rw [h]
      exact (hτ.measurableSpace_le _ h1).union h2
    · rw [← hcut]
      exact h1.2 t

/-- The book's and Mathlib's σ-fields agree at an optional time with values in the index set. -/
theorem ambientSpace_eq_measurableSpace_of_lt_top [(atTop : Filter ι).IsCountablyGenerated]
    (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ ω, τ ω < ⊤) :
    hτ.ambientSpace = hτ.measurableSpace := by
  refine le_antisymm (fun A hA ↦ ?_) (measurableSpace_le_ambientSpace hτ)
  have h := ((measurableSet_ambientSpace_iff hτ A).1 hA).1
  have h' : {ω | τ ω < ⊤} = Set.univ := Set.eq_univ_of_forall hfin
  rwa [h', Set.inter_univ] at h

end OptionalTimes

/-! ### 9.2 to 9.4: weakly optional times -/

section WeaklyOptional

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- The eventwise content of [kallenberg2021], Lemma 9.2: for any event `A` and any time `τ`, the
conditions `A ∩ {τ ≤ t} ∈ 𝓕⁺ t` for all `t` and `A ∩ {τ < t} ∈ 𝓕 t` for all `t > 0` agree. -/
theorem forall_measurableSet_rightCont_iff (𝓕 : Filtration ℝ≥0 m) (τ : Ω → WithTop ℝ≥0)
    (A : Set Ω) :
    (∀ t : ℝ≥0, MeasurableSet[𝓕.rightCont t] (A ∩ {ω | τ ω ≤ t})) ↔
      ∀ t : ℝ≥0, 0 < t → MeasurableSet[𝓕 t] (A ∩ {ω | τ ω < t}) := by
  constructor
  · intro hA t _
    have h : A ∩ {ω | τ ω < t} =
        ⋃ q : {q : ℚ // Real.toNNReal q < t}, A ∩ {ω | τ ω ≤ (Real.toNNReal q.1 : ℝ≥0)} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h2.ne_top
        rw [← hr] at h2 ⊢
        obtain ⟨q, -, hq1, hq2⟩ := (NNReal.lt_iff_exists_rat_btwn r t).1 (WithTop.coe_lt_coe.1 h2)
        exact ⟨⟨q, hq2⟩, h1, WithTop.coe_le_coe.2 hq1.le⟩
      · rintro ⟨q, h1, h2⟩
        exact ⟨h1, h2.trans_lt (WithTop.coe_lt_coe.2 q.2)⟩
    rw [h]
    refine MeasurableSet.iUnion fun q ↦ ?_
    have h' : 𝓕.rightCont (Real.toNNReal q.1) ≤ 𝓕 t := by
      rw [Filtration.rightCont_eq]
      exact iInf₂_le t q.2
    exact h' _ (hA _)
  · intro hA t
    rw [Filtration.rightCont_eq]
    simp only [MeasurableSpace.measurableSet_iInf]
    intro j hj
    have h : A ∩ {ω | τ ω ≤ t} =
        ⋂ q : {q : ℚ // t < Real.toNNReal q ∧ Real.toNNReal q < j},
          A ∩ {ω | τ ω < (Real.toNNReal q.1 : ℝ≥0)} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun h q ↦ ⟨h.1, h.2.trans_lt (WithTop.coe_lt_coe.2 q.2.1)⟩, fun h ↦ ?_⟩
      obtain ⟨q₀, -, hq₀, hq₀'⟩ := (NNReal.lt_iff_exists_rat_btwn t j).1 hj
      refine ⟨(h ⟨q₀, hq₀, hq₀'⟩).1, ?_⟩
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (h ⟨q₀, hq₀, hq₀'⟩).2.ne_top
      rw [← hr] at h ⊢
      refine WithTop.coe_le_coe.2 (le_of_not_gt fun hc ↦ ?_)
      obtain ⟨q, -, hq1, hq2⟩ := (NNReal.lt_iff_exists_rat_btwn t (min r j)).1 (lt_min hc hj)
      exact absurd (WithTop.coe_lt_coe.1 (h ⟨q, hq1, hq2.trans_le (min_le_right _ _)⟩).2)
        (hq2.trans_le (min_le_left _ _)).le.not_gt
    rw [h]
    exact MeasurableSet.iInter fun q ↦
      𝓕.mono q.2.2.le _ (hA _ (zero_le.trans_lt q.2.1))

/-- [kallenberg2021], Lemma 9.2, first assertion: weak `𝓕`-optionality is `𝓕⁺`-optionality. -/
theorem isWeaklyOptional_iff {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0} :
    IsWeaklyOptional 𝓕 τ ↔ IsStoppingTime 𝓕.rightCont τ := by
  have h := forall_measurableSet_rightCont_iff 𝓕 τ Set.univ
  simp only [Set.univ_inter] at h
  exact h.symm

/-- [kallenberg2021], Lemma 9.2, formula (1): `𝓕_{τ+}`, the σ-field of `𝓕⁺` at `τ`, and the events
`A` with `A ∩ {τ < t} ∈ 𝓕 t` for all `t > 0` are the same σ-field. -/
theorem rightSpace_eq {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0} (hτ : IsWeaklyOptional 𝓕 τ) :
    hτ.rightSpace = (isWeaklyOptional_iff.1 hτ).ambientSpace ∧
      ∀ A, MeasurableSet[(isWeaklyOptional_iff.1 hτ).ambientSpace] A ↔
        MeasurableSet[m] A ∧ ∀ t : ℝ≥0, 0 < t → MeasurableSet[𝓕 t] (A ∩ {ω | τ ω < t}) := by
  have key (A : Set Ω) : MeasurableSet[(isWeaklyOptional_iff.1 hτ).ambientSpace] A ↔
      MeasurableSet[m] A ∧ ∀ t : ℝ≥0, 0 < t → MeasurableSet[𝓕 t] (A ∩ {ω | τ ω < t}) :=
    and_congr_right fun _ ↦ forall_measurableSet_rightCont_iff 𝓕 τ A
  refine ⟨le_antisymm (fun A hA ↦ (key A).2 ?_) (le_iInf₂ fun h hh A hA ↦ ⟨hA.1, fun t ↦ ?_⟩), key⟩
  · simp only [MeasurableSpace.measurableSet_iInf] at hA
    refine ⟨(hA 1 one_pos).1, fun t _ ↦ ?_⟩
    have h : A ∩ {ω | τ ω < t} = ⋃ q : {q : ℚ // 0 < Real.toNNReal q},
        A ∩ {ω | τ ω + (Real.toNNReal q.1 : ℝ≥0) ≤ t} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h2.ne_top
        rw [← hr] at h2 ⊢
        obtain ⟨δ, hδ⟩ := exists_add_of_le (WithTop.coe_lt_coe.1 h2).le
        have hδ0 : 0 < δ := pos_of_lt_add_right (hδ ▸ WithTop.coe_lt_coe.1 h2)
        obtain ⟨q, -, hq1, hq2⟩ := (NNReal.lt_iff_exists_rat_btwn 0 δ).1 hδ0
        refine ⟨⟨q, hq1⟩, h1, ?_⟩
        rw [← WithTop.coe_add, WithTop.coe_le_coe, hδ]
        gcongr
      · rintro ⟨q, h1, h2⟩
        refine ⟨h1, ?_⟩
        have h3 : τ ω ≠ ⊤ := by
          rintro h3
          rw [h3, WithTop.top_add] at h2
          exact WithTop.not_top_le_coe _ h2
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h3
        rw [← hr] at h2 ⊢
        rw [← WithTop.coe_add, WithTop.coe_le_coe] at h2
        exact WithTop.coe_lt_coe.2 ((lt_add_of_pos_right r q.2).trans_le h2)
    rw [h]
    exact MeasurableSet.iUnion fun q ↦ (hA _ q.2).2 t
  · rcases lt_or_ge t h with hth | hth
    · have h' : A ∩ {ω | τ ω + (h : WithTop ℝ≥0) ≤ t} = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and, not_le]
        exact fun _ ↦ (WithTop.coe_lt_coe.2 hth).trans_le le_add_self
      rw [h']
      exact @MeasurableSet.empty _ (𝓕 t)
    · obtain ⟨s, rfl⟩ := exists_add_of_le hth
      have h' : A ∩ {ω | τ ω + (h : WithTop ℝ≥0) ≤ ((h + s : ℝ≥0) : WithTop ℝ≥0)} =
          A ∩ {ω | τ ω ≤ s} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_right_iff]
        intro _
        cases τ ω with
        | top =>
          rw [WithTop.top_add]
          exact iff_of_false (WithTop.not_top_le_coe _) (WithTop.not_top_le_coe _)
        | coe r =>
          norm_cast
          rw [add_comm h s]
          exact add_le_add_iff_right h
      have h1 : 𝓕.rightCont s ≤ 𝓕 (h + s) := by
        rw [Filtration.rightCont_eq]
        exact iInf₂_le (h + s) (lt_add_of_pos_left s hh)
      rw [h']
      exact h1 _ (hA.2 s)

/-- [kallenberg2021], Lemma 9.3 (i): the supremum of countably many optional times is optional. The
index sets `ℝ≥0` and `ℕ` are covered. -/
theorem isStoppingTime_iSup {ι κ : Type*} [ConditionallyCompleteLinearOrderBot ι] [Countable κ]
    {𝓕 : Filtration ι m} {τ : κ → Ω → WithTop ι} (hτ : ∀ n, IsStoppingTime 𝓕 (τ n)) :
    IsStoppingTime 𝓕 fun ω ↦ ⨆ n, τ n ω := by
  intro t
  have h : {ω | ⨆ n, τ n ω ≤ t} = ⋂ n, {ω | τ n ω ≤ t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, iSup_le_iff]
  rw [h]
  exact MeasurableSet.iInter fun n ↦ hτ n t

/-- [kallenberg2021], Lemma 9.3 (ii), on `ℝ≥0`: the infimum `σ` of countably many weakly optional
times is weakly optional, and its σ-field for `𝓕⁺` is the intersection of theirs. -/
theorem isWeaklyOptional_iInf {κ : Type*} [Countable κ] [Nonempty κ] {𝓕 : Filtration ℝ≥0 m}
    {τ : κ → Ω → WithTop ℝ≥0} (hτ : ∀ n, IsWeaklyOptional 𝓕 (τ n)) :
    ∃ hσ : IsWeaklyOptional 𝓕 (fun ω ↦ ⨅ n, τ n ω),
      (isWeaklyOptional_iff.1 hσ).ambientSpace =
        ⨅ n, (isWeaklyOptional_iff.1 (hτ n)).ambientSpace := by
  have h (t : ℝ≥0) : {ω | ⨅ n, τ n ω < t} = ⋃ n, {ω | τ n ω < t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, iInf_lt_iff]
  have hσ : IsWeaklyOptional 𝓕 (fun ω ↦ ⨅ n, τ n ω) := by
    intro t ht
    rw [h]
    exact MeasurableSet.iUnion fun n ↦ hτ n t ht
  refine ⟨hσ, le_antisymm (le_iInf fun n ↦ ambientSpace_mono _ _ fun ω ↦ iInf_le _ n)
    fun A hA ↦ ((rightSpace_eq hσ).2 A).2 ?_⟩
  have hA' n := ((rightSpace_eq (hτ n)).2 A).1 (MeasurableSpace.measurableSet_iInf.1 hA n)
  refine ⟨(hA' (Classical.arbitrary κ)).1, fun t ht ↦ ?_⟩
  rw [h, Set.inter_iUnion]
  exact MeasurableSet.iUnion fun n ↦ (hA' n).2 t ht

/-- [kallenberg2021], Lemma 9.3 (ii), on `ℕ`, where the book takes `𝓕⁺ = 𝓕` and does not distinguish
weakly optional from optional times. -/
theorem isStoppingTime_iInf_nat {κ : Type*} [Countable κ] [Nonempty κ] {𝓕 : Filtration ℕ m}
    {τ : κ → Ω → WithTop ℕ} (hτ : ∀ n, IsStoppingTime 𝓕 (τ n)) :
    ∃ hσ : IsStoppingTime 𝓕 (fun ω ↦ ⨅ n, τ n ω),
      hσ.ambientSpace = ⨅ n, (hτ n).ambientSpace := by
  have h (t : ℕ) : {ω | ⨅ n, τ n ω ≤ WithTop.some t} = ⋃ n, {ω | τ n ω ≤ WithTop.some t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ (iInf_le _ n).trans hn⟩
    obtain ⟨n, hn⟩ := ciInf_mem fun n ↦ τ n ω
    exact ⟨n, hn.trans_le h⟩
  have hσ : IsStoppingTime 𝓕 (fun ω ↦ ⨅ n, τ n ω) := by
    intro t
    beta_reduce
    rw [h]
    exact MeasurableSet.iUnion fun n ↦ hτ n t
  refine ⟨hσ, le_antisymm (le_iInf fun n ↦ ambientSpace_mono _ _ fun ω ↦ iInf_le _ n)
    fun A hA ↦ ?_⟩
  have hA' n := MeasurableSpace.measurableSet_iInf.1 hA n
  refine ⟨(hA' (Classical.arbitrary κ)).1, fun t ↦ ?_⟩
  beta_reduce
  rw [h, Set.inter_iUnion]
  exact MeasurableSet.iUnion fun n ↦ (hA' n).2 t

/-- The strict upper dyadic rounding of `r` at level `n` is at most `t` iff `r` is less than the
largest dyadic number of level `n` that is at most `t`. -/
private theorem dyadic_le_iff (n : ℕ) (r t : ℝ≥0) :
    ((⌊2 ^ n * r⌋₊ + 1 : ℕ) : ℝ≥0) / 2 ^ n ≤ t ↔ r < (⌊2 ^ n * t⌋₊ : ℝ≥0) / 2 ^ n := by
  have h2 : (0 : ℝ≥0) < 2 ^ n := by positivity
  rw [div_le_iff₀ h2, lt_div_iff₀ h2, mul_comm t, mul_comm r, ← Nat.le_floor_iff zero_le,
    ← Nat.floor_lt zero_le, Nat.succ_le_iff]

/-- The strict upper dyadic roundings of `r` are non-increasing in the level. -/
private theorem dyadic_antitone (r : ℝ≥0) :
    Antitone fun n : ℕ ↦ ((⌊2 ^ n * r⌋₊ + 1 : ℕ) : ℝ≥0) / 2 ^ n := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have h2 : (0 : ℝ≥0) < 2 ^ n := by positivity
  have h1 : ⌊2 ^ (n + 1) * r⌋₊ + 1 ≤ 2 * (⌊2 ^ n * r⌋₊ + 1) := by
    rw [Nat.succ_le_iff, Nat.floor_lt zero_le]
    have h3 := Nat.lt_floor_add_one (2 ^ n * r)
    push_cast
    calc (2 : ℝ≥0) ^ (n + 1) * r = 2 * (2 ^ n * r) := by ring
      _ < 2 * (⌊2 ^ n * r⌋₊ + 1) := by gcongr
  rw [div_le_div_iff₀ (by positivity) h2]
  calc ((⌊2 ^ (n + 1) * r⌋₊ + 1 : ℕ) : ℝ≥0) * 2 ^ n
      ≤ ((2 * (⌊2 ^ n * r⌋₊ + 1) : ℕ) : ℝ≥0) * 2 ^ n := by gcongr
    _ = ((⌊2 ^ n * r⌋₊ + 1 : ℕ) : ℝ≥0) * 2 ^ (n + 1) := by push_cast; ring

/-- The strict upper dyadic roundings of `r` converge to `r`. -/
private theorem dyadic_tendsto (r : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ((⌊2 ^ n * r⌋₊ + 1 : ℕ) : ℝ≥0) / 2 ^ n) atTop (𝓝 r) := by
  have h1 : Tendsto (fun n : ℕ ↦ r + (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 r) := by
    simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (zero_le (a := (1 / 2 : ℝ≥0))) (by
        rw [← NNReal.coe_lt_coe]; norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n ↦ ?_) fun n ↦ ?_
  · have h2 : (0 : ℝ≥0) < 2 ^ n := by positivity
    simp only
    rw [le_div_iff₀ h2, mul_comm]
    push_cast
    exact (Nat.lt_floor_add_one _).le
  · have h2 : (0 : ℝ≥0) < 2 ^ n := by positivity
    simp only
    rw [div_le_iff₀ h2, add_mul, ← mul_pow, mul_comm r]
    push_cast
    have h3 : (1 / 2 * 2 : ℝ≥0) = 1 := by simp
    rw [h3, one_pow]
    gcongr
    exact Nat.floor_le zero_le

/-- [kallenberg2021], Lemma 9.4: a weakly optional time is the limit, for every `ω`, of a
non-increasing sequence of optional times with countably many values. -/
theorem exists_isStoppingTime_antitone {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsWeaklyOptional 𝓕 τ) :
    ∃ σ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime 𝓕 (σ n)) ∧ (∀ n, (Set.range (σ n)).Countable) ∧
      ∀ ω, Antitone (fun n ↦ σ n ω) ∧ Tendsto (fun n ↦ σ n ω) atTop (𝓝 (τ ω)) := by
  refine ⟨fun n ω ↦ (τ ω).map fun r ↦ ((⌊2 ^ n * r⌋₊ + 1 : ℕ) : ℝ≥0) / 2 ^ n,
    fun n t ↦ ?_, fun n ↦ ?_, fun ω ↦ ?_⟩
  · have h : {ω | (τ ω).map (fun r ↦ ((⌊2 ^ n * r⌋₊ + 1 : ℕ) : ℝ≥0) / 2 ^ n) ≤ t} =
        {ω | τ ω < (((⌊2 ^ n * t⌋₊ : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      cases τ ω with
      | top => exact iff_of_false (WithTop.not_top_le_coe _) not_top_lt
      | coe r =>
        rw [WithTop.map_coe, WithTop.coe_le_coe, WithTop.coe_lt_coe]
        exact dyadic_le_iff n r t
    rw [h]
    rcases eq_or_ne ((⌊2 ^ n * t⌋₊ : ℝ≥0) / 2 ^ n) 0 with h0 | h0
    · rw [h0]
      have h' : {ω | τ ω < ((0 : ℝ≥0) : WithTop ℝ≥0)} = ∅ := by
        ext ω
        simp
      rw [h']
      exact @MeasurableSet.empty _ (𝓕 t)
    · refine 𝓕.mono ?_ _ (hτ _ (pos_iff_ne_zero.2 h0))
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact Nat.floor_le zero_le
  · refine ((Set.countable_range fun k : ℕ ↦
      (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0)).insert ⊤).mono ?_
    rintro _ ⟨ω, rfl⟩
    simp only
    cases τ ω with
    | top => exact Or.inl rfl
    | coe r => exact Or.inr ⟨⌊2 ^ n * r⌋₊ + 1, rfl⟩
  · beta_reduce
    cases τ ω with
    | top => exact ⟨fun _ _ _ ↦ le_rfl, tendsto_const_nhds⟩
    | coe r =>
      exact ⟨fun _ _ hij ↦ WithTop.coe_le_coe.2 (dyadic_antitone r hij),
        (WithTop.continuous_coe.tendsto r).comp (dyadic_tendsto r)⟩

end WeaklyOptional

/-! ### 9.5: optional evaluation -/

section Evaluation

variable {Ω S : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], Lemma 9.5 (i): if `X` is adapted, the index set is countable and `τ` is an
optional time in the index set, then `X_τ` is `𝓕_τ`-measurable. -/
theorem measurable_eval_of_countable {ι : Type*} [LinearOrder ι] [Countable ι] [MeasurableSpace S]
    {𝓕 : Filtration ι m} {X : ι → Ω → S} (hX : Adapted 𝓕 X) {τ : Ω → ι}
    (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ι)) :
    Measurable[hτ.ambientSpace] fun ω ↦ X (τ ω) ω := by
  intro B hB
  have h1 (s : ι) : MeasurableSet[𝓕 s] (X s ⁻¹' B ∩ {ω | (τ ω : WithTop ι) = s}) :=
    (hX s hB).inter (hτ.measurableSet_eq_of_countable s)
  refine ⟨?_, fun t ↦ ?_⟩
  · have h : (fun ω ↦ X (τ ω) ω) ⁻¹' B = ⋃ s, X s ⁻¹' B ∩ {ω | (τ ω : WithTop ι) = s} := by
      ext ω
      simp [WithTop.coe_inj]
    rw [h]
    exact MeasurableSet.iUnion fun s ↦ 𝓕.le s _ (h1 s)
  · have h : (fun ω ↦ X (τ ω) ω) ⁻¹' B ∩ {ω | (τ ω : WithTop ι) ≤ t} =
        ⋃ s : Set.Iic t, X s ⁻¹' B ∩ {ω | (τ ω : WithTop ι) = (s : ι)} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion,
        WithTop.coe_inj, WithTop.coe_le_coe]
      constructor
      · rintro ⟨h2, h3⟩
        exact ⟨⟨τ ω, h3⟩, h2, rfl⟩
      · rintro ⟨⟨s, hs⟩, h2, h3⟩
        subst h3
        exact ⟨h2, hs⟩
    rw [h]
    exact MeasurableSet.iUnion fun s ↦ 𝓕.mono s.2 _ (h1 s)

/-- [kallenberg2021], Lemma 9.5 (ii): if `X` is progressive on `ℝ≥0` and `τ` is a finite optional
time, then `X_τ` is `𝓕_τ`-measurable. -/
theorem measurable_eval_of_isProgressive [MeasurableSpace S] {𝓕 : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → S} (hX : IsProgressive 𝓕 X) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0)) :
    Measurable[hτ.ambientSpace] fun ω ↦ X (τ ω) ω := by
  intro B hB
  have h1 (t : ℝ≥0) :
      MeasurableSet[𝓕 t] ((fun ω ↦ X (τ ω) ω) ⁻¹' B ∩ {ω | (τ ω : WithTop ℝ≥0) ≤ t}) := by
    have hmin : Measurable[𝓕 t] fun ω ↦ min (τ ω) t := by
      refine measurable_of_Iic fun s ↦ ?_
      rcases le_total t s with hts | hst
      · have h : (fun ω ↦ min (τ ω) t) ⁻¹' Set.Iic s = Set.univ :=
          Set.eq_univ_of_forall fun ω ↦ (min_le_right _ _).trans hts
        rw [h]
        exact @MeasurableSet.univ _ (𝓕 t)
      · rcases hst.eq_or_lt with rfl | hst
        · have h : (fun ω ↦ min (τ ω) s) ⁻¹' Set.Iic s = Set.univ :=
            Set.eq_univ_of_forall fun ω ↦ min_le_right _ _
          rw [h]
          exact @MeasurableSet.univ _ (𝓕 s)
        · have h : (fun ω ↦ min (τ ω) t) ⁻¹' Set.Iic s = {ω | (τ ω : WithTop ℝ≥0) ≤ s} := by
            ext ω
            simp only [Set.mem_preimage, Set.mem_Iic, min_le_iff, hst.not_ge, or_false,
              Set.mem_ofPred_eq, WithTop.coe_le_coe]
          rw [h]
          exact 𝓕.mono hst.le _ (hτ s)
    have hpair : @Measurable _ _ (𝓕 t) (Subtype.instMeasurableSpace.prod (𝓕 t))
        fun ω ↦ ((⟨min (τ ω) t, min_le_right _ _⟩ : Set.Iic t), ω) :=
      hmin.subtype_mk.prodMk (@measurable_id _ (𝓕 t))
    have h : (fun ω ↦ X (τ ω) ω) ⁻¹' B ∩ {ω | (τ ω : WithTop ℝ≥0) ≤ t} =
        (fun ω ↦ X (min (τ ω) t) ω) ⁻¹' B ∩ {ω | (τ ω : WithTop ℝ≥0) ≤ t} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, WithTop.coe_le_coe,
        and_congr_left_iff]
      intro h
      rw [min_eq_left h]
    rw [h]
    exact (hpair (hX t hB)).inter (hτ t)
  refine ⟨?_, h1⟩
  have h : (fun ω ↦ X (τ ω) ω) ⁻¹' B =
      ⋃ n : ℕ, (fun ω ↦ X (τ ω) ω) ⁻¹' B ∩ {ω | (τ ω : WithTop ℝ≥0) ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, WithTop.coe_le_coe,
      Set.mem_iUnion, exists_and_left, iff_self_and]
    exact fun _ ↦ exists_nat_ge (τ ω)
  rw [h]
  exact MeasurableSet.iUnion fun n ↦ 𝓕.le _ _ (h1 n)

end Evaluation

end Kallenberg.Internal.Martingale
