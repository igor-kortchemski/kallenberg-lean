/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Martingale.Base
public import Kallenberg.Internal.Measure.Topology

/-! # Auxiliary results ([kallenberg2021], 9.7)

Lemmas for the proofs of the statements of `Kallenberg.Martingale.HittingTimes`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Martingale

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- On a progressive set, the part up to a fixed time is product-measurable for the filtration
at that time. -/
private lemma measurableSet_inter_Iic {𝓕 : Filtration ℝ≥0 m} {A : Set (ℝ≥0 × Ω)}
    (hA : IsProgressive 𝓕 fun t ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (t, ω)) (t : ℝ≥0) :
    MeasurableSet[(inferInstance : MeasurableSpace ℝ≥0).prod (𝓕 t)]
      (A ∩ Set.Iic t ×ˢ Set.univ) := by
  let e : Set.Iic t × Ω → ℝ≥0 × Ω := fun p ↦ ((p.1 : ℝ≥0), p.2)
  have he : @MeasurableEmbedding (Set.Iic t × Ω) (ℝ≥0 × Ω)
      ((inferInstance : MeasurableSpace (Set.Iic t)).prod (𝓕 t))
      ((inferInstance : MeasurableSpace ℝ≥0).prod (𝓕 t)) e :=
    (MeasurableEmbedding.subtype_coe measurableSet_Iic).prodMap MeasurableEmbedding.id
  have hpre : MeasurableSet[(inferInstance : MeasurableSpace (Set.Iic t)).prod (𝓕 t)]
      {p : Set.Iic t × Ω | ((p.1 : ℝ≥0), p.2) ∈ A} := by
    convert hA t (MeasurableSet.singleton (0 : ℝ)).compl using 1
    ext p
    by_cases hp : ((p.1 : ℝ≥0), p.2) ∈ A <;> simp [Set.indicator, hp]
  have himage : MeasurableSet[(inferInstance : MeasurableSpace ℝ≥0).prod (𝓕 t)]
      (e '' {p : Set.Iic t × Ω | ((p.1 : ℝ≥0), p.2) ∈ A}) :=
    @MeasurableEmbedding.measurableSet_image' (Set.Iic t × Ω) (ℝ≥0 × Ω)
      ((inferInstance : MeasurableSpace (Set.Iic t)).prod (𝓕 t))
      ((inferInstance : MeasurableSpace ℝ≥0).prod (𝓕 t)) e he _ hpre
  convert himage using 1
  ext p
  constructor
  · rintro ⟨hpA, hpt⟩
    exact ⟨(⟨p.1, hpt.1⟩, p.2), hpA, rfl⟩
  · rintro ⟨⟨⟨a, ha⟩, b⟩, hab, rfl⟩
    exact ⟨hab, ⟨ha, Set.mem_univ _⟩⟩

/-- A complete filtration contains every set that is null-measurable for the trimmed probability
measure on one of its stages. -/
private lemma measurableSet_of_nullMeasurableSet_trim {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    (h𝓕 : 𝓕.IsCompleteFor P) (t : ℝ≥0) {s : Set Ω}
    (hs : @NullMeasurableSet Ω (𝓕 t) s (P.trim (𝓕.le t))) : MeasurableSet[𝓕 t] s := by
  obtain ⟨B, hB, hsB⟩ := hs
  have hsB' : s =ᵐ[P] B := ae_eq_of_ae_eq_trim hsB
  have h₁ : P (s \ B) = 0 := ae_le_set.1 hsB'.le
  have h₂ : P (B \ s) = 0 := ae_le_set.1 hsB'.symm.le
  have hset : s = (B \ (B \ s)) ∪ (s \ B) := by
    ext ω
    simp only [Set.mem_union, Set.mem_sdiff]
    tauto
  rw [hset]
  exact @MeasurableSet.union Ω (𝓕 t) _ _
    (@MeasurableSet.diff Ω (𝓕 t) _ _ hB (h𝓕.measurableSet_of_null t _ h₂))
    (h𝓕.measurableSet_of_null t _ h₁)

/-- The strict sublevel sets of a progressive debut are measurable at the corresponding stage of
a complete filtration. -/
private lemma measurableSet_debut_lt {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} (h𝓕 : 𝓕.IsCompleteFor P) {A : Set (ℝ≥0 × Ω)}
    (hA : IsProgressive 𝓕 fun t ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (t, ω)) (t : ℝ≥0) :
    MeasurableSet[𝓕 t] {ω | debut A ω < t} := by
  have hIio : MeasurableSet[(inferInstance : MeasurableSpace ℝ≥0).prod (𝓕 t)]
      (A ∩ Set.Iio t ×ˢ Set.univ) := by
    have h : MeasurableSet[(inferInstance : MeasurableSpace ℝ≥0).prod (𝓕 t)]
        ((A ∩ Set.Iic t ×ˢ Set.univ) ∩ (Set.Iio t ×ˢ Set.univ)) :=
      (measurableSet_inter_Iic hA t).inter
        (@MeasurableSet.prod ℝ≥0 Ω _ (𝓕 t) _ _ (measurableSet_Iio (a := t))
          (@MeasurableSet.univ Ω (𝓕 t)))
    convert h using 1
    ext p
    constructor
    · rintro ⟨hpA, hpt⟩
      exact ⟨⟨hpA, ⟨hpt.1.le, hpt.2⟩⟩, hpt⟩
    · rintro ⟨⟨hpA, hpt⟩, hp't⟩
      exact ⟨hpA, hp't⟩
  let B : Set (Ω × ℝ≥0) := Prod.swap ⁻¹' (A ∩ Set.Iio t ×ˢ Set.univ)
  have hB : MeasurableSet[(𝓕 t).prod (inferInstance : MeasurableSpace ℝ≥0)] B := by
    have hswap : @Measurable (Ω × ℝ≥0) (ℝ≥0 × Ω)
        ((𝓕 t).prod (inferInstance : MeasurableSpace ℝ≥0))
        ((inferInstance : MeasurableSpace ℝ≥0).prod (𝓕 t)) Prod.swap := measurable_swap
    exact hswap hIio
  have hnull : @NullMeasurableSet Ω (𝓕 t) (Prod.fst '' B) (P.trim (𝓕.le t)) :=
    @MeasureTheory.nullMeasurableSet_fst_image_of_standardBorelSpace Ω ℝ≥0 (𝓕 t)
      inferInstance inferInstance B hB (P.trim (𝓕.le t)) inferInstance
  have hproj : Prod.fst '' B = {ω | ∃ s : ℝ≥0, (s, ω) ∈ A ∧ s < t} := by
    ext ω
    constructor
    · rintro ⟨⟨ω', s⟩, hp, rfl⟩
      exact ⟨s, hp.1, hp.2.1⟩
    · rintro ⟨s, hsA, hst⟩
      exact ⟨(ω, s), ⟨hsA, ⟨hst, Set.mem_univ _⟩⟩, rfl⟩
  have hdebut : {ω | debut A ω < t} = Prod.fst '' B := by
    rw [hproj]
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨_, ⟨s, hs, rfl⟩, hst⟩ := sInf_lt_iff.1 h
      exact ⟨s, hs, WithTop.coe_lt_coe.1 hst⟩
    · rintro ⟨s, hs, hst⟩
      exact lt_of_le_of_lt (sInf_le ⟨s, hs, rfl⟩) (WithTop.coe_lt_coe.2 hst)
  rw [hdebut]
  exact measurableSet_of_nullMeasurableSet_trim h𝓕 t hnull

/-- [kallenberg2021], Theorem 9.7 (Doob, Hunt): the first entry time of a progressive set, for a
right-continuous and complete filtration, is optional. -/
theorem isStoppingTime_debut {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {A : Set (ℝ≥0 × Ω)}
    (hA : IsProgressive 𝓕 fun t ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (t, ω)) :
    IsStoppingTime 𝓕 (debut A) := by
  have hlt (t : ℝ≥0) : MeasurableSet[𝓕 t] {ω | debut A ω < t} :=
    measurableSet_debut_lt h𝓕 hA t
  intro t
  rw [← Filtration.IsRightContinuous.eq (𝓕 := 𝓕), Filtration.rightCont_eq]
  simp only [MeasurableSpace.measurableSet_iInf]
  intro j hj
  have h : {ω | debut A ω ≤ t} =
      ⋂ q : {q : ℚ // t < Real.toNNReal q ∧ Real.toNNReal q < j},
        {ω | debut A ω < (Real.toNNReal q.1 : ℝ≥0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h q ↦ h.trans_lt (WithTop.coe_lt_coe.2 q.2.1), fun h ↦ ?_⟩
    by_contra hc
    rw [not_le] at hc
    obtain ⟨u, hu1, hu2⟩ : ∃ u : ℝ≥0, t < u ∧ (u : WithTop ℝ≥0) ≤ debut A ω := by
      cases hτ : debut A ω with
      | top => exact ⟨t + 1, lt_add_one t, le_top⟩
      | coe v => exact ⟨v, WithTop.coe_lt_coe.1 (hτ ▸ hc), le_rfl⟩
    obtain ⟨q, -, hq1, hq2⟩ := (NNReal.lt_iff_exists_rat_btwn t (min u j)).1 (lt_min hu1 hj)
    exact absurd (h ⟨q, hq1, hq2.trans_le (min_le_right _ _)⟩)
      (not_lt.2 ((WithTop.coe_le_coe.2 (hq2.trans_le (min_le_left _ _)).le).trans hu2))
  rw [h]
  exact MeasurableSet.iInter fun q ↦ 𝓕.mono q.2.2.le _ (hlt _)

end Kallenberg.Internal.Martingale
