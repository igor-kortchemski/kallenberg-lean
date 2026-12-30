/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Compensator.RandomMeasureDefinitions
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Auxiliary results ([kallenberg2021], 10.22)

Lemmas for the proofs of the statements of `Kallenberg.Compensator.RandomMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Compensator

section PredGen

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Generators of the predictable σ-field on `(0, ∞) × Ω`: the initial slice and the open
right intervals. -/
private def predGen (𝓕 : Filtration ℝ≥0 m) : Set (Set (ℝ≥0 × Ω)) :=
  {s | ∃ A, MeasurableSet[𝓕 ⊥] A ∧ s = {⊥} ×ˢ A} ∪
    {s | ∃ i A, MeasurableSet[𝓕 i] A ∧ s = Set.Ioi i ×ˢ A}

private lemma predictable_eq_generateFrom_predGen (𝓕 : Filtration ℝ≥0 m) :
    𝓕.predictable = MeasurableSpace.generateFrom (predGen 𝓕) := rfl

private lemma isPiSystem_predGen (𝓕 : Filtration ℝ≥0 m) : IsPiSystem (predGen 𝓕) := by
  rintro s (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩) t (⟨B, hB, rfl⟩ | ⟨j, B, hB, rfl⟩) hne
  · refine Or.inl ⟨A ∩ B, hA.inter hB, ?_⟩
    rw [Set.prod_inter_prod, Set.inter_self]
  · exfalso
    obtain ⟨x, hx⟩ := hne
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ioi] at hx
    exact absurd (hx.1.1 ▸ hx.2.1) not_lt_bot
  · exfalso
    obtain ⟨x, hx⟩ := hne
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ioi] at hx
    exact absurd (hx.2.1 ▸ hx.1.1) not_lt_bot
  · refine Or.inr ⟨max i j, A ∩ B, ?_, ?_⟩
    · exact (𝓕.mono (le_max_left i j) A hA).inter (𝓕.mono (le_max_right i j) B hB)
    · ext x
      simp only [Set.mem_Ioi, Set.mem_inter_iff, Set.mem_prod, max_lt_iff]
      tauto

private lemma isCountablySpanning_predGen (𝓕 : Filtration ℝ≥0 m) :
    IsCountablySpanning (predGen 𝓕) := by
  refine ⟨fun n => if n = 0 then {⊥} ×ˢ Set.univ else Set.Ioi 0 ×ˢ Set.univ, ?_, ?_⟩
  · intro n
    by_cases hn : n = 0
    · simp only [hn, ite_true]
      exact Or.inl ⟨Set.univ, MeasurableSet.univ, rfl⟩
    · simp only [hn, ite_false]
      exact Or.inr ⟨0, Set.univ, MeasurableSet.univ, rfl⟩
  · ext p
    simp only [Set.mem_iUnion]
    constructor
    · intro _
      trivial
    · intro _
      by_cases hp : p.1 = ⊥
      · refine ⟨0, ?_⟩
        simp only [ite_true, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ]
        exact ⟨hp, trivial⟩
      · refine ⟨1, ?_⟩
        simp only [Nat.one_ne_zero, ite_false, Set.mem_prod, Set.mem_Ioi, Set.mem_univ]
        exact ⟨bot_lt_iff_ne_bot.mpr hp, trivial⟩

/-- The first coordinate `(t, ω) ↦ t` is measurable for the predictable σ-field. -/
private lemma measurable_fst_predictable (𝓕 : Filtration ℝ≥0 m) :
    Measurable[𝓕.predictable] (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := by
  rw [measurable_iff_comap_le]
  rw [show NNReal.measurableSpace = borel ℝ≥0 from NNReal.borelSpace.measurable_eq]
  rw [borel_eq_generateFrom_Ioi, MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_
  rintro t ⟨a, ⟨u, rfl⟩, rfl⟩
  have h : Prod.fst ⁻¹' Set.Ioi u = Set.Ioi u ×ˢ (Set.univ : Set Ω) := by
    ext x
    simp
  rw [h]
  exact measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (i := u) MeasurableSet.univ

/-- A deterministic function of time with a Borel-measurable trajectory is predictable. -/
private lemma measurable_predictable_of_measurable_time {E : Type*} [MeasurableSpace E]
    {f : ℝ≥0 → E} (hf : Measurable f) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω => f p.1 :=
  hf.comp (measurable_fst_predictable 𝓕)

private lemma stronglyMeasurable_deterministic {f : ℝ≥0 → ℝ} (hf : Measurable f) :
    StronglyMeasurable[𝓕.predictable] fun p : ℝ≥0 × Ω => f p.1 :=
  (measurable_predictable_of_measurable_time (𝓕 := 𝓕) hf).stronglyMeasurable

variable {S : Type*} [MeasurableSpace S]

/-- For a fixed `ω`, the map `x ↦ ((x.1, ω), x.2)` is measurable for the product σ-field. -/
private lemma measurable_eval_times (ω : Ω) :
    Measurable[inferInstance, 𝓕.predictable.prod inferInstance]
      (fun x : ℝ≥0 × S => ((x.1, ω), x.2)) := by
  classical
  refine Measurable.prodMk ?_ measurable_snd
  rw [measurable_iff_comap_le,
    show 𝓕.predictable = MeasurableSpace.generateFrom (predGen 𝓕) from rfl,
    MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_
  rintro t ⟨C, hC, rfl⟩
  rcases hC with ⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩
  · have hpre : (fun x : ℝ≥0 × S => (x.1, ω)) ⁻¹' ({⊥} ×ˢ A) =
        if ω ∈ A then Prod.fst ⁻¹' {⊥} else ∅ := by
      ext x
      by_cases hω : ω ∈ A <;> simp [hω]
    rw [hpre]
    split_ifs with hω
    · exact measurable_fst (measurableSet_singleton _)
    · exact MeasurableSet.empty
  · have hpre : (fun x : ℝ≥0 × S => (x.1, ω)) ⁻¹' (Set.Ioi i ×ˢ A) =
        if ω ∈ A then Prod.fst ⁻¹' Set.Ioi i else ∅ := by
      ext x
      by_cases hω : ω ∈ A <;> simp [hω]
    rw [hpre]
    split_ifs with hω
    · exact measurable_fst measurableSet_Ioi
    · exact MeasurableSet.empty

private lemma measurableSet_preimage_eval {D : Set ((ℝ≥0 × Ω) × S)}
    (hD : MeasurableSet[𝓕.predictable.prod inferInstance] D) (ω : Ω) :
    MeasurableSet ((fun x : ℝ≥0 × S => ((x.1, ω), x.2)) ⁻¹' D) :=
  hD.preimage (measurable_eval_times (𝓕 := 𝓕) (S := S) ω)

/-- A jointly measurable nonnegative function evaluated at fixed `ω` is measurable on `ℝ₊ × S`. -/
private lemma measurable_comp_eval {W : ((ℝ≥0 × Ω) × S) → ℝ≥0∞}
    (hW : Measurable[𝓕.predictable.prod inferInstance] W) (ω : Ω) :
    Measurable fun x : ℝ≥0 × S => W ((x.1, ω), x.2) :=
  hW.comp (measurable_eval_times (𝓕 := 𝓕) (S := S) ω)

end PredGen

section MeasurableHelpers

variable {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] {𝓕 : Filtration ℝ≥0 m}

private lemma isBounded_Icc_nnreal (a b : ℝ≥0) : Bornology.IsBounded (Set.Icc a b) :=
  isCompact_Icc.isBounded

private lemma isBounded_Ioc_nnreal (a b : ℝ≥0) : Bornology.IsBounded (Set.Ioc a b) :=
  (isBounded_Icc_nnreal a b).subset Set.Ioc_subset_Icc_self

private lemma exists_Icc_of_isBounded_nnreal {s : Set ℝ≥0} (h : Bornology.IsBounded s) :
    ∃ t : ℝ≥0, s ⊆ Set.Icc 0 t := by
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨x0, hx0⟩
  · exact ⟨0, Set.empty_subset _⟩
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ≥0)).mp h
  have hr0 : 0 ≤ r := by
    have hx' : dist x0 0 ≤ r := Metric.mem_closedBall.mp (hr hx0)
    rw [NNReal.dist_eq] at hx'
    exact le_trans (abs_nonneg _) hx'
  refine ⟨Real.toNNReal r, fun x hx => ?_⟩
  have hx' : dist x 0 ≤ r := Metric.mem_closedBall.mp (hr hx)
  rw [NNReal.dist_eq] at hx'
  have hx_le : (x : ℝ) ≤ r := by
    have hx0' : (0 : ℝ) ≤ x := NNReal.coe_nonneg x
    simpa [abs_of_nonneg hx0'] using hx'
  refine ⟨zero_le, ?_⟩
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]
  exact hx_le

private lemma Ioc_inter_Ioi_eq_Ioc {u t : ℝ≥0} :
    Set.Ioc 0 t ∩ Set.Ioi u = Set.Ioc u t := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨lt_of_le_of_lt zero_le h.1, h.2⟩, h.1⟩⟩

private lemma markProcess_Ioc_lt_top [Bornology S] {ξ : Ω → Measure (ℝ≥0 × S)}
    (hξ : IsMarkedRandomMeasure ξ) {B : Set S} (hb : Bornology.IsBounded B) (t : ℝ≥0) (ω : Ω) :
    ξ ω (Set.Ioc 0 t ×ˢ B) < ∞ :=
  (hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded ((isBounded_Ioc_nnreal 0 t).prod hb)

private lemma measurable_markProcess_ennreal [Bornology S] {ξ : Ω → Measure (ℝ≥0 × S)}
    (hξ : IsMarkedRandomMeasure ξ) (hpred : IsPredictableMeasure 𝓕 ξ)
    {B : Set S} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω => ξ p.2 (Set.Ioc 0 p.1 ×ˢ B) := by
  have hreal : Measurable[𝓕.predictable]
      (fun p : ℝ≥0 × Ω => (ξ p.2 (Set.Ioc 0 p.1 ×ˢ B)).toReal) := by
    have h := (hpred B hB hb).measurable
    change Measurable[𝓕.predictable]
      (fun p : ℝ≥0 × Ω => (ξ p.2 (Set.Ioc 0 p.1 ×ˢ B)).toReal) at h
    exact h
  have h1 : Measurable[𝓕.predictable]
      (fun p : ℝ≥0 × Ω => ENNReal.ofReal ((ξ p.2 (Set.Ioc 0 p.1 ×ˢ B)).toReal)) :=
    ENNReal.measurable_ofReal.comp hreal
  have hEq : (fun p : ℝ≥0 × Ω => ξ p.2 (Set.Ioc 0 p.1 ×ˢ B)) =
      fun p : ℝ≥0 × Ω => ENNReal.ofReal ((ξ p.2 (Set.Ioc 0 p.1 ×ˢ B)).toReal) := by
    funext p
    exact (ENNReal.ofReal_toReal (ne_of_lt (markProcess_Ioc_lt_top hξ hb p.1 p.2))).symm
  rw [hEq]
  exact h1

private lemma stronglyMeasurable_markProcess_ennreal [Bornology S] {ξ : Ω → Measure (ℝ≥0 × S)}
    (hξ : IsMarkedRandomMeasure ξ) (hpred : IsPredictableMeasure 𝓕 ξ)
    {B : Set S} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) (u : ℝ≥0) :
    StronglyMeasurable[𝓕 u] fun ω : Ω => ξ ω (Set.Ioc 0 u ×ˢ B) := by
  have hstrong : StronglyMeasurable[𝓕 u]
      (fun ω : Ω => (ξ ω (Set.Ioc 0 u ×ˢ B)).toReal) := by
    have h := (hpred B hB hb).stronglyAdapted u
    change StronglyMeasurable[𝓕 u]
      (fun ω : Ω => (ξ ω (Set.Ioc 0 u ×ˢ B)).toReal) at h
    exact h
  have h1 : StronglyMeasurable[𝓕 u]
      (fun ω : Ω => ENNReal.ofReal ((ξ ω (Set.Ioc 0 u ×ˢ B)).toReal)) :=
    ENNReal.continuous_ofReal.comp_stronglyMeasurable hstrong
  have hEq : (fun ω : Ω => ξ ω (Set.Ioc 0 u ×ˢ B)) =
      fun ω : Ω => ENNReal.ofReal ((ξ ω (Set.Ioc 0 u ×ˢ B)).toReal) := by
    funext ω
    exact (ENNReal.ofReal_toReal (ne_of_lt (markProcess_Ioc_lt_top hξ hb u ω))).symm
  rw [hEq]
  exact h1

private lemma markProcess_Ioc_diff [Bornology S] {ξ : Ω → Measure (ℝ≥0 × S)}
    (hξ : IsMarkedRandomMeasure ξ) {B : Set S} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) (ω : Ω) (u t : ℝ≥0) :
    ξ ω (Set.Ioc u t ×ˢ B) = ξ ω (Set.Ioc 0 t ×ˢ B) - ξ ω (Set.Ioc 0 u ×ˢ B) := by
  rcases le_total u t with hut | htu
  · have hsub : Set.Ioc 0 u ×ˢ B ⊆ Set.Ioc 0 t ×ˢ B :=
      Set.prod_mono (Set.Ioc_subset_Ioc_right hut) subset_rfl
    have hdiff : Set.Ioc 0 t ×ˢ B \ (Set.Ioc 0 u ×ˢ B) = Set.Ioc u t ×ˢ B := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨h0, ht⟩, hxB⟩, hnot⟩
        refine ⟨⟨?_, ht⟩, hxB⟩
        by_contra hle
        exact hnot ⟨⟨h0, le_of_not_gt hle⟩, hxB⟩
      · rintro ⟨⟨hu, ht⟩, hxB⟩
        refine ⟨⟨⟨?_, ht⟩, hxB⟩, ?_⟩
        · exact lt_of_le_of_lt zero_le hu
        · rintro ⟨⟨_, hle⟩, _⟩
          exact (not_le_of_gt hu) hle
    have hfin : ξ ω (Set.Ioc 0 u ×ˢ B) ≠ ∞ :=
      ne_of_lt (markProcess_Ioc_lt_top hξ hb u ω)
    rw [← hdiff]
    exact measure_sdiff hsub (measurableSet_Ioc.prod hB).nullMeasurableSet hfin
  · have hempty : Set.Ioc u t ×ˢ B = ∅ := by
      simp [Set.Ioc_eq_empty_of_le htu]
    rw [hempty, measure_empty]
    have hle : ξ ω (Set.Ioc 0 t ×ˢ B) ≤ ξ ω (Set.Ioc 0 u ×ˢ B) :=
      measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right htu) subset_rfl)
    exact (tsub_eq_zero_of_le hle).symm

private lemma measurable_predictable_Ioi_prod_indicator {u : ℝ≥0} {F : Set Ω}
    (hF : MeasurableSet[𝓕 u] F) {g : Ω → ℝ≥0∞} (hg : StronglyMeasurable[𝓕 u] g) :
    Measurable[𝓕.predictable] (fun p : ℝ≥0 × Ω =>
      (Set.Ioi u ×ˢ F).indicator (fun p => g p.2) p) := by
  classical
  have hgm : Measurable[𝓕 u] g := hg.measurable
  have hS : MeasurableSet[𝓕.predictable] (Set.Ioi u ×ˢ F) :=
    measurableSet_predictable_Ioi_prod hF
  intro A hA
  have hpre : (fun p : ℝ≥0 × Ω => (Set.Ioi u ×ˢ F).indicator (fun p => g p.2) p) ⁻¹' A =
      if (0 : ℝ≥0∞) ∈ A then (Set.Ioi u ×ˢ F)ᶜ ∪ (Set.Ioi u ×ˢ (F ∩ g ⁻¹' A))
      else Set.Ioi u ×ˢ (F ∩ g ⁻¹' A) := by
    ext p
    by_cases hp : p ∈ Set.Ioi u ×ˢ F
    · simp only [Set.mem_preimage]
      rw [Set.indicator_of_mem hp]
      have hp' := Set.mem_prod.mp hp
      split_ifs with h0
      · simp [Set.mem_union, Set.mem_compl_iff, Set.mem_prod, Set.mem_inter_iff, hp, hp']
      · simp [Set.mem_prod, Set.mem_inter_iff, hp']
    · simp only [Set.mem_preimage]
      rw [Set.indicator_of_notMem hp]
      split_ifs with h0
      · simp [Set.mem_union, Set.mem_compl_iff, hp, h0]
      · constructor
        · intro h
          exact absurd h h0
        · intro h
          exfalso
          apply hp
          simp only [Set.mem_prod, Set.mem_inter_iff, Set.mem_preimage] at h
          exact Set.mem_prod.mpr ⟨h.1, h.2.1⟩
  rw [hpre]
  split_ifs with h0
  · exact hS.compl.union (measurableSet_predictable_Ioi_prod (hF.inter (hgm hA)))
  · exact measurableSet_predictable_Ioi_prod (hF.inter (hgm hA))

end MeasurableHelpers

section WeightedMeasureIoc

variable {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] {𝓕 : Filtration ℝ≥0 m}

private lemma prodGen_eq (𝓕 : Filtration ℝ≥0 m) :
    (𝓕.predictable.prod (inferInstance : MeasurableSpace S)) =
      MeasurableSpace.generateFrom
        (Set.image2 (· ×ˢ ·) (predGen 𝓕) {B : Set S | MeasurableSet B}) := by
  exact (@generateFrom_eq_prod (ℝ≥0 × Ω) S 𝓕.predictable inferInstance
    (predGen 𝓕) {B : Set S | MeasurableSet B}
    (predictable_eq_generateFrom_predGen 𝓕).symm
    MeasurableSpace.generateFrom_measurableSet
    (isCountablySpanning_predGen 𝓕) isCountablySpanning_measurableSet).symm

/-- The set-measure functional used in the Dynkin induction for
`weightedMeasure V ξ p.2 (Ioc 0 p.1 × B)`. -/
private noncomputable def preimageMeasure [Bornology S] (ξ : Ω → Measure (ℝ≥0 × S))
    (B : Set S) (D : Set ((ℝ≥0 × Ω) × S)) (p : ℝ≥0 × Ω) : ℝ≥0∞ :=
  ξ p.2 ((Set.Ioc 0 p.1 ×ˢ B) ∩
    (fun x : ℝ≥0 × S => ((x.1, p.2), x.2)) ⁻¹' D)

private lemma measurable_preimageMeasure [Bornology S] {ξ : Ω → Measure (ℝ≥0 × S)}
    (hξ : IsMarkedRandomMeasure ξ) (hpred : IsPredictableMeasure 𝓕 ξ)
    {B : Set S} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    ∀ D, MeasurableSet[𝓕.predictable.prod inferInstance] D →
      Measurable[𝓕.predictable] (preimageMeasure ξ B D) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  intro D hD
  induction D, hD using MeasurableSpace.induction_on_inter
    (prodGen_eq (𝓕 := 𝓕) (S := S))
    (IsPiSystem.prod (isPiSystem_predGen 𝓕) MeasurableSpace.isPiSystem_measurableSet) with
  | empty =>
      have hzero : preimageMeasure ξ B ∅ = fun _ : ℝ≥0 × Ω => 0 := by
        funext p
        simp [preimageMeasure]
      rw [hzero]
      exact measurable_const
  | basic D hDmem =>
      rcases hDmem with ⟨C, hC, B', hB', rfl⟩
      rcases hC with ⟨A, hA, rfl⟩ | ⟨u, A, hA, rfl⟩
      · have hzero : preimageMeasure ξ B (({⊥} ×ˢ A) ×ˢ B') = fun _ : ℝ≥0 × Ω => 0 := by
          funext p
          simp only [preimageMeasure]
          have hempty : (Set.Ioc 0 p.1 ×ˢ B) ∩
                (fun x : ℝ≥0 × S => ((x.1, p.2), x.2)) ⁻¹' (({⊥} ×ˢ A) ×ˢ B') = ∅ := by
            ext x
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
              Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
            rintro ⟨⟨⟨h0, _⟩, _⟩, ⟨hx, _⟩, _⟩
            exact absurd (hx ▸ h0) not_lt_bot
          rw [hempty, measure_empty]
        rw [hzero]
        exact measurable_const
      · let B'' := B ∩ B'
        have hB'' : MeasurableSet B'' := hB.inter hB'
        have hb'' : Bornology.IsBounded B'' := hb.subset Set.inter_subset_left
        have hfun : preimageMeasure ξ B ((Set.Ioi u ×ˢ A) ×ˢ B') =
            fun p : ℝ≥0 × Ω =>
              (Set.Ioi u ×ˢ A).indicator (fun p => ξ p.2 (Set.Ioc 0 p.1 ×ˢ B'')) p -
              (Set.Ioi u ×ˢ A).indicator (fun p => ξ p.2 (Set.Ioc 0 u ×ˢ B'')) p := by
          funext p
          dsimp only [preimageMeasure]
          by_cases hω : p.2 ∈ A
          · have hpre : (fun x : ℝ≥0 × S => ((x.1, p.2), x.2)) ⁻¹'
                ((Set.Ioi u ×ˢ A) ×ˢ B') = Set.Ioi u ×ˢ B' := by
              ext x
              simp [hω]
            have hE : (Set.Ioc 0 p.1 ×ˢ B) ∩
                  (fun x : ℝ≥0 × S => ((x.1, p.2), x.2)) ⁻¹' ((Set.Ioi u ×ˢ A) ×ˢ B') =
                  Set.Ioc u p.1 ×ˢ B'' := by
              rw [hpre, Set.prod_inter_prod, Ioc_inter_Ioi_eq_Ioc]
            rw [hE, markProcess_Ioc_diff hξ hB'' hb'' p.2 u p.1]
            by_cases htu : u < p.1
            · rw [Set.indicator_of_mem, Set.indicator_of_mem]
              exact ⟨htu, hω⟩
              exact ⟨htu, hω⟩
            · have hpnot : p ∉ Set.Ioi u ×ˢ A := fun hp => htu hp.1
              rw [Set.indicator_of_notMem hpnot, Set.indicator_of_notMem hpnot, tsub_zero]
              have hle : ξ p.2 (Set.Ioc 0 p.1 ×ˢ B'') ≤ ξ p.2 (Set.Ioc 0 u ×ˢ B'') :=
                measure_mono (Set.prod_mono
                  (Set.Ioc_subset_Ioc_right (le_of_not_gt htu)) subset_rfl)
              rw [tsub_eq_zero_of_le hle]
          · have hpre : (fun x : ℝ≥0 × S => ((x.1, p.2), x.2)) ⁻¹'
                ((Set.Ioi u ×ˢ A) ×ˢ B') = ∅ := by
              ext x
              simp [hω]
            have hE : (Set.Ioc 0 p.1 ×ˢ B) ∩
                  (fun x : ℝ≥0 × S => ((x.1, p.2), x.2)) ⁻¹' ((Set.Ioi u ×ˢ A) ×ˢ B') = ∅ := by
              rw [hpre, Set.inter_empty]
            rw [hE, measure_empty]
            have hpnot : p ∉ Set.Ioi u ×ˢ A := fun hp => hω hp.2
            rw [Set.indicator_of_notMem hpnot, Set.indicator_of_notMem hpnot, tsub_zero]
        rw [hfun]
        exact ((measurable_markProcess_ennreal hξ hpred hB'' hb'').indicator
            (measurableSet_predictable_Ioi_prod hA)).sub
          (measurable_predictable_Ioi_prod_indicator hA
            (stronglyMeasurable_markProcess_ennreal hξ hpred hB'' hb'' u))
  | compl D hDm ih =>
      have hcompl : preimageMeasure ξ B Dᶜ =
          fun p : ℝ≥0 × Ω =>
            ξ p.2 (Set.Ioc 0 p.1 ×ˢ B) - preimageMeasure ξ B D p := by
        funext p
        dsimp only [preimageMeasure]
        have hpre : MeasurableSet ((fun x : ℝ≥0 × S => ((x.1, p.2), x.2)) ⁻¹' D) :=
          measurableSet_preimage_eval hDm p.2
        have hSmeas : MeasurableSet (Set.Ioc 0 p.1 ×ˢ B) := measurableSet_Ioc.prod hB
        have hdiff : (Set.Ioc 0 p.1 ×ˢ B) ∩
              (fun x : ℝ≥0 × S => ((x.1, p.2), x.2)) ⁻¹' Dᶜ =
            (Set.Ioc 0 p.1 ×ˢ B) \ ((Set.Ioc 0 p.1 ×ˢ B) ∩
              (fun x : ℝ≥0 × S => ((x.1, p.2), x.2)) ⁻¹' D) := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_sdiff]
          tauto
        rw [hdiff]
        have hbounded : Bornology.IsBounded ((Set.Ioc 0 p.1 ×ˢ B) ∩
              (fun x : ℝ≥0 × S => ((x.1, p.2), x.2)) ⁻¹' D) :=
          ((isBounded_Ioc_nnreal 0 p.1).prod hb).subset Set.inter_subset_left
        have hfin : ξ p.2 ((Set.Ioc 0 p.1 ×ˢ B) ∩
              (fun x : ℝ≥0 × S => ((x.1, p.2), x.2)) ⁻¹' D) ≠ ∞ :=
          ne_of_lt ((hξ.isBoundedlyFinite p.2).measure_lt_top_of_isBounded hbounded)
        exact measure_sdiff Set.inter_subset_left (hSmeas.inter hpre).nullMeasurableSet hfin
      rw [hcompl]
      exact (measurable_markProcess_ennreal hξ hpred hB hb).sub ih
  | iUnion f hfd hfm ih =>
      have hunion : preimageMeasure ξ B (⋃ i, f i) =
          fun p : ℝ≥0 × Ω => ∑' i, preimageMeasure ξ B (f i) p := by
        funext p
        dsimp only [preimageMeasure]
        have hpre : (Set.Ioc 0 p.1 ×ˢ B) ∩
              (fun x : ℝ≥0 × S => ((x.1, p.2), x.2)) ⁻¹' (⋃ i, f i) =
            ⋃ i, (Set.Ioc 0 p.1 ×ˢ B) ∩
              (fun x : ℝ≥0 × S => ((x.1, p.2), x.2)) ⁻¹' f i := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion]
          tauto
        rw [hpre]
        refine measure_iUnion ?_ ?_
        · intro i j hij
          refine Set.disjoint_left.mpr ?_
          intro x hx
          have hxi : x ∈ (fun x : ℝ≥0 × S => ((x.1, p.2), x.2)) ⁻¹' f i := hx.2
          intro hxj
          exact Set.disjoint_left.mp (hfd hij) hxi hxj.2
        · intro i
          exact (measurableSet_Ioc.prod hB).inter
            (measurableSet_preimage_eval (hfm i) p.2)
      rw [hunion]
      exact Measurable.tsum ih

private lemma measurable_weightedMeasure_Ioc_bounded [Bornology S]
    {ξ : Ω → Measure (ℝ≥0 × S)} (hξ : IsMarkedRandomMeasure ξ)
    (hpred : IsPredictableMeasure 𝓕 ξ) {V : ℝ≥0 → Ω → S → ℝ≥0∞}
    (hV : IsPredictableOnMarks 𝓕 V) {B : Set S} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω =>
      weightedMeasure V ξ p.2 (Set.Ioc 0 p.1 ×ˢ B) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  let W : ((ℝ≥0 × Ω) × S) → ℝ≥0∞ := fun q => V q.1.1 q.1.2 q.2
  have hW : Measurable[𝓕.predictable.prod inferInstance] W := hV
  have hG := measurable_preimageMeasure hξ hpred hB hb
  have hWmeas : Measurable[𝓕.predictable] (fun p : ℝ≥0 × Ω =>
      ∫⁻ x in Set.Ioc 0 p.1 ×ˢ B, W ((x.1, p.2), x.2) ∂ξ p.2) := by
    refine @Measurable.ennreal_induction ((ℝ≥0 × Ω) × S) (𝓕.predictable.prod inferInstance)
      (motive := fun W => Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω =>
        ∫⁻ x in Set.Ioc 0 p.1 ×ˢ B, W ((x.1, p.2), x.2) ∂ξ p.2) ?_ ?_ ?_ W hW
    · intro c D hD
      have hfun : (fun p : ℝ≥0 × Ω => ∫⁻ x in Set.Ioc 0 p.1 ×ˢ B,
            (Set.indicator D fun _ => c) ((x.1, p.2), x.2) ∂ξ p.2) =
          fun p : ℝ≥0 × Ω => c * preimageMeasure ξ B D p := by
        funext p
        have hpre : MeasurableSet[inferInstance]
            ((fun x : ℝ≥0 × S => ((x.1, p.2), x.2)) ⁻¹' D) :=
          measurableSet_preimage_eval hD p.2
        have hEq : (fun x : ℝ≥0 × S => (Set.indicator D fun _ => c) ((x.1, p.2), x.2)) =
            Set.indicator ((fun x : ℝ≥0 × S => ((x.1, p.2), x.2)) ⁻¹' D) (fun _ => c) := by
          funext x
          rfl
        rw [hEq, setLIntegral_indicator hpre (fun _ => c), setLIntegral_const]
        dsimp only [preimageMeasure]
        rw [Set.inter_comm]
      rw [hfun]
      exact (hG D hD).const_mul c
    · intro f g _ hf hg ihf ihg
      have hfun : (fun p : ℝ≥0 × Ω => ∫⁻ x in Set.Ioc 0 p.1 ×ˢ B,
            (f + g) ((x.1, p.2), x.2) ∂ξ p.2) =
          fun p : ℝ≥0 × Ω =>
            (∫⁻ x in Set.Ioc 0 p.1 ×ˢ B, f ((x.1, p.2), x.2) ∂ξ p.2) +
            (∫⁻ x in Set.Ioc 0 p.1 ×ˢ B, g ((x.1, p.2), x.2) ∂ξ p.2) := by
        funext p
        exact lintegral_add_left (measurable_comp_eval hf p.2) _
      rw [hfun]
      exact ihf.add ihg
    · intro f hf hmono ihf
      have hfun : (fun p : ℝ≥0 × Ω => ∫⁻ x in Set.Ioc 0 p.1 ×ˢ B,
            (fun q => ⨆ n, f n q) ((x.1, p.2), x.2) ∂ξ p.2) =
          fun p : ℝ≥0 × Ω => ⨆ n,
            ∫⁻ x in Set.Ioc 0 p.1 ×ˢ B, f n ((x.1, p.2), x.2) ∂ξ p.2 := by
        funext p
        have hsup : (fun x : ℝ≥0 × S => (fun q => ⨆ n, f n q) ((x.1, p.2), x.2)) =
            fun x => ⨆ n, f n ((x.1, p.2), x.2) := by
          funext x
          rfl
        rw [hsup]
        exact lintegral_iSup (fun n => measurable_comp_eval (hf n) p.2)
          (fun m n hmn x => hmono hmn _)
      rw [hfun]
      exact Measurable.iSup ihf
  have hEq : (fun p : ℝ≥0 × Ω => weightedMeasure V ξ p.2 (Set.Ioc 0 p.1 ×ˢ B)) =
      fun p : ℝ≥0 × Ω => ∫⁻ x in Set.Ioc 0 p.1 ×ˢ B, W ((x.1, p.2), x.2) ∂ξ p.2 := by
    funext p
    rw [weightedMeasure, withDensity_apply _ (measurableSet_Ioc.prod hB)]
  rw [hEq]
  exact hWmeas

/-- [kallenberg2021], Lemma 10.22 (i), first part: for a predictable random measure `ξ` and a
predictable process `V ≥ 0` on `(0, ∞) × S`, the processes `(V · ξ)_t B` are predictable, with
values in `[0, ∞]`, for every measurable `B`, bounded or not. -/
theorem measurable_predictable_weightedMeasure {Ω S : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure (ℝ≥0 × S)}
    (hξ : IsMarkedRandomMeasure ξ) (hpred : IsPredictableMeasure 𝓕 ξ) {V : ℝ≥0 → Ω → S → ℝ≥0∞}
    (hV : IsPredictableOnMarks 𝓕 V) {B : Set S} (hB : MeasurableSet B) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ weightedMeasure V ξ p.2 (Set.Ioc 0 p.1 ×ˢ B) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  have hEq : (fun p : ℝ≥0 × Ω => weightedMeasure V ξ p.2 (Set.Ioc 0 p.1 ×ˢ B)) =
      fun p : ℝ≥0 × Ω => ⨆ n,
        weightedMeasure V ξ p.2 (Set.Ioc 0 p.1 ×ˢ (B ∩ LocalizedSpace.seq S n)) := by
    funext p
    have hmono : Monotone fun n =>
        Set.Ioc 0 p.1 ×ˢ (B ∩ LocalizedSpace.seq S n) := by
      intro m n hmn
      exact Set.prod_mono subset_rfl (fun x hx => ⟨hx.1, LocalizedSpace.monotone_seq hmn hx.2⟩)
    have hunion : (⋃ n, Set.Ioc 0 p.1 ×ˢ (B ∩ LocalizedSpace.seq S n)) =
        Set.Ioc 0 p.1 ×ˢ B := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_prod]
      constructor
      · rintro ⟨n, h1, h2, _⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨n, hn⟩ :=
          LocalizedSpace.exists_subset_seq (Bornology.isBounded_singleton (x := x.2))
        exact ⟨n, h1, h2, hn (Set.mem_singleton x.2)⟩
    rw [← hunion]
    exact hmono.measure_iUnion
  rw [hEq]
  refine Measurable.iSup fun n => ?_
  exact measurable_weightedMeasure_Ioc_bounded hξ hpred hV
    (hB.inter (LocalizedSpace.measurableSet_seq n))
    ((LocalizedSpace.isBounded_seq n).subset Set.inter_subset_right)

end WeightedMeasureIoc

section WeightedMeasureOmega

variable {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] {𝓕 : Filtration ℝ≥0 m}

private noncomputable def preimageMeasureOmega [Bornology S] (ξ : Ω → Measure (ℝ≥0 × S))
    (A : Set (ℝ≥0 × S)) (D : Set ((ℝ≥0 × Ω) × S)) (ω : Ω) : ℝ≥0∞ :=
  ξ ω (A ∩ (fun x : ℝ≥0 × S => ((x.1, ω), x.2)) ⁻¹' D)

private lemma measurable_preimageMeasureOmega [Bornology S] {ξ : Ω → Measure (ℝ≥0 × S)}
    (hξ : IsMarkedRandomMeasure ξ) {A : Set (ℝ≥0 × S)} (hA : MeasurableSet A)
    (hbA : Bornology.IsBounded A) :
    ∀ D, MeasurableSet[𝓕.predictable.prod inferInstance] D →
      Measurable (preimageMeasureOmega ξ A D) := by
  classical
  let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  intro D hD
  induction D, hD using MeasurableSpace.induction_on_inter
    (prodGen_eq (𝓕 := 𝓕) (S := S))
    (IsPiSystem.prod (isPiSystem_predGen 𝓕) MeasurableSpace.isPiSystem_measurableSet) with
  | empty =>
      have hzero : preimageMeasureOmega ξ A ∅ = fun _ : Ω => 0 := by
        funext ω
        simp [preimageMeasureOmega]
      rw [hzero]
      exact measurable_const
  | basic D hDmem =>
      rcases hDmem with ⟨C, hC, B', hB', rfl⟩
      rcases hC with ⟨F, hF, rfl⟩ | ⟨u, F, hF, rfl⟩
      · have hzero : preimageMeasureOmega ξ A (({⊥} ×ˢ F) ×ˢ B') = fun _ : Ω => 0 := by
          funext ω
          simp only [preimageMeasureOmega]
          have hsub : A ∩ (fun x : ℝ≥0 × S => ((x.1, ω), x.2)) ⁻¹'
                (({⊥} ×ˢ F) ×ˢ B') ⊆ ({0} ×ˢ (Set.univ : Set S)) := by
            rintro x ⟨_, ⟨⟨hx1, _⟩, _⟩⟩
            exact ⟨hx1, trivial⟩
          exact measure_mono_null hsub (hξ.measure_zero ω)
        rw [hzero]
        exact measurable_const
      · have hFm : MeasurableSet F := 𝓕.le u F hF
        have hg : Measurable fun ω : Ω => ξ ω (A ∩ (Set.Ioi u ×ˢ B')) :=
          (Measure.measurable_coe (hA.inter (measurableSet_Ioi.prod hB'))).comp hξ.measurable
        have hmeas : Measurable fun ω : Ω =>
            ξ ω (A ∩ (fun x : ℝ≥0 × S => ((x.1, ω), x.2)) ⁻¹' ((Set.Ioi u ×ˢ F) ×ˢ B')) := by
          have hfun : (fun ω : Ω => ξ ω (A ∩
                (fun x : ℝ≥0 × S => ((x.1, ω), x.2)) ⁻¹' ((Set.Ioi u ×ˢ F) ×ˢ B'))) =
              fun ω => if ω ∈ F then ξ ω (A ∩ (Set.Ioi u ×ˢ B')) else 0 := by
            funext ω
            by_cases hω : ω ∈ F
            · have hpre : (fun x : ℝ≥0 × S => ((x.1, ω), x.2)) ⁻¹'
                  ((Set.Ioi u ×ˢ F) ×ˢ B') = Set.Ioi u ×ˢ B' := by
                ext x
                simp [hω]
              rw [hpre]
              simp [hω]
            · have hpre : (fun x : ℝ≥0 × S => ((x.1, ω), x.2)) ⁻¹'
                  ((Set.Ioi u ×ˢ F) ×ˢ B') = ∅ := by
                ext x
                simp [hω]
              rw [hpre, Set.inter_empty, measure_empty]
              simp [hω]
          rw [hfun]
          exact Measurable.ite hFm hg measurable_const
        exact hmeas
  | compl D hDm ih =>
      have hcompl : preimageMeasureOmega ξ A Dᶜ =
          fun ω : Ω => ξ ω A - preimageMeasureOmega ξ A D ω := by
        funext ω
        simp only [preimageMeasureOmega]
        have hpre : MeasurableSet ((fun x : ℝ≥0 × S => ((x.1, ω), x.2)) ⁻¹' D) :=
          measurableSet_preimage_eval hDm ω
        have hdiff : A ∩ (fun x : ℝ≥0 × S => ((x.1, ω), x.2)) ⁻¹' Dᶜ =
            A \ (A ∩ (fun x : ℝ≥0 × S => ((x.1, ω), x.2)) ⁻¹' D) := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_sdiff]
          tauto
        rw [hdiff]
        have hfin : ξ ω (A ∩ (fun x : ℝ≥0 × S => ((x.1, ω), x.2)) ⁻¹' D) ≠ ∞ :=
          ne_of_lt ((hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded
            (hbA.subset Set.inter_subset_left))
        exact measure_sdiff Set.inter_subset_left (hA.inter hpre).nullMeasurableSet hfin
      rw [hcompl]
      exact ((Measure.measurable_coe hA).comp hξ.measurable).sub ih
  | iUnion f hfd hfm ih =>
      have hunion : preimageMeasureOmega ξ A (⋃ i, f i) =
          fun ω : Ω => ∑' i, preimageMeasureOmega ξ A (f i) ω := by
        funext ω
        simp only [preimageMeasureOmega]
        have hpre : A ∩ (fun x : ℝ≥0 × S => ((x.1, ω), x.2)) ⁻¹' (⋃ i, f i) =
            ⋃ i, A ∩ (fun x : ℝ≥0 × S => ((x.1, ω), x.2)) ⁻¹' f i := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion]
          tauto
        rw [hpre]
        refine measure_iUnion ?_ ?_
        · intro i j hij
          refine Set.disjoint_left.mpr ?_
          intro x hx
          have hxi : x ∈ (fun x : ℝ≥0 × S => ((x.1, ω), x.2)) ⁻¹' f i := hx.2
          intro hxj
          exact Set.disjoint_left.mp (hfd hij) hxi hxj.2
        · intro i
          exact hA.inter (measurableSet_preimage_eval (hfm i) ω)
      rw [hunion]
      exact Measurable.tsum ih

private lemma measurable_weightedMeasure_apply_bounded [Bornology S]
    {ξ : Ω → Measure (ℝ≥0 × S)} (hξ : IsMarkedRandomMeasure ξ)
    {V : ℝ≥0 → Ω → S → ℝ≥0∞} (hV : IsPredictableOnMarks 𝓕 V)
    {A : Set (ℝ≥0 × S)} (hA : MeasurableSet A) (hbA : Bornology.IsBounded A) :
    Measurable fun ω : Ω => weightedMeasure V ξ ω A := by
  let W : ((ℝ≥0 × Ω) × S) → ℝ≥0∞ := fun q => V q.1.1 q.1.2 q.2
  have hW : Measurable[𝓕.predictable.prod inferInstance] W := hV
  have hG := measurable_preimageMeasureOmega (𝓕 := 𝓕) hξ hA hbA
  have hmeas : Measurable fun ω : Ω => ∫⁻ x in A, W ((x.1, ω), x.2) ∂ξ ω := by
    refine @Measurable.ennreal_induction ((ℝ≥0 × Ω) × S) (𝓕.predictable.prod inferInstance)
      (motive := fun W => Measurable fun ω : Ω =>
        ∫⁻ x in A, W ((x.1, ω), x.2) ∂ξ ω) ?_ ?_ ?_ W hW
    · intro c D hD
      have hfun : (fun ω : Ω => ∫⁻ x in A,
            (Set.indicator D fun _ => c) ((x.1, ω), x.2) ∂ξ ω) =
          fun ω : Ω => c * preimageMeasureOmega ξ A D ω := by
        funext ω
        have hpre : MeasurableSet ((fun x : ℝ≥0 × S => ((x.1, ω), x.2)) ⁻¹' D) :=
          measurableSet_preimage_eval hD ω
        have hEq : (fun x : ℝ≥0 × S => (Set.indicator D fun _ => c) ((x.1, ω), x.2)) =
            Set.indicator ((fun x : ℝ≥0 × S => ((x.1, ω), x.2)) ⁻¹' D) (fun _ => c) := by
          funext x
          rfl
        rw [hEq, setLIntegral_indicator hpre (fun _ => c), setLIntegral_const]
        dsimp only [preimageMeasureOmega]
        rw [Set.inter_comm]
      rw [hfun]
      exact (hG D hD).const_mul c
    · intro f g _ hf hg ihf ihg
      have hfun : (fun ω : Ω => ∫⁻ x in A, (f + g) ((x.1, ω), x.2) ∂ξ ω) =
          fun ω : Ω =>
            (∫⁻ x in A, f ((x.1, ω), x.2) ∂ξ ω) +
            (∫⁻ x in A, g ((x.1, ω), x.2) ∂ξ ω) := by
        funext ω
        exact lintegral_add_left (measurable_comp_eval hf ω) _
      rw [hfun]
      exact ihf.add ihg
    · intro f hf hmono ihf
      have hfun : (fun ω : Ω => ∫⁻ x in A,
            (fun q => ⨆ n, f n q) ((x.1, ω), x.2) ∂ξ ω) =
          fun ω : Ω => ⨆ n, ∫⁻ x in A, f n ((x.1, ω), x.2) ∂ξ ω := by
        funext ω
        have hsup : (fun x : ℝ≥0 × S => (fun q => ⨆ n, f n q) ((x.1, ω), x.2)) =
            fun x => ⨆ n, f n ((x.1, ω), x.2) := by
          funext x
          rfl
        rw [hsup]
        exact lintegral_iSup (fun n => measurable_comp_eval (hf n) ω)
          (fun m n hmn x => hmono hmn _)
      rw [hfun]
      exact Measurable.iSup ihf
  have hEq : (fun ω : Ω => weightedMeasure V ξ ω A) =
      fun ω : Ω => ∫⁻ x in A, W ((x.1, ω), x.2) ∂ξ ω := by
    funext ω
    rw [weightedMeasure, withDensity_apply _ hA]
  rw [hEq]
  exact hmeas

private lemma measurable_weightedMeasure_apply [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure (ℝ≥0 × S)} (hξ : IsMarkedRandomMeasure ξ)
    {V : ℝ≥0 → Ω → S → ℝ≥0∞} (hV : IsPredictableOnMarks 𝓕 V)
    {A : Set (ℝ≥0 × S)} (hA : MeasurableSet A) :
    Measurable fun ω : Ω => weightedMeasure V ξ ω A := by
  let L : ℕ → Set (ℝ≥0 × S) := fun n =>
    Set.Icc 0 (n : ℝ≥0) ×ˢ LocalizedSpace.seq S n
  have hLmeas : ∀ n, MeasurableSet (L n) := fun n =>
    measurableSet_Icc.prod (LocalizedSpace.measurableSet_seq n)
  have hLbdd : ∀ n, Bornology.IsBounded (L n) := fun n =>
    (isBounded_Icc_nnreal 0 (n : ℝ≥0)).prod (LocalizedSpace.isBounded_seq n)
  have hmono : Monotone fun n => A ∩ L n := by
    intro m n hmn
    refine Set.inter_subset_inter subset_rfl ?_
    intro x ⟨hx1, hx2⟩
    exact ⟨⟨hx1.1, hx1.2.trans (by exact_mod_cast hmn)⟩,
      LocalizedSpace.monotone_seq hmn hx2⟩
  have hunion : (⋃ n, A ∩ L n) = A := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨_, hxA, _⟩
      exact hxA
    · intro hxA
      obtain ⟨n1, hn1⟩ := exists_nat_ge (x.1 : ℝ)
      have hn1' : x.1 ≤ (n1 : ℝ≥0) := by
        rw [← NNReal.coe_le_coe]
        simpa using hn1
      obtain ⟨n2, hn2⟩ :=
        LocalizedSpace.exists_subset_seq (Bornology.isBounded_singleton (x := x.2))
      refine ⟨max n1 n2, hxA, ?_, ?_⟩
      · exact ⟨zero_le, hn1'.trans (by exact_mod_cast le_max_left n1 n2)⟩
      · exact LocalizedSpace.monotone_seq (le_max_right n1 n2) (hn2 (Set.mem_singleton x.2))
  have hEq : (fun ω : Ω => weightedMeasure V ξ ω A) =
      fun ω : Ω => ⨆ n, weightedMeasure V ξ ω (A ∩ L n) := by
    funext ω
    conv_lhs => rw [← hunion]
    exact hmono.measure_iUnion
  rw [hEq]
  exact Measurable.iSup fun n =>
    measurable_weightedMeasure_apply_bounded hξ hV (hA.inter (hLmeas n))
      ((hLbdd n).subset Set.inter_subset_right)

private lemma measurable_weightedMeasure_map [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure (ℝ≥0 × S)} (hξ : IsMarkedRandomMeasure ξ)
    {V : ℝ≥0 → Ω → S → ℝ≥0∞} (hV : IsPredictableOnMarks 𝓕 V) :
    Measurable fun ω : Ω => weightedMeasure V ξ ω :=
  Measure.measurable_of_measurable_coe _ fun _ hA =>
    measurable_weightedMeasure_apply hξ hV hA

end WeightedMeasureOmega

/-- [kallenberg2021], Lemma 10.22 (i), second part: if moreover `V · ξ` is finite on the sets
`(0, t] × B`, `B` bounded, then it is a predictable random measure on `(0, ∞) × S`. This finiteness
is a hypothesis here. -/
theorem isPredictableMeasure_weightedMeasure {Ω S : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure (ℝ≥0 × S)}
    (hξ : IsMarkedRandomMeasure ξ) (hpred : IsPredictableMeasure 𝓕 ξ) {V : ℝ≥0 → Ω → S → ℝ≥0∞}
    (hV : IsPredictableOnMarks 𝓕 V)
    (hfin : ∀ ω (t : ℝ≥0) B, MeasurableSet B → Bornology.IsBounded B →
      weightedMeasure V ξ ω (Set.Ioc 0 t ×ˢ B) < ∞) :
    IsMarkedRandomMeasure (weightedMeasure V ξ) ∧ IsPredictableMeasure 𝓕 (weightedMeasure V ξ) := by
  have hmeasure_zero : ∀ ω, weightedMeasure V ξ ω ({0} ×ˢ Set.univ) = 0 := by
    intro ω
    rw [weightedMeasure, withDensity_apply _ ((measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ)]
    exact setLIntegral_measure_zero _ _ (hξ.measure_zero ω)
  have hbounded : ∀ ω, (weightedMeasure V ξ ω).IsBoundedlyFinite := by
    intro ω
    rw [Measure.isBoundedlyFinite_iff_measurable]
    intro B hB hbB
    obtain ⟨hb1, hb2⟩ := (Bornology.isBounded_image_fst_and_snd (s := B)).mpr hbB
    obtain ⟨t, ht⟩ := exists_Icc_of_isBounded_nnreal hb1
    obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq hb2
    have hKmeas : MeasurableSet (LocalizedSpace.seq S n) := LocalizedSpace.measurableSet_seq n
    have hKbdd : Bornology.IsBounded (LocalizedSpace.seq S n) := LocalizedSpace.isBounded_seq n
    have hsub : B ⊆ Set.Icc 0 t ×ˢ LocalizedSpace.seq S n := by
      intro x hx
      exact ⟨ht ⟨x, hx, rfl⟩, hn ⟨x, hx, rfl⟩⟩
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    have hdecomp : Set.Icc 0 t ×ˢ LocalizedSpace.seq S n =
        (Set.Ioc 0 t ×ˢ LocalizedSpace.seq S n) ∪
          ({0} ×ˢ LocalizedSpace.seq S n) := by
      ext x
      simp only [Set.mem_prod, Set.mem_union, Set.mem_Ioc, Set.mem_Icc,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨h0, ht'⟩, hK⟩
        rcases eq_or_lt_of_le h0 with h | h
        · exact Or.inr ⟨h.symm, hK⟩
        · exact Or.inl ⟨⟨h, ht'⟩, hK⟩
      · rintro (⟨⟨h0, ht'⟩, hK⟩ | ⟨h0, hK⟩)
        · exact ⟨⟨le_of_lt h0, ht'⟩, hK⟩
        · exact ⟨⟨le_of_eq h0.symm, by rw [h0]; exact zero_le⟩, hK⟩
    rw [hdecomp, measure_union]
    · have hzeroK : weightedMeasure V ξ ω ({0} ×ˢ LocalizedSpace.seq S n) = 0 :=
        measure_mono_null (Set.prod_mono subset_rfl (Set.subset_univ _)) (hmeasure_zero ω)
      rw [hzeroK, add_zero]
      exact hfin ω t (LocalizedSpace.seq S n) hKmeas hKbdd
    · refine Set.disjoint_left.mpr ?_
      intro x hx1 hx2
      exact (ne_of_gt hx1.1.1) hx2.1
    · exact (measurableSet_singleton (0 : ℝ≥0)).prod hKmeas
  have hMarked : IsMarkedRandomMeasure (weightedMeasure V ξ) :=
    { measurable := measurable_weightedMeasure_map hξ hV
      measure_zero := hmeasure_zero
      isBoundedlyFinite := hbounded }
  have hPred : IsPredictableMeasure 𝓕 (weightedMeasure V ξ) := by
    intro B hB hbB
    have hmeas := measurable_predictable_weightedMeasure hξ hpred hV hB
    change StronglyMeasurable[𝓕.predictable]
      (fun p : ℝ≥0 × Ω => (weightedMeasure V ξ p.2 (Set.Ioc 0 p.1 ×ˢ B)).toReal)
    exact (hmeas.ennreal_toReal).stronglyMeasurable
  exact ⟨hMarked, hPred⟩

section ExistsWeightedMeasureTop

private noncomputable def geomTime (n : ℕ) : ℝ≥0 := ((2 : ℝ≥0)⁻¹) ^ n

private noncomputable def geomWeight (n : ℕ) : ℝ≥0∞ := (geomTime n : ℝ≥0∞)

private noncomputable def unitAtomsMeasure : Measure (ℝ≥0 × Unit) :=
  Measure.sum fun n : ℕ => geomWeight n • Measure.dirac (geomTime n, ())

private noncomputable def invTimeWeight (t : ℝ≥0) : ℝ≥0∞ :=
  if t = 0 then 0 else (t : ℝ≥0∞)⁻¹

private lemma geomTime_pos (n : ℕ) : 0 < geomTime n := by
  unfold geomTime
  exact pow_pos (by norm_num) n

private lemma geomTime_ne_zero (n : ℕ) : geomTime n ≠ 0 :=
  ne_of_gt (geomTime_pos n)

private lemma geomWeight_mul_invTimeWeight (n : ℕ) :
    geomWeight n * invTimeWeight (geomTime n) = 1 := by
  have hne : geomTime n ≠ 0 := geomTime_ne_zero n
  have hne' : (geomTime n : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hne
  simp only [geomWeight, invTimeWeight, hne, ite_false]
  exact ENNReal.mul_inv_cancel hne' ENNReal.coe_ne_top

private lemma invTimeWeight_lt_top (t : ℝ≥0) : invTimeWeight t < ∞ := by
  unfold invTimeWeight
  split_ifs with ht
  · exact ENNReal.zero_lt_top
  · rw [ENNReal.inv_lt_top]
    exact ENNReal.coe_pos.mpr (bot_lt_iff_ne_bot.mpr ht)

private lemma measurable_invTimeWeight : Measurable invTimeWeight := by
  classical
  unfold invTimeWeight
  have hcoe : Measurable (fun t : ℝ≥0 => (t : ℝ≥0∞)) := measurable_coe_nnreal_ennreal
  exact Measurable.ite (measurableSet_singleton 0) measurable_const hcoe.inv

private lemma isFiniteMeasure_unitAtomsMeasure : IsFiniteMeasure unitAtomsMeasure := by
  constructor
  rw [unitAtomsMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ n : ℕ,
      (geomWeight n • Measure.dirac (geomTime n, ())) Set.univ = geomWeight n := by
    intro n
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  simp_rw [hterm]
  have hgeom : (fun n : ℕ => geomWeight n) = fun n : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ n := by
    funext n
    simp only [geomWeight, geomTime, ENNReal.coe_pow]
    norm_num
  rw [hgeom]
  exact tsum_geometric_lt_top.mpr (by norm_num)

private lemma unitAtomsMeasure_zero :
    unitAtomsMeasure ({0} ×ˢ (Set.univ : Set Unit)) = 0 := by
  rw [unitAtomsMeasure, Measure.sum_apply _ ((measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ)]
  rw [ENNReal.tsum_eq_zero]
  intro n
  rw [Measure.smul_apply, smul_eq_mul]
  have hnot : (geomTime n, ()) ∉ ({0} ×ˢ (Set.univ : Set Unit)) := by
    simp [geomTime_ne_zero n]
  rw [Measure.dirac_apply' _ ((measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ)]
  simp [hnot]

private lemma measurable_unitAtomsMeasure_Ioc (B : Set Unit) :
    Measurable fun t : ℝ≥0 => unitAtomsMeasure (Set.Ioc 0 t ×ˢ B) := by
  classical
  by_cases hB : () ∈ B
  · have hBuniv : B = Set.univ := by
      ext x
      cases x
      simp [hB]
    subst hBuniv
    have hEq : (fun t : ℝ≥0 => unitAtomsMeasure (Set.Ioc 0 t ×ˢ (Set.univ : Set Unit))) =
        fun t : ℝ≥0 => ∑' n : ℕ, geomWeight n *
          Set.indicator (Set.Ici (geomTime n)) (fun _ => (1 : ℝ≥0∞)) t := by
      funext t
      rw [unitAtomsMeasure, Measure.sum_apply _ (measurableSet_Ioc.prod MeasurableSet.univ)]
      congr 1
      funext n
      rw [Measure.smul_apply, smul_eq_mul]
      have hdirac : (Measure.dirac (geomTime n, ()))
          (Set.Ioc 0 t ×ˢ (Set.univ : Set Unit)) =
          Set.indicator (Set.Ici (geomTime n)) (fun _ => (1 : ℝ≥0∞)) t := by
        rw [Measure.dirac_apply _ _]
        by_cases hle : geomTime n ≤ t
        · have hmem : (geomTime n, ()) ∈ Set.Ioc 0 t ×ˢ (Set.univ : Set Unit) :=
            ⟨⟨geomTime_pos n, hle⟩, trivial⟩
          simp [hmem, Set.indicator, hle]
        · have hnot : (geomTime n, ()) ∉ Set.Ioc 0 t ×ˢ (Set.univ : Set Unit) := by
            intro hmem
            exact hle hmem.1.2
          simp [hnot, Set.indicator, hle]
      rw [hdirac]
    rw [hEq]
    exact Measurable.tsum fun n =>
      (Measurable.indicator measurable_const measurableSet_Ici).const_mul (geomWeight n)
  · have hBempty : B = ∅ := by
      ext x
      cases x
      simp [hB]
    subst hBempty
    simp only [Set.prod_empty, measure_empty]
    exact measurable_const

private lemma tsum_ite_Ici_one_eq_top (N : ℕ) :
    (∑' n : ℕ, if N ≤ n then (1 : ℝ≥0∞) else 0) = ⊤ := by
  have hIci : (fun n : ℕ => if N ≤ n then (1 : ℝ≥0∞) else 0) =
      (Set.Ici N).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext n
    simp [Set.indicator, Set.mem_Ici]
  rw [hIci, ← tsum_subtype (Set.Ici N) (fun _ : ℕ => (1 : ℝ≥0∞))]
  have : Infinite {n : ℕ // N ≤ n} :=
    Infinite.of_injective
      (fun k : ℕ => (⟨N + k, Nat.le_add_right N k⟩ : {n : ℕ // N ≤ n}))
      (fun a b h => Nat.add_left_cancel (Subtype.ext_iff.mp h))
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

private lemma unitAtomsMeasure_weighted_Ioc_eq_top (t : ℝ≥0) (ht : 0 < t) :
    unitAtomsMeasure.withDensity (fun x : ℝ≥0 × Unit => invTimeWeight x.1)
      (Set.Ioc 0 t ×ˢ (Set.univ : Set Unit)) = ⊤ := by
  have hinv_prod : Measurable fun x : ℝ≥0 × Unit => invTimeWeight x.1 :=
    measurable_invTimeWeight.comp measurable_fst
  have hν : unitAtomsMeasure.withDensity (fun x : ℝ≥0 × Unit => invTimeWeight x.1) =
      Measure.sum fun n : ℕ => Measure.dirac (geomTime n, ()) := by
    rw [unitAtomsMeasure, withDensity_sum]
    refine congr_arg Measure.sum (funext fun n => ?_)
    rw [withDensity_smul_measure, dirac_withDensity' hinv_prod (geomTime n, ())]
    rw [smul_smul, geomWeight_mul_invTimeWeight n, one_smul]
  rw [hν, Measure.sum_apply _ (measurableSet_Ioc.prod MeasurableSet.univ)]
  have hN : ∃ N : ℕ, ∀ n ≥ N, geomTime n ≤ t := by
    have htend := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (2 : ℝ≥0)⁻¹ < 1)
    have hev : ∀ᶠ n in atTop, geomTime n < t := by
      simpa only [geomTime] using htend.eventually (Iio_mem_nhds ht)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact ⟨N, fun n hn => (hN n hn).le⟩
  obtain ⟨N, hN⟩ := hN
  have hterm_ge : ∀ n : ℕ, (if N ≤ n then (1 : ℝ≥0∞) else 0) ≤
      (Measure.dirac (geomTime n, ()))
        (Set.Ioc 0 t ×ˢ (Set.univ : Set Unit)) := by
    intro n
    rw [Measure.dirac_apply _ _]
    by_cases hn : N ≤ n
    · have hmem : (geomTime n, ()) ∈ Set.Ioc 0 t ×ˢ (Set.univ : Set Unit) :=
        ⟨⟨geomTime_pos n, hN n hn⟩, trivial⟩
      simp [hmem, hn]
    · simp [hn]
  rw [eq_top_iff]
  calc (⊤ : ℝ≥0∞) = ∑' n : ℕ, if N ≤ n then (1 : ℝ≥0∞) else 0 :=
        (tsum_ite_Ici_one_eq_top N).symm
    _ ≤ ∑' n : ℕ, (Measure.dirac (geomTime n, ()))
          (Set.Ioc 0 t ×ˢ (Set.univ : Set Unit)) := ENNReal.tsum_le_tsum hterm_ge

/-- [kallenberg2021], Lemma 10.22 (i): the finiteness in `isPredictableMeasure_weightedMeasure`
can fail for a finite `V`. With one mark, for every filtration, there are a predictable random
measure `ξ` and a predictable process `V` with finite values such that `V · ξ` is infinite on every
`(0, t]`, `t > 0`. -/
theorem exists_weightedMeasure_eq_top {Ω : Type*} {m : MeasurableSpace Ω}
    (𝓕 : Filtration ℝ≥0 m) :
    ∃ (ξ : Ω → Measure (ℝ≥0 × Unit)) (V : ℝ≥0 → Ω → Unit → ℝ≥0∞), IsMarkedRandomMeasure ξ ∧
      IsPredictableMeasure 𝓕 ξ ∧
      IsPredictableOnMarks 𝓕 V ∧ (∀ t ω s, V t ω s < ∞) ∧
        ∀ ω (t : ℝ≥0), 0 < t → weightedMeasure V ξ ω (Set.Ioc 0 t ×ˢ Set.univ) = ∞ := by
  have : IsFiniteMeasure unitAtomsMeasure := isFiniteMeasure_unitAtomsMeasure
  let ξ : Ω → Measure (ℝ≥0 × Unit) := fun _ => unitAtomsMeasure
  let V : ℝ≥0 → Ω → Unit → ℝ≥0∞ := fun t _ _ => invTimeWeight t
  refine ⟨ξ, V, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨measurable_const, ?_, ?_⟩
    · intro ω
      exact unitAtomsMeasure_zero
    · intro ω
      dsimp only [ξ]
      exact inferInstance
  · intro B hB hbB
    have hg : Measurable fun t : ℝ≥0 => (unitAtomsMeasure (Set.Ioc 0 t ×ˢ B)).toReal :=
      (measurable_unitAtomsMeasure_Ioc B).ennreal_toReal
    have hstrong : StronglyMeasurable[𝓕.predictable]
        (fun p : ℝ≥0 × Ω => (unitAtomsMeasure (Set.Ioc 0 p.1 ×ˢ B)).toReal) :=
      stronglyMeasurable_deterministic hg
    have hEq : Function.uncurry (markProcess ξ B) =
        fun p : ℝ≥0 × Ω => (unitAtomsMeasure (Set.Ioc 0 p.1 ×ˢ B)).toReal := by
      funext p
      change (markProcess ξ B p.1 p.2) = _
      simp [markProcess, ξ]
    change StronglyMeasurable[𝓕.predictable] (Function.uncurry (markProcess ξ B))
    rw [hEq]
    exact hstrong
  · let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    have hfst : Measurable (fun q : (ℝ≥0 × Ω) × Unit => q.1.1) :=
      (measurable_fst_predictable 𝓕).comp measurable_fst
    change Measurable[𝓕.predictable.prod inferInstance]
      (fun q : (ℝ≥0 × Ω) × Unit => invTimeWeight q.1.1)
    exact measurable_invTimeWeight.comp hfst
  · intro t ω s
    exact invTimeWeight_lt_top t
  · intro ω t ht
    change unitAtomsMeasure.withDensity (fun x : ℝ≥0 × Unit => invTimeWeight x.1)
      (Set.Ioc 0 t ×ˢ (Set.univ : Set Unit)) = ⊤
    exact unitAtomsMeasure_weighted_Ioc_eq_top t ht

end ExistsWeightedMeasureTop

/-- [kallenberg2021], Lemma 10.22 (ii): for a predictable process `V ≥ 0` on `ℝ₊ × S` and a
predictable process `ρ` whose values are measures on `S`, that is a kernel from `ℝ₊ × Ω` with its
predictable σ-field to `S`, the process `Y_t = ∫ V_{t,s} ρ_t(ds)` is predictable. The kernel is
s-finite. -/
theorem measurable_predictable_lintegral_kernel {Ω S : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S]
    {ρ : Kernel[𝓕.predictable] (ℝ≥0 × Ω) S} [IsSFiniteKernel ρ]
    {V : ℝ≥0 → Ω → S → ℝ≥0∞} (hV : IsPredictableOnMarks 𝓕 V) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ ∫⁻ s, V p.1 p.2 s ∂ρ p := by
  let f : (ℝ≥0 × Ω) → S → ℝ≥0∞ := fun p s => V p.1 p.2 s
  have hf : Measurable[𝓕.predictable.prod inferInstance] (Function.uncurry f) := hV
  let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  exact Measurable.lintegral_kernel_prod_right (κ := ρ) hf

end Kallenberg.Internal.Compensator
