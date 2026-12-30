/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.Internal.Discounted.PointCompensator
public import Kallenberg.Compensator.RandomMeasures

/-! # Auxiliary results: adapted pairs, before 10.24

Lemmas for the proofs of the statements of `Kallenberg.Compensator.Discounted`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Discounted

section Checks

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S] {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}

omit [IsProbabilityMeasure P] in
/-- The source of a compensator is adapted. -/
private lemma node_adapted_of_isCompensator {X A : ℝ≥0 → Ω → ℝ} (hcomp : IsCompensator 𝓕 P X A) :
    Adapted 𝓕 X := by
  intro t
  have hXA : StronglyMeasurable[𝓕 t] (fun ω => X t ω - A t ω) :=
    hcomp.isLocalMartingale.stronglyAdapted t
  have hA : StronglyMeasurable[𝓕 t] (A t) :=
    hcomp.isPredictable.stronglyAdapted t
  have hX : StronglyMeasurable[𝓕 t] (X t) := by
    have h := hXA.add hA
    have hfun : ((fun ω => X t ω - A t ω) + A t) = X t := by
      funext ω
      exact sub_add_cancel (X t ω) (A t ω)
    rwa [hfun] at h
  exact hX.measurable

/-- The single point measure of an adapted pair is measurable as a map to `Measure`. -/
private lemma node_measurable_singlePointMeasure
    (hadapt : ∀ (t : ℝ≥0) (B : Set S), MeasurableSet B → MeasurableSet[𝓕 t] {ω | τ ω ≤ t ∧ χ ω ∈ B}) :
    Measurable (singlePointMeasure τ χ) := by
  have hτ_le : ∀ t : ℝ≥0, MeasurableSet[m] {ω | τ ω ≤ (t : WithTop ℝ≥0)} := by
    intro t
    have h := hadapt t Set.univ MeasurableSet.univ
    have heq : {ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ (Set.univ : Set S)} =
        {ω | τ ω ≤ (t : WithTop ℝ≥0)} := by
      ext ω; simp
    rw [heq] at h
    exact (𝓕.le t) _ h
  have hτlt : MeasurableSet[m] {ω | τ ω < ⊤} := by
    have hUn : {ω | τ ω < ⊤} = ⋃ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro h
        obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, τ ω = r := by
          cases hω : τ ω with
          | top => exact absurd hω (ne_of_lt h)
          | coe r => exact ⟨r, rfl⟩
        refine ⟨⌈r⌉₊, ?_⟩
        rw [hr]
        exact WithTop.coe_le_coe.mpr (Nat.le_ceil r)
      · rintro ⟨n, hn⟩
        exact lt_of_le_of_lt hn (WithTop.coe_lt_top _)
    rw [hUn]
    exact MeasurableSet.iUnion fun n => hτ_le n
  let s : Set Ω := {ω | τ ω < ⊤}
  have hτ_sub : Measurable (fun ω : s => (τ ω).untopD 0) := by
    refine measurable_of_Iic fun t => ?_
    rw [MeasurableSpace.measurableSet_comap]
    refine ⟨{ω | τ ω ≤ (t : WithTop ℝ≥0)}, hτ_le t, ?_⟩
    ext ⟨ω, hω⟩
    change (τ ω ≤ (t : WithTop ℝ≥0)) ↔ ((τ ω).untopD 0 ≤ t)
    constructor
    · intro hle
      have hx : (((τ ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) = τ ω := coe_untopD_of_lt_top hω
      rw [← hx] at hle
      exact WithTop.coe_le_coe.mp hle
    · intro hle
      have hx : (((τ ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) = τ ω := coe_untopD_of_lt_top hω
      rw [← hx]
      exact WithTop.coe_le_coe.mpr hle
  have hχ_sub : Measurable (fun ω : s => χ ω) := by
    intro B hB
    have hBmeas : MeasurableSet[m] {ω | τ ω < ⊤ ∧ χ ω ∈ B} := by
      have hUn : {ω | τ ω < ⊤ ∧ χ ω ∈ B} =
          ⋃ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) ∧ χ ω ∈ B} := by
        ext ω
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · intro h
          obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, τ ω = r := by
            cases hω : τ ω with
            | top => exact absurd hω (ne_of_lt h.1)
            | coe r => exact ⟨r, rfl⟩
          refine ⟨⌈r⌉₊, ?_, h.2⟩
          rw [hr]
          exact WithTop.coe_le_coe.mpr (Nat.le_ceil r)
        · rintro ⟨n, hn, hχ⟩
          exact ⟨lt_of_le_of_lt hn (WithTop.coe_lt_top _), hχ⟩
      rw [hUn]
      exact MeasurableSet.iUnion fun n => (𝓕.le n) _ (hadapt n B hB)
    rw [MeasurableSpace.measurableSet_comap]
    refine ⟨{ω | τ ω < ⊤ ∧ χ ω ∈ B}, hBmeas, ?_⟩
    ext ⟨ω, hω⟩
    change (τ ω < ⊤ ∧ χ ω ∈ B) ↔ (χ ω ∈ B)
    exact ⟨fun h => h.2, fun h => ⟨hω, h⟩⟩
  have hΦ : Measurable (fun ω : s => ((τ ω).untopD 0, χ ω)) := hτ_sub.prodMk hχ_sub
  have hmeas_singlePoint : ∀ E : Set (ℝ≥0 × S), MeasurableSet E →
      Measurable (fun ω : Ω => singlePointMeasure τ χ ω E) := by
    intro E hE
    have himg : MeasurableSet[m] (Subtype.val '' ((fun ω : s => ((τ ω).untopD 0, χ ω)) ⁻¹' E)) :=
      MeasurableSet.subtype_image hτlt (hΦ hE)
    have heq : Subtype.val '' ((fun ω : s => ((τ ω).untopD 0, χ ω)) ⁻¹' E) =
        {ω | τ ω < ⊤ ∧ ((τ ω).untopD 0, χ ω) ∈ E} := by
      ext ω
      constructor
      · rintro ⟨⟨ω', hω'⟩, hmem, rfl⟩
        exact ⟨hω', hmem⟩
      · rintro ⟨hω, hmem⟩
        exact ⟨⟨ω, hω⟩, hmem, rfl⟩
    have hset : MeasurableSet[m] {ω | τ ω < ⊤ ∧ ((τ ω).untopD 0, χ ω) ∈ E} := by
      rwa [heq] at himg
    have hfun : (fun ω : Ω => singlePointMeasure τ χ ω E) =
        {ω | τ ω < ⊤ ∧ ((τ ω).untopD 0, χ ω) ∈ E}.indicator (fun _ : Ω => (1 : ℝ≥0∞)) := by
      funext ω
      by_cases hlt : τ ω < ⊤
      · have hdirac : singlePointMeasure τ χ ω = Measure.dirac ((τ ω).untopD 0, χ ω) := by
          unfold singlePointMeasure
          rw [ite_eq_right (ne_of_lt hlt)]
        rw [hdirac, Measure.dirac_apply' _ hE]
        by_cases hmem : ((τ ω).untopD 0, χ ω) ∈ E
        · simp [Set.indicator, hlt, hmem]
        · simp [Set.indicator, hlt, hmem]
      · have htop : τ ω = ⊤ := by
          cases h : τ ω with
          | top => rfl
          | coe r => exact absurd (by rw [h]; exact WithTop.coe_lt_top r) hlt
        simp [singlePointMeasure, htop]
    rw [hfun]
    exact measurable_const.indicator hset
  exact Measure.measurable_measure.mpr hmeas_singlePoint

/-- The single point measure of an adapted pair is an adapted random measure. -/
private lemma node_isAdaptedMeasure_singlePointMeasure [Bornology S] (hpos : ∀ ω, 0 < τ ω)
    (hadapt : ∀ (t : ℝ≥0) (B : Set S), MeasurableSet B → MeasurableSet[𝓕 t] {ω | τ ω ≤ t ∧ χ ω ∈ B}) :
    IsAdaptedMeasure 𝓕 (singlePointMeasure τ χ) := by
  intro B hB _ t
  have hfun : markProcess (singlePointMeasure τ χ) B t =
      ({ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B}).indicator (1 : Ω → ℝ) := by
    funext ω
    exact markProcess_singlePointMeasure_eq_indicator (χ := χ) hpos hB t ω
  rw [hfun]
  exact measurable_const.indicator (hadapt t B hB)

/-- [kallenberg2021], Theorem 10.24: the adapted pairs of Theorem 10.24: for `S` Borel, `δ_{τ, χ}`
has a compensator iff `τ > 0` and the events `{τ ≤ t, χ ∈ B}` belong to `𝓕 t`. In particular `τ` is
then optional. -/
theorem exists_isCompensatorMeasure_singlePointMeasure_iff [𝓕.IsRightContinuous] [Bornology S] [LocalizedSpace S]
    [StandardBorelSpace S] (h𝓕 : 𝓕.IsCompleteFor P) :
    (∃ η, IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η) ↔
      (∀ ω, 0 < τ ω) ∧ ∀ (t : ℝ≥0) (B : Set S), MeasurableSet B → MeasurableSet[𝓕 t] {ω | τ ω ≤ t ∧ χ ω ∈ B} := by
  constructor
  · rintro ⟨η, hη⟩
    have hpos : ∀ ω, 0 < τ ω :=
        pos_of_singlePointMeasure_singleton_zero_eq_zero hη.source.measure_zero
    refine ⟨hpos, fun t B hB => ?_⟩
    have hmeas_bounded : ∀ (t : ℝ≥0) {B : Set S}, MeasurableSet B → Bornology.IsBounded B →
        MeasurableSet[𝓕 t] {ω | τ ω ≤ t ∧ χ ω ∈ B} := by
      intro t B hB hb
      have hcomp : IsCompensator 𝓕 P (markProcess (singlePointMeasure τ χ) B) (markProcess η B) :=
        hη.isCompensator B hB hb
      have hadaptX : Adapted 𝓕 (markProcess (singlePointMeasure τ χ) B) :=
        node_adapted_of_isCompensator hcomp
      have hmeasX : Measurable[𝓕 t] (markProcess (singlePointMeasure τ χ) B t) := hadaptX t
      have hset : {ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B} =
          {ω | markProcess (singlePointMeasure τ χ) B t ω = 1} := by
        ext ω
        change (τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B) ↔
          (markProcess (singlePointMeasure τ χ) B t ω = 1)
        have hω := markProcess_singlePointMeasure_eq_indicator (χ := χ) hpos hB t ω
        rw [hω]
        by_cases hmem : τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B
        · have hmem' : ω ∈ {ω' | τ ω' ≤ (t : WithTop ℝ≥0) ∧ χ ω' ∈ B} := hmem
          rw [Set.indicator_of_mem hmem' (1 : Ω → ℝ)]
          exact ⟨fun _ => rfl, fun _ => hmem⟩
        · have hmem' : ω ∉ {ω' | τ ω' ≤ (t : WithTop ℝ≥0) ∧ χ ω' ∈ B} := hmem
          rw [Set.indicator_of_notMem hmem' (1 : Ω → ℝ)]
          exact ⟨fun h => absurd h hmem, fun h => absurd h (by norm_num)⟩
      rw [hset]
      exact hmeasX (measurableSet_singleton (1 : ℝ))
    have hUn : {ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B} =
        ⋃ n : ℕ, {ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B ∩ LocalizedSpace.seq S n} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨hτ, hχ⟩
        have hmem : χ ω ∈ ⋃ n, LocalizedSpace.seq S n := by
          rw [LocalizedSpace.iUnion_seq]
          exact Set.mem_univ _
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
        exact ⟨n, hτ, hχ, hn⟩
      · rintro ⟨n, hτ, hχ, _⟩
        exact ⟨hτ, hχ⟩
    rw [hUn]
    exact MeasurableSet.iUnion fun n =>
      hmeas_bounded t (hB.inter (LocalizedSpace.measurableSet_seq n))
        ((LocalizedSpace.isBounded_seq n).subset Set.inter_subset_right)
  · rintro ⟨hpos, hadapt⟩
    have hmeas : Measurable (singlePointMeasure τ χ) := node_measurable_singlePointMeasure hadapt
    have hξ : IsMarkedRandomMeasure (singlePointMeasure τ χ) :=
      isMarkedRandomMeasure_singlePointMeasure hpos hmeas
    have hadaptξ : IsAdaptedMeasure 𝓕 (singlePointMeasure τ χ) :=
      node_isAdaptedMeasure_singlePointMeasure hpos hadapt
    have hint : IsLocallyIntegrableMeasure 𝓕 P (singlePointMeasure τ χ) :=
      isLocallyIntegrableMeasure_singlePointMeasure
    obtain ⟨η, hη, -⟩ := exists_isCompensatorMeasure_and_unique h𝓕 hξ hadaptξ hint
    exact ⟨η, hη⟩

end Checks

end Kallenberg.Internal.Discounted
