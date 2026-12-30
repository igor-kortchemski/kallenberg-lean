/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.DissectingRing
public import Kallenberg.Internal.PointProcesses.SimplePointMeasureVersion

/-! # Auxiliary results ([kallenberg2021], 15.8 (i))

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.IndependentIncrements`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

private lemma simpleVersion_apply_eq_zero_iff {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {μ : Measure S} (hbf : μ.IsBoundedlyFinite) (hpt : μ.IsPointMeasure)
    {U : Set S} (hU : MeasurableSet U) (hbU : Bornology.IsBounded U) :
    μ.simpleVersion U = 0 ↔ μ U = 0 := by
  have hcount : μ.simpleVersion = Measure.count.restrict (Measure.atoms μ) :=
    (simpleVersion_spec hpt).1
  rw [hcount, Measure.restrict_apply hU]
  constructor
  · intro h0
    rw [Measure.count_eq_zero_iff] at h0
    have hUcompl : U ⊆ (Measure.atoms μ)ᶜ := by
      intro s hs hsat
      have : s ∈ U ∩ Measure.atoms μ := ⟨hs, hsat⟩
      rw [h0] at this
      exact this
    have hfinU : μ U ≠ ∞ := (hbf.measure_lt_top_of_isBounded hbU).ne
    let ν : Measure S := μ.restrict (Measure.atoms μ)ᶜ
    have hνsing : ∀ s, ν {s} = 0 := by
      intro s
      rw [Measure.restrict_apply (measurableSet_singleton s)]
      by_cases hs : s ∈ Measure.atoms μ
      · have : {s} ∩ (Measure.atoms μ)ᶜ = ∅ :=
          Set.singleton_inter_eq_empty.mpr (fun h => h hs)
        rw [this, measure_empty]
      · have hμs : μ {s} = 0 := by
          change ¬ 0 < μ {s} at hs
          exact nonpos_iff_eq_zero.mp (not_lt.mp hs)
        have hsub : ({s} : Set S) ⊆ (Measure.atoms μ)ᶜ := by
          intro x hx
          rw [Set.mem_singleton_iff] at hx
          subst hx
          exact hs
        rw [Set.inter_eq_left.mpr hsub, hμs]
    have hνU : ν U = μ U := by
      rw [Measure.restrict_apply hU, Set.inter_eq_left.mpr hUcompl]
    have hνfin : ν U ≠ ∞ := by
      rw [hνU]
      exact hfinU
    have hνnat : ∀ C, MeasurableSet C → C ⊆ U → ∃ n : ℕ, ν C = n := by
      intro C hC hCU
      have hνC : ν C = μ C := by
        rw [Measure.restrict_apply hC, Set.inter_eq_left.mpr (hCU.trans hUcompl)]
      rw [hνC]
      exact hpt C hC (hbU.subset hCU)
    have hν0 : ν U = 0 :=
      Kallenberg.Internal.Measure.measure_eq_zero_of_natValued ν hνsing hU hνfin hνnat
    rwa [hνU] at hν0
  · intro h0
    have hdisj : U ∩ Measure.atoms μ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro s ⟨hsU, hsA⟩
      have hle : μ {s} ≤ μ U := measure_mono (Set.singleton_subset_iff.mpr hsU)
      rw [h0] at hle
      have hzero : μ {s} = 0 := le_antisymm hle zero_le
      change 0 < μ {s} at hsA
      rw [hzero] at hsA
      exact lt_irrefl 0 hsA
    rw [hdisj, measure_empty]

private def voidCells {S : Type*} (U : Set S) (T : ℕ → Set S)
    (n : ℕ) (ε : Fin n → Bool) : Set S :=
  U ∩ ⋂ i : Fin n, (if ε i then T i else (T i)ᶜ)

private lemma mem_voidCells {S : Type*} {U : Set S} {T : ℕ → Set S} {n : ℕ}
    {ε : Fin n → Bool} {x : S} :
    x ∈ voidCells U T n ε ↔ x ∈ U ∧ ∀ i : Fin n, (ε i = true ↔ x ∈ T i) := by
  simp only [voidCells, Set.mem_inter_iff, Set.mem_iInter]
  constructor
  · rintro ⟨hxU, h⟩
    refine ⟨hxU, fun i => ?_⟩
    have hi := h i
    by_cases hε : ε i = true
    · have hi' : x ∈ T i := by simpa [hε] using hi
      exact ⟨fun _ => hi', fun _ => hε⟩
    · have hi' : x ∉ T i := by simpa [hε] using hi
      exact ⟨fun h => absurd h hε, fun hx => absurd hx hi'⟩
  · rintro ⟨hxU, h⟩
    refine ⟨hxU, fun i => ?_⟩
    by_cases hε : ε i = true
    · simpa [hε] using (h i).mp hε
    · have hxT : x ∉ T i := fun hxT => hε ((h i).mpr hxT)
      simp [hε, hxT]

private lemma voidCells_subset {S : Type*} {U : Set S} {T : ℕ → Set S} {n : ℕ}
    {ε : Fin n → Bool} : voidCells U T n ε ⊆ U := by
  intro x hx
  exact (mem_voidCells.mp hx).1

private lemma voidCells_iUnion {S : Type*} {U : Set S} {T : ℕ → Set S} (n : ℕ) :
    (⋃ ε : Fin n → Bool, voidCells U T n ε) = U := by
  classical
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨ε, hx⟩
    exact (mem_voidCells.mp hx).1
  · intro hxU
    refine ⟨fun i : Fin n => decide (x ∈ T i), ?_⟩
    rw [mem_voidCells]
    refine ⟨hxU, fun i => ?_⟩
    simp

private lemma voidCells_disjoint {S : Type*} {U : Set S} {T : ℕ → Set S} (n : ℕ) :
    Pairwise (Function.onFun Disjoint (voidCells U T n)) := by
  intro ε ε' hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx hx'
  apply hne
  funext i
  have h1 := (mem_voidCells.mp hx).2 i
  have h2 := (mem_voidCells.mp hx').2 i
  by_cases h : ε i = true
  · have hxT : x ∈ T i := h1.mp h
    have h' : ε' i = true := h2.mpr hxT
    simp [h, h']
  · have hxT : x ∉ T i := fun hxT => h (h1.mpr hxT)
    have h' : ε' i ≠ true := fun h' => hxT (h2.mp h')
    cases hε : ε i <;> cases hε' : ε' i <;> simp_all

private lemma voidCells_mem {S : Type*}
    {C : Set (Set S)} (hRing : IsSetRing C) {U : Set S} (hU : U ∈ C)
    {T : ℕ → Set S} (hT : ∀ n, T n ∈ C) (n : ℕ) (ε : Fin n → Bool) :
    voidCells U T n ε ∈ C := by
  classical
  have hInd : ∀ s : Finset (Fin n),
      U ∩ ⋂ i ∈ s, (if ε i then T i else (T i)ᶜ) ∈ C := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hU
    | insert i s hi ih =>
      rw [Finset.set_biInter_insert]
      by_cases hε : ε i = true
      · have hset : U ∩ ((if ε i then T i else (T i)ᶜ) ∩
            ⋂ j ∈ s, (if ε j then T j else (T j)ᶜ))
            = (U ∩ ⋂ j ∈ s, (if ε j then T j else (T j)ᶜ)) ∩ T i := by
          ext x
          simp only [Set.mem_inter_iff, hε]
          tauto
        rw [hset]
        exact hRing.inter_mem ih (hT i)
      · have hε' : ε i = false := by cases h : ε i <;> simp_all
        have hset : U ∩ ((if ε i then T i else (T i)ᶜ) ∩
            ⋂ j ∈ s, (if ε j then T j else (T j)ᶜ))
            = (U ∩ ⋂ j ∈ s, (if ε j then T j else (T j)ᶜ)) \ T i := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_sdiff, hε']
          tauto
        rw [hset]
        exact hRing.sdiff_mem ih (hT i)
  have := hInd Finset.univ
  simpa [voidCells] using this

@[instance_reducible]
private def voidMeasurableSpace {S : Type*} [MeasurableSpace S]
    (C : Set (Set S)) : MeasurableSpace (Measure S) :=
  MeasurableSpace.generateFrom {A : Set (Measure S) | ∃ U ∈ C, A = {μ | μ U = 0}}

private noncomputable def voidOccupiedCount {S : Type*} [MeasurableSpace S]
    (U : Set S) (T : ℕ → Set S) (n : ℕ) (μ : Measure S) : ℝ≥0∞ := by
  classical
  exact ∑ ε : Fin n → Bool, if μ (voidCells U T n ε) = 0 then 0 else 1

private lemma measurable_voidOccupiedCount {S : Type*} [MeasurableSpace S] [Bornology S]
    {C : Set (Set S)} (hC : IsDissectingRing C) {U : Set S} (hU : U ∈ C)
    {T : ℕ → Set S} (hT : ∀ n, T n ∈ C) (n : ℕ) :
    Measurable[voidMeasurableSpace C] (voidOccupiedCount U T n) := by
  classical
  unfold voidOccupiedCount
  refine Finset.measurable_sum Finset.univ fun ε _ => ?_
  have hW : MeasurableSet[voidMeasurableSpace C]
      {μ : Measure S | μ (voidCells U T n ε) = 0} :=
    MeasurableSpace.measurableSet_generateFrom
      ⟨voidCells U T n ε, voidCells_mem hC.isSetRing hU hT n ε, rfl⟩
  have hind : Measurable[voidMeasurableSpace C]
      ({μ : Measure S | μ (voidCells U T n ε) = 0}ᶜ.indicator
        (fun _ : Measure S => (1 : ℝ≥0∞))) :=
    (measurable_const (a := (1 : ℝ≥0∞))).indicator hW.compl
  convert hind using 1
  ext μ
  simp [Set.indicator_apply]

private lemma measurable_voidLimit {S : Type*} [MeasurableSpace S] [Bornology S]
    {C : Set (Set S)} (hC : IsDissectingRing C) {U : Set S} (hU : U ∈ C)
    {T : ℕ → Set S} (hT : ∀ n, T n ∈ C) :
    Measurable[voidMeasurableSpace C]
      (fun μ : Measure S => ⨆ n, voidOccupiedCount U T n μ) := by
  exact Measurable.iSup fun n => measurable_voidOccupiedCount hC hU hT n

private lemma exists_voidGenerator_separates {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] {T : ℕ → Set S}
    (hgen : MeasurableSpace.generateFrom (Set.range T) = ‹MeasurableSpace S›)
    {x y : S} (hxy : x ≠ y) : ∃ k, (x ∈ T k) ≠ (y ∈ T k) := by
  by_contra h
  have h' : ∀ k, x ∈ T k ↔ y ∈ T k := by
    intro k
    have hk : ¬ (x ∈ T k) ≠ (y ∈ T k) := fun hne => h ⟨k, hne⟩
    have heq : (x ∈ T k) = (y ∈ T k) := not_not.mp hk
    exact Iff.of_eq heq
  have hall := (MeasurableSpace.forall_generateFrom_mem_iff_mem_iff
    (S := Set.range T) (x := x) (y := y)).2 ?_
  · have hs : MeasurableSet[MeasurableSpace.generateFrom (Set.range T)] ({x} : Set S) := by
      rw [hgen]
      exact measurableSet_singleton x
    have hxmem := hall {x} hs
    have hx : x ∈ ({x} : Set S) := rfl
    have hy : y ∈ ({x} : Set S) := hxmem.mp hx
    have hyx : y = x := by simpa using hy
    exact hxy hyx.symm
  · intro s hs
    rcases hs with ⟨k, rfl⟩
    exact h' k

private lemma one_le_simpleVersion_of_ne_zero {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {μ : Measure S} (hbf : μ.IsBoundedlyFinite) (hpt : μ.IsPointMeasure)
    {W : Set S} (hWm : MeasurableSet W) (hbW : Bornology.IsBounded W)
    (hne : μ.simpleVersion W ≠ 0) : 1 ≤ μ.simpleVersion W := by
  have hcount := (simpleVersion_spec hpt).1
  have hfinW : μ W ≠ ∞ := (hbf.measure_lt_top_of_isBounded hbW).ne
  have hWbound : (W ∩ Measure.atoms μ).Finite := by
    refine Kallenberg.Internal.Measure.finite_inter_of_one_le μ hfinW (fun s hs => ?_)
    obtain ⟨m, hm⟩ := hpt {s} (measurableSet_singleton s) Bornology.isBounded_singleton
    have hpos : 0 < μ {s} := hs
    rw [hm] at hpos ⊢
    exact Nat.one_le_cast.mpr (Nat.cast_pos.mp hpos)
  rw [hcount, Measure.restrict_apply hWm, Measure.count_apply_finite _ hWbound]
  have hcard : hWbound.toFinset.card ≠ 0 := by
    intro h0
    apply hne
    rw [hcount, Measure.restrict_apply hWm, Measure.count_apply_finite _ hWbound, h0]
    simp
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hcard

private lemma voidOccupiedCount_le_simpleVersion {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {C : Set (Set S)} (hC : IsDissectingRing C) {U : Set S} (hU : U ∈ C)
    {T : ℕ → Set S} (hT : ∀ n, T n ∈ C) (n : ℕ) {μ : Measure S}
    (hbf : μ.IsBoundedlyFinite) (hpt : μ.IsPointMeasure) :
    voidOccupiedCount U T n μ ≤ μ.simpleVersion U := by
  classical
  unfold voidOccupiedCount
  have hmemC : ∀ ε : Fin n → Bool, voidCells U T n ε ∈ C :=
    fun ε => voidCells_mem hC.isSetRing hU hT n ε
  have hmeas : ∀ ε : Fin n → Bool,
      MeasurableSet (voidCells U T n ε) :=
    fun ε => (hC.isDissectingSemiring.measurableAndBounded _ (hmemC ε)).1
  have hb : ∀ ε : Fin n → Bool, Bornology.IsBounded (voidCells U T n ε) :=
    fun ε => (hC.isDissectingSemiring.measurableAndBounded _ (hmemC ε)).2
  have hsum : μ.simpleVersion U =
      ∑ ε : Fin n → Bool, μ.simpleVersion (voidCells U T n ε) := by
    have hpair : ((Finset.univ : Finset (Fin n → Bool)) : Set (Fin n → Bool)).PairwiseDisjoint
        (voidCells U T n) := by
      intro ε _ ε' _ hne
      exact voidCells_disjoint n hne
    have hbi := measure_biUnion_finset (μ := μ.simpleVersion) hpair
      (fun ε _ => hmeas ε)
    rw [← hbi]
    congr 1
    rw [show (⋃ b ∈ (Finset.univ : Finset (Fin n → Bool)), voidCells U T n b) = U by
      simpa using (voidCells_iUnion (U := U) (T := T) n)]
  rw [hsum]
  refine Finset.sum_le_sum fun ε _ => ?_
  by_cases h0 : μ (voidCells U T n ε) = 0
  · simp [h0]
  · simp only [h0, ite_false]
    have hne : μ.simpleVersion (voidCells U T n ε) ≠ 0 :=
      fun hs => h0 ((simpleVersion_apply_eq_zero_iff hbf hpt (hmeas ε) (hb ε)).1 hs)
    exact one_le_simpleVersion_of_ne_zero hbf hpt (hmeas ε) (hb ε) hne

private lemma voidOccupiedCount_eq_simpleVersion_of_atMostOne {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {C : Set (Set S)} (hC : IsDissectingRing C) {U : Set S} (hU : U ∈ C)
    {T : ℕ → Set S} (hT : ∀ n, T n ∈ C) (n : ℕ) {μ : Measure S}
    (hbf : μ.IsBoundedlyFinite) (hpt : μ.IsPointMeasure)
    (hat : ∀ ε : Fin n → Bool, ∀ x y, x ∈ U → x ∈ Measure.atoms μ → y ∈ U →
      y ∈ Measure.atoms μ → x ∈ voidCells U T n ε → y ∈ voidCells U T n ε → x = y) :
    voidOccupiedCount U T n μ = μ.simpleVersion U := by
  classical
  have hmemC : ∀ ε : Fin n → Bool, voidCells U T n ε ∈ C :=
    fun ε => voidCells_mem hC.isSetRing hU hT n ε
  have hmeas : ∀ ε : Fin n → Bool,
      MeasurableSet (voidCells U T n ε) :=
    fun ε => (hC.isDissectingSemiring.measurableAndBounded _ (hmemC ε)).1
  have hb : ∀ ε : Fin n → Bool, Bornology.IsBounded (voidCells U T n ε) :=
    fun ε => (hC.isDissectingSemiring.measurableAndBounded _ (hmemC ε)).2
  have hsum : μ.simpleVersion U =
      ∑ ε : Fin n → Bool, μ.simpleVersion (voidCells U T n ε) := by
    have hpair : ((Finset.univ : Finset (Fin n → Bool)) : Set (Fin n → Bool)).PairwiseDisjoint
        (voidCells U T n) := by
      intro ε _ ε' _ hne
      exact voidCells_disjoint n hne
    have hbi := measure_biUnion_finset (μ := μ.simpleVersion) hpair
      (fun ε _ => hmeas ε)
    rw [← hbi]
    congr 1
    rw [show (⋃ b ∈ (Finset.univ : Finset (Fin n → Bool)), voidCells U T n b) = U by
      simpa using (voidCells_iUnion (U := U) (T := T) n)]
  have hterm : ∀ ε : Fin n → Bool,
      (if μ (voidCells U T n ε) = 0 then 0 else 1) =
        μ.simpleVersion (voidCells U T n ε) := by
    intro ε
    by_cases h0 : μ (voidCells U T n ε) = 0
    · have hzero : μ.simpleVersion (voidCells U T n ε) = 0 :=
        (simpleVersion_apply_eq_zero_iff hbf hpt (hmeas ε) (hb ε)).2 h0
      simp [h0, hzero]
    · simp only [h0, ite_false]
      have hne : μ.simpleVersion (voidCells U T n ε) ≠ 0 :=
        fun hs => h0 ((simpleVersion_apply_eq_zero_iff hbf hpt (hmeas ε) (hb ε)).1 hs)
      have hnonempty : (voidCells U T n ε ∩ Measure.atoms μ).Nonempty := by
        by_contra hneempty
        rw [Set.not_nonempty_iff_eq_empty] at hneempty
        apply hne
        rw [(simpleVersion_spec hpt).1, Measure.restrict_apply (hmeas ε), hneempty]
        simp
      obtain ⟨x, hxW, hxA⟩ := hnonempty
      have hset : voidCells U T n ε ∩ Measure.atoms μ = {x} := by
        ext y
        constructor
        · rintro ⟨hyW, hyA⟩
          have hxU : x ∈ U := voidCells_subset hxW
          have hyU : y ∈ U := voidCells_subset hyW
          have hxy : y = x :=
            (hat ε x y hxU hxA hyU hyA hxW hyW).symm
          rw [Set.mem_singleton_iff]
          exact hxy
        · intro hy
          rw [Set.mem_singleton_iff] at hy
          subst hy
          exact ⟨hxW, hxA⟩
      rw [(simpleVersion_spec hpt).1, Measure.restrict_apply (hmeas ε), hset,
        Measure.count_singleton]
  unfold voidOccupiedCount
  calc (∑ ε : Fin n → Bool, if μ (voidCells U T n ε) = 0 then 0 else 1)
      = ∑ ε : Fin n → Bool, μ.simpleVersion (voidCells U T n ε) :=
        Finset.sum_congr rfl fun ε _ => hterm ε
    _ = μ.simpleVersion U := hsum.symm

private lemma voidLimit_eq_simpleVersion {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {C : Set (Set S)} (hC : IsDissectingRing C) {U : Set S} (hU : U ∈ C)
    {T : ℕ → Set S} (hT : ∀ n, T n ∈ C)
    (hgen : MeasurableSpace.generateFrom (Set.range T) = ‹MeasurableSpace S›)
    {μ : Measure S} (hbf : μ.IsBoundedlyFinite) (hpt : μ.IsPointMeasure) :
    (⨆ n, voidOccupiedCount U T n μ) = μ.simpleVersion U := by
  classical
  apply le_antisymm
  · exact iSup_le fun n => voidOccupiedCount_le_simpleVersion hC hU hT n hbf hpt
  · have hUb : Bornology.IsBounded U :=
      (hC.isDissectingSemiring.measurableAndBounded U hU).2
    have hfinA : (U ∩ Measure.atoms μ).Finite := by
      refine Kallenberg.Internal.Measure.finite_inter_of_one_le μ
        (hbf.measure_lt_top_of_isBounded hUb).ne (fun s hs => ?_)
      obtain ⟨m, hm⟩ := hpt {s} (measurableSet_singleton s) Bornology.isBounded_singleton
      have hpos : 0 < μ {s} := hs
      rw [hm] at hpos ⊢
      exact Nat.one_le_cast.mpr (Nat.cast_pos.mp hpos)
    let F : Finset S := hfinA.toFinset
    let sep : S → S → ℕ := fun x y =>
      if hxy : x = y then 0 else (exists_voidGenerator_separates hgen hxy).choose
    have hsep : ∀ x y, x ≠ y → (x ∈ T (sep x y)) ≠ (y ∈ T (sep x y)) := by
      intro x y hxy
      have h := (exists_voidGenerator_separates hgen hxy).choose_spec
      simpa [sep, hxy] using h
    let N : ℕ := (F.product F).sup (fun p : S × S => sep p.1 p.2) + 1
    have hN : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → sep x y < N := by
      intro x hx y hy hxy
      have hmem : (x, y) ∈ F.product F := Finset.mem_product.mpr ⟨hx, hy⟩
      have hle := Finset.le_sup (s := F.product F)
        (f := fun p : S × S => sep p.1 p.2) hmem
      have hle' : sep x y ≤ (F.product F).sup (fun p : S × S => sep p.1 p.2) := by
        simpa using hle
      omega
    have hat : ∀ ε : Fin N → Bool, ∀ x y, x ∈ U → x ∈ Measure.atoms μ → y ∈ U →
        y ∈ Measure.atoms μ → x ∈ voidCells U T N ε → y ∈ voidCells U T N ε → x = y := by
      intro ε x y hxU hxA hyU hyA hxW hyW
      by_contra hxy
      have hxF : x ∈ F := by rw [hfinA.mem_toFinset]; exact ⟨hxU, hxA⟩
      have hyF : y ∈ F := by rw [hfinA.mem_toFinset]; exact ⟨hyU, hyA⟩
      let k := sep x y
      have hkN : k < N := hN x hxF y hyF hxy
      have hxT := (mem_voidCells.mp hxW).2 ⟨k, hkN⟩
      have hyT := (mem_voidCells.mp hyW).2 ⟨k, hkN⟩
      exact hsep x y hxy (propext (hxT.symm.trans hyT))
    have hNcount := voidOccupiedCount_eq_simpleVersion_of_atMostOne hC hU hT N hbf hpt hat
    rw [← hNcount]
    exact le_iSup (fun n => voidOccupiedCount U T n μ) N

private lemma simpleVersion_apply_ne_top_of_point {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {μ : Measure S} (hbf : μ.IsBoundedlyFinite) (hpt : μ.IsPointMeasure)
    {W : Set S} (hWm : MeasurableSet W) (hbW : Bornology.IsBounded W) :
    μ.simpleVersion W ≠ ∞ := by
  have hcount := (simpleVersion_spec hpt).1
  have hfinW : μ W ≠ ∞ := (hbf.measure_lt_top_of_isBounded hbW).ne
  have hWbound : (W ∩ Measure.atoms μ).Finite := by
    refine Kallenberg.Internal.Measure.finite_inter_of_one_le μ hfinW (fun s hs => ?_)
    obtain ⟨m, hm⟩ := hpt {s} (measurableSet_singleton s) Bornology.isBounded_singleton
    have hpos : 0 < μ {s} := hs
    rw [hm] at hpos ⊢
    exact Nat.one_le_cast.mpr (Nat.cast_pos.mp hpos)
  rw [hcount, Measure.restrict_apply hWm, Measure.count_apply_finite _ hWbound]
  exact ENNReal.natCast_ne_top _

private lemma exists_measurable_simpleVersion_apply {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {C : Set (Set S)} (hC : IsDissectingRing C) :
    ∀ B : Set S, MeasurableSet B →
      ∃ g : Measure S → ℝ≥0∞,
        Measurable[voidMeasurableSpace C] g ∧
        (∀ μ : Measure S, μ.IsBoundedlyFinite → μ.IsPointMeasure →
          g μ = μ.simpleVersion B) := by
  classical
  obtain ⟨T, hT, hgen⟩ := exists_seq_generateFrom_of_isDissectingRing hC
  have hInter : ∀ U : Set S, U ∈ C → ∀ B : Set S, MeasurableSet B → B ⊆ U →
      ∃ g : Measure S → ℝ≥0∞,
        Measurable[voidMeasurableSpace C] g ∧
        (∀ μ : Measure S, μ.IsBoundedlyFinite → μ.IsPointMeasure →
          g μ = μ.simpleVersion B) := by
    intro U hU B hB hBU
    have hUc : U ∈ C := hU
    have hUmeas : MeasurableSet U :=
      (hC.isDissectingSemiring.measurableAndBounded U hU).1
    have hUb : Bornology.IsBounded U :=
      (hC.isDissectingSemiring.measurableAndBounded U hU).2
    let traceC : Set (Set U) := {A : Set U | ∃ V ∈ C, Subtype.val ⁻¹' V = A}
    have hpiC : IsPiSystem C := fun A hA B' hB' _ => hC.isSetRing.inter_mem hA hB'
    have hpiTrace : IsPiSystem traceC := hpiC.comap Subtype.val
    have hgenSub : (inferInstance : MeasurableSpace U) =
        MeasurableSpace.generateFrom traceC := by
      change MeasurableSpace.comap (Subtype.val : U → S)
        (inferInstance : MeasurableSpace S) = _
      rw [← hC.isDissectingSemiring.generate, MeasurableSpace.comap_generateFrom]
      rfl
    let gU : Measure S → ℝ≥0∞ := fun μ => ⨆ n, voidOccupiedCount U T n μ
    have hgUm : Measurable[voidMeasurableSpace C] gU :=
      measurable_voidLimit hC hUc hT
    have hgUeq : ∀ μ, μ.IsBoundedlyFinite → μ.IsPointMeasure →
        gU μ = μ.simpleVersion U := by
      intro μ hbf hpt
      exact voidLimit_eq_simpleVersion hC hUc hT hgen hbf hpt
    have hInd : ∀ (A : Set U), MeasurableSet A →
        ∃ g : Measure S → ℝ≥0∞,
          Measurable[voidMeasurableSpace C] g ∧
          (∀ μ : Measure S, μ.IsBoundedlyFinite → μ.IsPointMeasure →
            g μ = μ.simpleVersion (Subtype.val '' A)) := by
      intro A hA
      revert A
      refine MeasurableSpace.induction_on_inter (m := (inferInstance : MeasurableSpace U))
        (C := fun A _ => ∃ g : Measure S → ℝ≥0∞,
          Measurable[voidMeasurableSpace C] g ∧
          (∀ μ : Measure S, μ.IsBoundedlyFinite → μ.IsPointMeasure →
            g μ = μ.simpleVersion (Subtype.val '' A)))
        hgenSub hpiTrace ?_ ?_ ?_ ?_
      · refine ⟨fun _ => 0, measurable_const, ?_⟩
        intro μ _ _
        simp
      · intro t ht
        rcases ht with ⟨V, hVC, rfl⟩
        let W : Set S := U ∩ V
        have hWc : W ∈ C := hC.isSetRing.inter_mem hUc hVC
        have himg : (Subtype.val : U → S) '' (Subtype.val ⁻¹' V) = W := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact ⟨x.property, hx⟩
          · rintro ⟨hyU, hyV⟩
            exact ⟨⟨y, hyU⟩, hyV, rfl⟩
        refine ⟨fun μ => ⨆ n, voidOccupiedCount W T n μ,
          measurable_voidLimit hC hWc hT, ?_⟩
        intro μ hbf hpt
        rw [himg]
        exact voidLimit_eq_simpleVersion hC hWc hT hgen hbf hpt
      · intro t htm ih
        rcases ih with ⟨gt, hgtm, hgteq⟩
        let Bt : Set S := (Subtype.val : U → S) '' t
        have hBtm : MeasurableSet Bt := hUmeas.subtype_image htm
        have hBsub : Bt ⊆ U := by
          rintro y ⟨x, _, rfl⟩
          exact x.property
        have hcompimg : (Subtype.val : U → S) '' tᶜ = U \ Bt := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            refine ⟨x.property, ?_⟩
            rintro ⟨x', hx', hxeq⟩
            have hxx : x' = x := Subtype.ext hxeq
            rw [hxx] at hx'
            exact hx hx'
          · rintro ⟨hyU, hy⟩
            refine ⟨⟨y, hyU⟩, ?_, rfl⟩
            intro hmem
            exact hy ⟨⟨y, hyU⟩, hmem, rfl⟩
        refine ⟨fun μ => gU μ - gt μ, hgUm.sub hgtm, ?_⟩
        intro μ hbf hpt
        change gU μ - gt μ = μ.simpleVersion (Subtype.val '' tᶜ)
        rw [hcompimg, hgUeq μ hbf hpt, hgteq μ hbf hpt]
        have hBtfin : μ.simpleVersion Bt ≠ ∞ :=
          simpleVersion_apply_ne_top_of_point hbf hpt hBtm (hUb.subset hBsub)
        have hdisj : Disjoint (U \ Bt) Bt := by
          rw [Set.disjoint_left]
          intro x hx hxB
          exact hx.2 hxB
        have hunion : (U \ Bt) ∪ Bt = U := by
          ext x
          constructor
          · rintro (hx | hx)
            · exact hx.1
            · exact hBsub hx
          · intro hx
            by_cases hxB : x ∈ Bt
            · exact Or.inr hxB
            · exact Or.inl ⟨hx, hxB⟩
        have hadd : μ.simpleVersion U =
            μ.simpleVersion (U \ Bt) + μ.simpleVersion Bt := by
          conv_lhs => rw [← hunion]
          exact measure_union hdisj hBtm
        exact ENNReal.sub_eq_of_eq_add hBtfin hadd
      · intro f hfd hfm ihf
        choose gf hgfm hgfeq using ihf
        let g' : Measure S → ℝ≥0∞ := fun μ => ⨆ N, ∑ n ∈ Finset.range N, gf n μ
        have hg'm : Measurable[voidMeasurableSpace C] g' := by
          refine Measurable.iSup fun N => ?_
          exact Finset.measurable_sum (Finset.range N) fun n _ => hgfm n
        refine ⟨g', hg'm, ?_⟩
        intro μ hbf hpt
        have hfmS : ∀ n, MeasurableSet ((Subtype.val : U → S) '' f n) :=
          fun n => hUmeas.subtype_image (hfm n)
        have hfdS : Pairwise (Function.onFun Disjoint
            (fun n => (Subtype.val : U → S) '' f n)) := by
          intro m n hmn
          rw [Function.onFun]
          rw [Set.disjoint_left]
          rintro y ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
          have hxx : x' = x := Subtype.val_injective hxx'
          rw [hxx] at hx'
          exact Set.disjoint_left.mp (hfd hmn) hx hx'
        have himg : (Subtype.val : U → S) '' (⋃ n, f n) =
            ⋃ n, (Subtype.val : U → S) '' f n :=
          Set.image_iUnion
        have hsum : μ.simpleVersion (⋃ n, (Subtype.val : U → S) '' f n) =
            ∑' n, μ.simpleVersion ((Subtype.val : U → S) '' f n) :=
          measure_iUnion hfdS hfmS
        change (⨆ N, ∑ n ∈ Finset.range N, gf n μ) =
          μ.simpleVersion (Subtype.val '' ⋃ n, f n)
        rw [himg, hsum, ENNReal.tsum_eq_iSup_nat]
        exact iSup_congr fun N => Finset.sum_congr rfl fun n _ => hgfeq n μ hbf hpt
    have hAmeas : MeasurableSet ((Subtype.val : U → S) ⁻¹' B) :=
      hB.preimage measurable_subtype_coe
    obtain ⟨g, hgm, hgeq⟩ := hInd ((Subtype.val : U → S) ⁻¹' B) hAmeas
    have himgB : (Subtype.val : U → S) '' ((Subtype.val : U → S) ⁻¹' B) = B := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        exact ⟨⟨y, hBU hy⟩, hy, rfl⟩
    refine ⟨g, hgm, ?_⟩
    intro μ hbf hpt
    rw [← himgB]
    exact hgeq μ hbf hpt
  have hBounded : ∀ B : Set S, MeasurableSet B → Bornology.IsBounded B →
      ∃ g : Measure S → ℝ≥0∞,
        Measurable[voidMeasurableSpace C] g ∧
        (∀ μ : Measure S, μ.IsBoundedlyFinite → μ.IsPointMeasure →
          g μ = μ.simpleVersion B) := by
    intro B hB hbB
    obtain ⟨I, hIsub, hcover⟩ := hC.isDissectingSemiring.finiteCover B hB hbB
    let U : Set S := ⋃ V ∈ I, V
    have hUc : U ∈ C := hC.isSetRing.biUnion_mem I (fun V hV => hIsub hV)
    have hBU : B ⊆ U := by
      intro x hx
      have hx' : x ∈ ⋃₀ (↑I : Set (Set S)) := hcover hx
      simpa [U, Set.sUnion_eq_biUnion] using hx'
    exact hInter U hUc B hB hBU
  intro B hB
  choose g hgm hgeq using fun n =>
    hBounded (B ∩ LocalizedSpace.seq S n)
      (hB.inter (LocalizedSpace.measurableSet_seq n))
      ((LocalizedSpace.isBounded_seq n).subset Set.inter_subset_right)
  refine ⟨fun μ => ⨆ n, g n μ, Measurable.iSup hgm, ?_⟩
  intro μ hbf hpt
  have hsetmono : Monotone (fun n => B ∩ LocalizedSpace.seq S n) :=
    fun m n hmn => Set.inter_subset_inter_right B (LocalizedSpace.monotone_seq hmn)
  have hunion : (⋃ n, B ∩ LocalizedSpace.seq S n) = B := by
    rw [← Set.inter_iUnion, LocalizedSpace.iUnion_seq, Set.inter_univ]
  calc (⨆ n, g n μ)
      = ⨆ n, μ.simpleVersion (B ∩ LocalizedSpace.seq S n) := by
        exact iSup_congr fun n => hgeq n μ hbf hpt
    _ = μ.simpleVersion B := by
        conv_rhs => rw [← hunion]
        exact (Monotone.measure_iUnion (μ := μ.simpleVersion) hsetmono).symm

private lemma void_inter_eq {S : Type*} [MeasurableSpace S] {U V : Set S} :
    {μ : Measure S | μ U = 0} ∩ {μ : Measure S | μ V = 0} =
      {μ : Measure S | μ (U ∪ V) = 0} := by
  ext μ
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hU, hV⟩
    refine le_antisymm ?_ zero_le
    calc μ (U ∪ V) ≤ μ U + μ V := measure_union_le U V
      _ = 0 := by rw [hU, hV, add_zero]
  · intro h
    constructor
    · exact measure_mono_null Set.subset_union_left h
    · exact measure_mono_null Set.subset_union_right h

private lemma measure_preimage_eq_of_voidMeasurable {Ω Ω' S : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace S] [Bornology S]
    {ξ : Ω → Measure S} {η : Ω' → Measure S} {C : Set (Set S)}
    (hC : IsDissectingRing C) (hξ : IsPointProcess ξ P) (hη : IsPointProcess η P')
    (h0 : ∀ U ∈ C, P {ω | ξ ω U = 0} = P' {ω | η ω U = 0}) :
    ∀ A : Set (Measure S), MeasurableSet[voidMeasurableSpace C] A →
      P {ω | ξ ω ∈ A} = P' {ω | η ω ∈ A} := by
  classical
  have hξv : Measurable[m, voidMeasurableSpace C] ξ := by
    refine measurable_generateFrom ?_
    rintro Aset ⟨U, hU, rfl⟩
    have hmeas : Measurable fun ω => ξ ω U :=
      (Measure.measurable_coe
        (hC.isDissectingSemiring.measurableAndBounded U hU).1).comp hξ.measurable
    simpa [Set.preimage] using hmeas (measurableSet_singleton (0 : ℝ≥0∞))
  have hηv : Measurable[m', voidMeasurableSpace C] η := by
    refine measurable_generateFrom ?_
    rintro Aset ⟨U, hU, rfl⟩
    have hmeas : Measurable fun ω => η ω U :=
      (Measure.measurable_coe
        (hC.isDissectingSemiring.measurableAndBounded U hU).1).comp hη.measurable
    simpa [Set.preimage] using hmeas (measurableSet_singleton (0 : ℝ≥0∞))
  intro A hA
  let _ : MeasurableSpace (Measure S) := voidMeasurableSpace C
  let ν : Measure (Measure S) := Measure.map ξ P
  let ν' : Measure (Measure S) := Measure.map η P'
  let G0 : Set (Set (Measure S)) := {B | ∃ U ∈ C, B = {μ | μ U = 0}}
  have hG0gen : (inferInstance : MeasurableSpace (Measure S)) =
      MeasurableSpace.generateFrom G0 := rfl
  have hpi : IsPiSystem G0 := by
    intro s hs t ht _
    rcases hs with ⟨U, hU, rfl⟩
    rcases ht with ⟨V, hV, rfl⟩
    exact ⟨U ∪ V, hC.isSetRing.union_mem hU hV, void_inter_eq⟩
  have hνgen : ∀ s ∈ G0, ν s = ν' s := by
    rintro s ⟨U, hU, rfl⟩
    have hset : MeasurableSet[voidMeasurableSpace C] {μ : Measure S | μ U = 0} :=
      MeasurableSpace.measurableSet_generateFrom ⟨U, hU, rfl⟩
    rw [Measure.map_apply hξv hset, Measure.map_apply hηv hset]
    simpa [Set.preimage] using h0 U hU
  have hνν' : ν = ν' := by
    refine Measure.ext_of_generateFrom_of_cover (S := G0) (T := {Set.univ})
      hG0gen (Set.countable_singleton _) hpi (by simp) ?_ ?_ ?_
    · intro t ht
      rw [Set.mem_singleton_iff] at ht
      subst ht
      exact measure_ne_top ν Set.univ
    · intro t ht s hs
      rw [Set.mem_singleton_iff] at ht
      subst ht
      rw [Set.inter_univ]
      exact hνgen s hs
    · intro t ht
      rw [Set.mem_singleton_iff] at ht
      subst ht
      simp
  have hAeq := congrArg (fun r : Measure (Measure S) => r A) hνν'
  rw [Measure.map_apply hξv hA, Measure.map_apply hηv hA] at hAeq
  exact hAeq

/-- [kallenberg2021], Theorem 15.8 (i): for point processes `ξ`, `η` and a dissecting ring,
the simple versions `ξ*` and `η*` have the same law iff `P(ξ U = 0) = P(η U = 0)` for every `U`
in the ring. -/
theorem identDistrib_simpleVersion_iff {Ω Ω' S : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {η : Ω' → Measure S} {C : Set (Set S)}
    (hC : IsDissectingRing C) (hξ : IsPointProcess ξ P) (hη : IsPointProcess η P') :
    IdentDistrib (fun ω ↦ (ξ ω).simpleVersion) (fun ω ↦ (η ω).simpleVersion) P P' ↔
      ∀ U ∈ C, P {ω | ξ ω U = 0} = P' {ω | η ω U = 0} := by
  constructor
  · intro hId U hU
    have hb := hC.isDissectingSemiring.measurableAndBounded U hU
    let A : Set (Measure S) := {μ | μ U = 0}
    have hAmeas : MeasurableSet A := by
      have h := (Measure.measurable_coe hb.1) (measurableSet_singleton (0 : ℝ≥0∞))
      simpa [A, Set.preimage] using h
    have hmap := congrArg (fun r : Measure (Measure S) => r A) hId.map_eq
    rw [Measure.map_apply_of_aemeasurable hId.aemeasurable_fst hAmeas,
        Measure.map_apply_of_aemeasurable hId.aemeasurable_snd hAmeas] at hmap
    have hP : P ((fun ω => (ξ ω).simpleVersion) ⁻¹' A) = P {ω | ξ ω U = 0} := by
      apply measure_congr
      filter_upwards [hξ.ae_isBoundedlyFinite, hξ.ae_isPointMeasure] with ω hbf hpt
      simpa [A] using simpleVersion_apply_eq_zero_iff hbf hpt hb.1 hb.2
    have hP' : P' ((fun ω => (η ω).simpleVersion) ⁻¹' A) = P' {ω | η ω U = 0} := by
      apply measure_congr
      filter_upwards [hη.ae_isBoundedlyFinite, hη.ae_isPointMeasure] with ω hbf hpt
      simpa [A] using simpleVersion_apply_eq_zero_iff hbf hpt hb.1 hb.2
    rw [hP, hP'] at hmap
    exact hmap
  · intro h0
    have hξs : AEMeasurable (fun ω => (ξ ω).simpleVersion) P :=
      (measurable_simpleVersion.comp hξ.measurable).aemeasurable
    have hηs : AEMeasurable (fun ω => (η ω).simpleVersion) P' :=
      (measurable_simpleVersion.comp hη.measurable).aemeasurable
    refine ⟨hξs, hηs, ?_⟩
    let basicCyl : Set (Set (Measure S)) :=
      {A | ∃ B : Set S, MeasurableSet B ∧
        ∃ I : Set ℝ≥0∞, MeasurableSet I ∧ A = {μ | μ B ∈ I}}
    have hbasicMeas : ∀ A ∈ basicCyl, MeasurableSet A := by
      rintro A ⟨B, hB, I, hI, rfl⟩
      simpa [Set.preimage] using (Measure.measurable_coe hB) hI
    have hbasicGen : MeasurableSpace.generateFrom basicCyl =
        (inferInstance : MeasurableSpace (Measure S)) := by
      apply le_antisymm
      · exact MeasurableSpace.generateFrom_le hbasicMeas
      · rw [Measure.instMeasurableSpace]
        refine iSup₂_le fun B hB => ?_
        intro A hA
        rw [MeasurableSpace.measurableSet_comap] at hA
        rcases hA with ⟨I, hI, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom ⟨B, hB, I, hI, rfl⟩
    let TCyl : Set (Set (Measure S)) :=
      {A | ∃ F : Finset (Set (Measure S)), (∀ A0 ∈ F, A0 ∈ basicCyl) ∧
        A = {μ : Measure S | ∀ A0 ∈ F, μ ∈ A0}}
    have hpiTCyl : IsPiSystem TCyl := by
      rintro A ⟨F, hF, rfl⟩ B ⟨F', hF', rfl⟩ _
      refine ⟨F ∪ F', ?_, ?_⟩
      · intro C0 hC0
        rcases Finset.mem_union.mp hC0 with h | h
        · exact hF C0 h
        · exact hF' C0 h
      · ext μ
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
        constructor
        · rintro ⟨h1, h2⟩ C0 hC0
          rcases hC0 with h | h
          · exact h1 C0 h
          · exact h2 C0 h
        · intro h
          exact ⟨fun C0 hC0 => h C0 (Or.inl hC0),
            fun C0 hC0 => h C0 (Or.inr hC0)⟩
    have hgenTCyl : (inferInstance : MeasurableSpace (Measure S)) =
        MeasurableSpace.generateFrom TCyl := by
      symm
      apply le_antisymm
      · apply MeasurableSpace.generateFrom_le
        rintro A ⟨F, hF, rfl⟩
        have hEq : {μ : Measure S | ∀ A0 ∈ F, μ ∈ A0} = ⋂ A0 ∈ F, A0 := by
          ext μ
          simp
        rw [hEq]
        exact Finset.measurableSet_biInter F fun A0 hA0 => hbasicMeas A0 (hF A0 hA0)
      · rw [← hbasicGen]
        apply MeasurableSpace.generateFrom_mono
        intro A hA
        exact ⟨{A}, by simpa using hA, by ext μ; simp⟩
    have hTCyl_eq : ∀ A ∈ TCyl,
        (Measure.map (fun ω => (ξ ω).simpleVersion) P) A =
          (Measure.map (fun ω => (η ω).simpleVersion) P') A := by
      intro A hA
      rcases hA with ⟨F, hF, rfl⟩
      have hAmeas : MeasurableSet {μ : Measure S | ∀ A0 ∈ F, μ ∈ A0} := by
        have hEq : {μ : Measure S | ∀ A0 ∈ F, μ ∈ A0} = ⋂ A0 ∈ F, A0 := by
          ext μ
          simp
        rw [hEq]
        exact Finset.measurableSet_biInter F fun A0 hA0 => hbasicMeas A0 (hF A0 hA0)
      rw [Measure.map_apply_of_aemeasurable hξs hAmeas,
          Measure.map_apply_of_aemeasurable hηs hAmeas]
      let idx := {A0 : Set (Measure S) // A0 ∈ F}
      choose B hB I hI hEq using fun C0 : idx => hF C0.1 C0.2
      have hEx : ∀ C0 : idx, ∃ g : Measure S → ℝ≥0∞,
          Measurable[voidMeasurableSpace C] g ∧
          (∀ μ : Measure S, μ.IsBoundedlyFinite → μ.IsPointMeasure →
            g μ = μ.simpleVersion (B C0)) :=
        fun C0 => exists_measurable_simpleVersion_apply hC (B C0) (hB C0)
      choose g hgm hgeq using hEx
      let Eg : Set (Measure S) := {μ | ∀ C0 : idx, g C0 μ ∈ I C0}
      have hEgmeas : MeasurableSet[voidMeasurableSpace C] Eg := by
        have hEeq : Eg = ⋂ C0 : idx, (g C0) ⁻¹' (I C0) := by
          ext μ
          simp [Eg]
        rw [hEeq]
        exact MeasurableSet.iInter fun C0 => (hgm C0) (hI C0)
      have hξg : ∀ᵐ ω ∂P, ∀ C0 : idx,
          g C0 (ξ ω) ∈ I C0 ↔ (ξ ω).simpleVersion (B C0) ∈ I C0 := by
        have hfin : (Set.univ : Set idx).Finite := Set.finite_univ
        have h : ∀ᵐ ω ∂P, ∀ C0 ∈ (Set.univ : Set idx),
            g C0 (ξ ω) ∈ I C0 ↔ (ξ ω).simpleVersion (B C0) ∈ I C0 :=
          (Set.Finite.eventually_all hfin).2 fun C0 _ => by
            filter_upwards [hξ.ae_isBoundedlyFinite, hξ.ae_isPointMeasure] with ω hbf hpt
            rw [hgeq C0 (ξ ω) hbf hpt]
        simpa using h
      have hηg : ∀ᵐ ω ∂P', ∀ C0 : idx,
          g C0 (η ω) ∈ I C0 ↔ (η ω).simpleVersion (B C0) ∈ I C0 := by
        have hfin : (Set.univ : Set idx).Finite := Set.finite_univ
        have h : ∀ᵐ ω ∂P', ∀ C0 ∈ (Set.univ : Set idx),
            g C0 (η ω) ∈ I C0 ↔ (η ω).simpleVersion (B C0) ∈ I C0 :=
          (Set.Finite.eventually_all hfin).2 fun C0 _ => by
            filter_upwards [hη.ae_isBoundedlyFinite, hη.ae_isPointMeasure] with ω hbf hpt
            rw [hgeq C0 (η ω) hbf hpt]
        simpa using h
      have hξ_pre : P ((fun ω => (ξ ω).simpleVersion) ⁻¹'
          {μ : Measure S | ∀ A0 ∈ F, μ ∈ A0}) = P {ω | ξ ω ∈ Eg} := by
        apply measure_congr
        filter_upwards [hξg] with ω hω
        apply propext
        constructor
        · intro hsimple C0
          have hmem : (ξ ω).simpleVersion ∈ C0.1 := hsimple C0.1 C0.2
          have hmem' : (ξ ω).simpleVersion (B C0) ∈ I C0 := by
            rwa [hEq C0] at hmem
          exact (hω C0).mpr hmem'
        · intro hgA A0 hA0
          let C0 : idx := ⟨A0, hA0⟩
          have hgC : g C0 (ξ ω) ∈ I C0 := hgA C0
          have hmem : (ξ ω).simpleVersion (B C0) ∈ I C0 := (hω C0).mp hgC
          have hmem' : (ξ ω).simpleVersion ∈ C0.1 := by
            rw [hEq C0]
            exact hmem
          simpa [C0] using hmem'
      have hη_pre : P' ((fun ω => (η ω).simpleVersion) ⁻¹'
          {μ : Measure S | ∀ A0 ∈ F, μ ∈ A0}) = P' {ω | η ω ∈ Eg} := by
        apply measure_congr
        filter_upwards [hηg] with ω hω
        apply propext
        constructor
        · intro hsimple C0
          have hmem : (η ω).simpleVersion ∈ C0.1 := hsimple C0.1 C0.2
          have hmem' : (η ω).simpleVersion (B C0) ∈ I C0 := by
            rwa [hEq C0] at hmem
          exact (hω C0).mpr hmem'
        · intro hgA A0 hA0
          let C0 : idx := ⟨A0, hA0⟩
          have hgC : g C0 (η ω) ∈ I C0 := hgA C0
          have hmem : (η ω).simpleVersion (B C0) ∈ I C0 := (hω C0).mp hgC
          have hmem' : (η ω).simpleVersion ∈ C0.1 := by
            rw [hEq C0]
            exact hmem
          simpa [C0] using hmem'
      have hEeq : P {ω | ξ ω ∈ Eg} = P' {ω | η ω ∈ Eg} :=
        measure_preimage_eq_of_voidMeasurable hC hξ hη h0 Eg hEgmeas
      rw [hξ_pre, hEeq, ← hη_pre]
    refine Measure.ext_of_generateFrom_of_iUnion TCyl (fun _ => Set.univ)
      hgenTCyl hpiTCyl ?_ ?_ ?_ hTCyl_eq
    · ext x
      simp
    · intro n
      refine ⟨∅, ?_, ?_⟩
      · simp
      · ext μ
        simp
    · intro n
      exact measure_ne_top _ _

end Kallenberg.Internal.PointProcesses
