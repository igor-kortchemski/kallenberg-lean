/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.InfinitelyDivisible.Exponents
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.MeasureTheory.Function.SimpleFuncDense
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Auxiliary results

[kallenberg2021], exponential formula and independence for Poisson processes.

Lemmas for the proofs of the statements of `Kallenberg.InfinitelyDivisible.Basic`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex Kallenberg
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Kallenberg.Internal.InfinitelyDivisible

variable {d : ℕ}

/-- For a measurable set of finite intensity, the Poisson process value is almost surely a finite
natural number. -/
private lemma ae_poisson_apply_mem_range_natCast {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsPoissonProcess η ν P) {C : Set S} (hC : MeasurableSet C) (hνC : ν C ≠ ∞) :
    ∀ᵐ ω ∂P, η ω C ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞) := by
  have hlaw := h.hasLaw_apply C hC hνC
  have hmeas : MeasurableSet {x : ℝ≥0∞ | x ∉ Set.range (Nat.cast : ℕ → ℝ≥0∞)} :=
    (Set.countable_range _).measurableSet.compl
  have hzero : (poissonMeasure (ν C).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)
      {x | x ∉ Set.range (Nat.cast : ℕ → ℝ≥0∞)} = 0 := by
    rw [Measure.map_apply (measurable_from_nat (α := ℝ≥0∞)) hmeas]
    have : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {x | x ∉ Set.range (Nat.cast : ℕ → ℝ≥0∞)} = ∅ := by
      ext n
      simp
    rw [this, measure_empty]
  have hPzero : P {ω | η ω C ∉ Set.range (Nat.cast : ℕ → ℝ≥0∞)} = 0 := by
    rw [hlaw.measure_eq (p := fun x ↦ x ∉ Set.range (Nat.cast : ℕ → ℝ≥0∞)) hmeas]
    exact hzero
  rw [ae_iff]
  exact hPzero

/-- For a measurable set of finite intensity, the Poisson process value is almost surely finite. -/
private lemma ae_poisson_apply_lt_top {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsPoissonProcess η ν P) {C : Set S} (hC : MeasurableSet C) (hνC : ν C ≠ ∞) :
    ∀ᵐ ω ∂P, η ω C < ∞ := by
  have hnat := ae_poisson_apply_mem_range_natCast h hC hνC
  filter_upwards [hnat] with ω hω
  obtain ⟨n, hn⟩ := hω
  exact (show (η ω) C < ∞ by rw [← hn]; exact ENNReal.coe_lt_top)

/-- Characteristic function of a single Poisson count. -/
private lemma integral_cexp_poisson_apply {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsPoissonProcess η ν P) {C : Set S} (hC : MeasurableSet C) (hνC : ν C ≠ ∞) (t : ℝ) :
    ∫ ω, cexp (((η ω).real C : ℝ) * t * I) ∂P =
      cexp (((ν.real C : ℝ) : ℂ) * (cexp (t * I) - 1)) := by
  let r : ℝ≥0 := (ν C).toNNReal
  let X : Ω → ℝ≥0∞ := fun ω ↦ η ω C
  let Y : Ω → ℝ := fun ω ↦ (η ω C).toReal
  have hlaw := h.hasLaw_apply C hC hνC
  have hXmeas : Measurable X := (Measure.measurable_coe hC).comp h.measurable
  have hYmeas : Measurable Y := ENNReal.measurable_toReal.comp hXmeas
  have hmapY : P.map Y = (poissonMeasure r).map (Nat.cast : ℕ → ℝ) := by
    change P.map (ENNReal.toReal ∘ X) = _
    rw [← Measure.map_map ENNReal.measurable_toReal hXmeas, hlaw.map_eq]
    rw [Measure.map_map ENNReal.measurable_toReal measurable_from_nat]
    congr 1
  have hYreal : ∀ ω, ((η ω).real C : ℝ) = Y ω := by
    intro ω
    simp [Y, measureReal_def]
  calc
    ∫ ω, cexp (((η ω).real C : ℝ) * t * I) ∂P
        = ∫ ω, cexp (Y ω * t * I) ∂P := by
          apply integral_congr_ae
          filter_upwards with ω
          rw [hYreal ω]
    _ = ∫ y, cexp (y * t * I) ∂(P.map Y) := by
          exact (integral_map hYmeas.aemeasurable
            (f := fun y : ℝ ↦ cexp (y * t * I)) (by fun_prop)).symm
    _ = ∫ y, cexp (⟪y, t⟫ * I) ∂(P.map Y) := by
          apply integral_congr_ae
          filter_upwards with y
          rw [Real.inner_apply]
          push_cast
          ring
    _ = charFun (P.map Y) t := (charFun_apply t).symm
    _ = charFun ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) t := by rw [hmapY]
    _ = cexp ((r : ℂ) * (cexp (t * I) - 1)) := charFun_map_cast_poissonMeasure r t
    _ = cexp (((ν.real C : ℝ) : ℂ) * (cexp (t * I) - 1)) := by
          congr 1

/-- Joint independence of Poisson counts on a finite family of pairwise disjoint sets of finite
intensity. -/
private lemma iIndepFun_apply_finset {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω}
    (h : IsPoissonProcess η ν P) {ι : Type*} [Fintype ι]
    (C : ι → Set S) (hC : ∀ i, MeasurableSet (C i)) (hνC : ∀ i, ν (C i) ≠ ∞)
    (hdisj : Pairwise (fun i j ↦ Disjoint (C i) (C j))) :
    iIndepFun (fun i ω ↦ η ω (C i)) P := by
  classical
  let e := Fintype.equivFin ι
  have hfin := h.iIndepFun_apply (Fintype.card ι) (fun k ↦ C (e.symm k))
    (fun k ↦ hC _) (fun k ↦ hνC _)
    (fun k l hkl ↦ hdisj (e.symm.injective.ne hkl))
  exact iIndepFun.of_precomp (g := e.symm) e.symm.surjective hfin

/-- The atoms of the Boolean algebra generated by a family of sets. -/
private def boolAtom {S ι : Type*} (C : ι → Set S) (e : ι → Bool) : Set S :=
  ⋂ i, if e i then C i else (C i)ᶜ

private lemma measurableSet_boolAtom {S ι : Type*} [MeasurableSpace S] [Fintype ι]
    {C : ι → Set S} (hC : ∀ i, MeasurableSet (C i)) (e : ι → Bool) :
    MeasurableSet (boolAtom C e) := by
  unfold boolAtom
  apply MeasurableSet.iInter
  intro i
  by_cases h : e i = true
  · simp [h, hC i]
  · have h' : e i = false := by simpa using h
    simp [h', (hC i).compl]

private lemma disjoint_boolAtom {S ι : Type*} {C : ι → Set S} {e e' : ι → Bool} (h : e ≠ e') :
    Disjoint (boolAtom C e) (boolAtom C e') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  apply h
  funext i
  have hxi := Set.mem_iInter.mp hx i
  have hxi' := Set.mem_iInter.mp hx' i
  by_cases he : e i = true <;> by_cases he' : e' i = true <;> simp_all

private lemma boolAtom_subset_of_eq_true {S ι : Type*} {C : ι → Set S} {e : ι → Bool} {i : ι}
    (he : e i = true) : boolAtom C e ⊆ C i := by
  intro x hx
  have := Set.mem_iInter.mp hx i
  simpa [he] using this

/-- Independence of finite count vectors on two families of measurable subsets of disjoint finite
intensity sets. -/
private lemma indep_counts_finset {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsPoissonProcess η ν P) {A B : Set S} (hAB : Disjoint A B)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (C : ι → Set S) (D : κ → Set S)
    (hC : ∀ i, MeasurableSet (C i)) (hD : ∀ j, MeasurableSet (D j))
    (hνC : ∀ i, ν (C i) ≠ ∞) (hνD : ∀ j, ν (D j) ≠ ∞)
    (hCA : ∀ i, C i ⊆ A) (hDB : ∀ j, D j ⊆ B) :
    IndepFun (fun ω (i : ι) ↦ η ω (C i)) (fun ω (j : κ) ↦ η ω (D j)) P := by
  classical
  let J := ι ⊕ κ
  let E : J → Set S := Sum.elim C D
  have hE : ∀ j : J, MeasurableSet (E j) := by
    rintro (i | j)
    · exact hC i
    · exact hD j
  have hEν : ∀ j : J, ν (E j) ≠ ∞ := by
    rintro (i | j)
    · exact hνC i
    · exact hνD j
  let atoms : (J → Bool) → Set S := boolAtom E
  have hatoms_meas : ∀ e, MeasurableSet (atoms e) := fun e ↦ measurableSet_boolAtom hE e
  let I : Type _ := {e : J → Bool // e ≠ fun _ ↦ false}
  have : Fintype I := by
    dsimp [I]
    infer_instance
  have hIν : ∀ e : I, ν (atoms e.1) ≠ ∞ := by
    intro e
    have hne : e.1 ≠ fun _ ↦ false := e.2
    rw [Function.ne_iff] at hne
    obtain ⟨j, hj⟩ := hne
    have hj' : e.1 j = true := by
      cases h : e.1 j <;> simp_all
    exact ne_top_of_le_ne_top (hEν j) (measure_mono (boolAtom_subset_of_eq_true hj'))
  have hIdisj : Pairwise (fun e e' : I ↦ Disjoint (atoms e.1) (atoms e'.1)) := by
    intro e e' hne
    apply disjoint_boolAtom
    exact fun h ↦ hne (Subtype.ext h)
  have hZ : iIndepFun (fun e : I ↦ fun ω ↦ η ω (atoms e.1)) P :=
    iIndepFun_apply_finset h (fun e : I ↦ atoms e.1) (fun e ↦ hatoms_meas e.1) hIν hIdisj
  have hZmeas : ∀ e : I, Measurable (fun ω ↦ η ω (atoms e.1)) :=
    fun e ↦ (Measure.measurable_coe (hatoms_meas e.1)).comp h.measurable
  let Sidx : Set I := {e | ∃ i : ι, e.1 (Sum.inl i) = true}
  let Tidx : Set I := {e | ∀ i : ι, e.1 (Sum.inl i) = false}
  have hST : Disjoint Sidx Tidx := by
    rw [Set.disjoint_left]
    intro e heS heT
    rcases heS with ⟨i, hi⟩
    exact absurd hi (by simp [heT i])
  have hX := hZ.indepFun_set Sidx Tidx hST hZmeas
  let XA : Ω → (ι → ℝ≥0∞) := fun ω i ↦ η ω (C i)
  let XB : Ω → (κ → ℝ≥0∞) := fun ω j ↦ η ω (D j)
  let ΦA : (Sidx → ℝ≥0∞) → (ι → ℝ≥0∞) :=
    fun v i ↦ ∑ e ∈ Finset.univ.filter (fun e : Sidx ↦ e.1.1 (Sum.inl i) = true), v e
  let ΦB : (Tidx → ℝ≥0∞) → (κ → ℝ≥0∞) :=
    fun v j ↦ ∑ e ∈ Finset.univ.filter (fun e : Tidx ↦ e.1.1 (Sum.inr j) = true), v e
  have hΦA_meas : Measurable ΦA := by
    apply measurable_pi_iff.mpr
    intro i
    exact Finset.measurable_sum _ fun e _ ↦ measurable_pi_apply e
  have hΦB_meas : Measurable ΦB := by
    apply measurable_pi_iff.mpr
    intro j
    exact Finset.measurable_sum _ fun e _ ↦ measurable_pi_apply e
  have hCeq : ∀ i : ι, C i = ⋃ e ∈ Finset.univ.filter (fun e : Sidx ↦ e.1.1 (Sum.inl i) = true),
      atoms e.1.1 := by
    intro i
    ext x
    constructor
    · intro hx
      let e0 : J → Bool := fun j ↦ decide (x ∈ E j)
      have he0 : e0 (Sum.inl i) = true := by simp [e0, E, hx]
      have he0_ne : e0 ≠ fun _ ↦ false := by
        intro hf; rw [hf] at he0; simp at he0
      have he0S : (⟨e0, he0_ne⟩ : I) ∈ Sidx := ⟨i, he0⟩
      let eS : Sidx := ⟨⟨e0, he0_ne⟩, he0S⟩
      have hmem : eS ∈ Finset.univ.filter (fun e : Sidx ↦ e.1.1 (Sum.inl i) = true) := by
        simp [eS, he0]
      refine Set.mem_iUnion.mpr ⟨eS, Set.mem_iUnion.mpr ⟨hmem, ?_⟩⟩
      refine Set.mem_iInter.mpr fun j ↦ ?_
      by_cases hxE : x ∈ E j
      · have h : e0 j = true := by simp [e0, hxE]
        simpa [atoms, boolAtom, eS, h] using hxE
      · have h : e0 j = false := by simp [e0, hxE]
        simpa [atoms, boolAtom, eS, h] using hxE
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨eS, hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨heS, hxa⟩
      have he : eS.1.1 (Sum.inl i) = true := (Finset.mem_filter.mp heS).2
      have hxi := Set.mem_iInter.mp hxa (Sum.inl i)
      simpa [atoms, boolAtom, E, he] using hxi
  have hDeq : ∀ j : κ, D j = ⋃ e ∈ Finset.univ.filter (fun e : Tidx ↦ e.1.1 (Sum.inr j) = true),
      atoms e.1.1 := by
    intro j
    ext x
    constructor
    · intro hx
      let e0 : J → Bool := fun j' ↦ decide (x ∈ E j')
      have he0 : e0 (Sum.inr j) = true := by simp [e0, E, hx]
      have hxa : x ∈ atoms e0 := by
        refine Set.mem_iInter.mpr fun j' ↦ ?_
        by_cases hxE : x ∈ E j'
        · have h : e0 j' = true := by simp [e0, hxE]
          simpa [atoms, boolAtom, h] using hxE
        · have h : e0 j' = false := by simp [e0, hxE]
          simpa [atoms, boolAtom, h] using hxE
      by_cases hall : ∀ i : ι, e0 (Sum.inl i) = false
      · have he0_ne : e0 ≠ fun _ ↦ false := by
          intro hf; rw [hf] at he0; simp at he0
        have he0T : (⟨e0, he0_ne⟩ : I) ∈ Tidx := hall
        let eT : Tidx := ⟨⟨e0, he0_ne⟩, he0T⟩
        have hmem : eT ∈ Finset.univ.filter (fun e : Tidx ↦ e.1.1 (Sum.inr j) = true) := by
          simp [eT, he0]
        refine Set.mem_iUnion.mpr ⟨eT, Set.mem_iUnion.mpr ⟨hmem, ?_⟩⟩
        refine Set.mem_iInter.mpr fun j' ↦ ?_
        by_cases hxE : x ∈ E j'
        · have h : e0 j' = true := by simp [e0, hxE]
          simpa [atoms, boolAtom, eT, h] using hxE
        · have h : e0 j' = false := by simp [e0, hxE]
          simpa [atoms, boolAtom, eT, h] using hxE
      · have hnot : ∃ i : ι, e0 (Sum.inl i) = true := by
          by_contra h
          apply hall
          intro i
          have hi : ¬ (e0 (Sum.inl i) = true) := fun h' ↦ h ⟨i, h'⟩
          simpa using hi
        obtain ⟨i, hei⟩ := hnot
        have hsub : atoms e0 ⊆ C i ∩ D j :=
          Set.subset_inter (boolAtom_subset_of_eq_true hei) (boolAtom_subset_of_eq_true he0)
        have hsub' : C i ∩ D j ⊆ ∅ := by
          rw [← Set.disjoint_iff_inter_eq_empty.mp hAB]
          exact Set.inter_subset_inter (hCA i) (hDB j)
        have hempty : atoms e0 = ∅ := Set.subset_empty_iff.mp (hsub.trans hsub')
        rw [hempty] at hxa
        exact hxa.elim
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨eT, hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨heT, hxa⟩
      have he : eT.1.1 (Sum.inr j) = true := (Finset.mem_filter.mp heT).2
      have hxi := Set.mem_iInter.mp hxa (Sum.inr j)
      simpa [atoms, boolAtom, E, he] using hxi
  have hXA : XA = ΦA ∘ (fun ω (e : Sidx) ↦ η ω (atoms e.1.1)) := by
    funext ω i
    simp only [Function.comp_apply, XA, ΦA]
    calc
      η ω (C i) = η ω (⋃ e ∈ Finset.univ.filter (fun e : Sidx ↦ e.1.1 (Sum.inl i) = true),
          atoms e.1.1) := by rw [hCeq i]
      _ = ∑ e ∈ Finset.univ.filter (fun e : Sidx ↦ e.1.1 (Sum.inl i) = true),
          η ω (atoms e.1.1) := by
            apply measure_biUnion_finset
            · intro e he e' he' hne
              apply disjoint_boolAtom
              intro h
              exact hne (Subtype.ext (Subtype.ext h))
            · intro e he
              exact hatoms_meas e.1.1
  have hXB : XB = ΦB ∘ (fun ω (e : Tidx) ↦ η ω (atoms e.1.1)) := by
    funext ω j
    simp only [Function.comp_apply, XB, ΦB]
    calc
      η ω (D j) = η ω (⋃ e ∈ Finset.univ.filter (fun e : Tidx ↦ e.1.1 (Sum.inr j) = true),
          atoms e.1.1) := by rw [hDeq j]
      _ = ∑ e ∈ Finset.univ.filter (fun e : Tidx ↦ e.1.1 (Sum.inr j) = true),
          η ω (atoms e.1.1) := by
            apply measure_biUnion_finset
            · intro e he e' he' hne
              apply disjoint_boolAtom
              intro h
              exact hne (Subtype.ext (Subtype.ext h))
            · intro e he
              exact hatoms_meas e.1.1
  have hcomp := hX.comp hΦA_meas hΦB_meas
  change XA ⟂ᵢ[P] XB
  rw [hXA, hXB]
  exact hcomp

/-- The measurable space on the space of measures is generated by evaluations at measurable sets. -/
private lemma measure_measurableSpace_eq_generateFrom {S : Type*} [MeasurableSpace S] :
    (Measure.instMeasurableSpace (α := S)) =
      MeasurableSpace.generateFrom { U : Set (Measure S) | ∃ s : Set S, MeasurableSet s ∧
        ∃ E : Set ℝ≥0∞, MeasurableSet E ∧ U = (fun μ : Measure S ↦ μ s) ⁻¹' E } := by
  change (⨆ (s : Set S) (_ : MeasurableSet s),
      (borel ℝ≥0∞).comap (fun μ : Measure S ↦ μ s)) = _
  apply le_antisymm
  · apply iSup_le
    intro s
    apply iSup_le
    intro hs
    rw [MeasurableSpace.comap_eq_generateFrom]
    apply MeasurableSpace.generateFrom_le
    rintro U ⟨E, hE, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨s, hs, E, hE, rfl⟩
  · apply MeasurableSpace.generateFrom_le
    rintro U ⟨s, hs, E, hE, rfl⟩
    have hm : MeasurableSet[(borel ℝ≥0∞).comap (fun μ : Measure S ↦ μ s)]
        ((fun μ : Measure S ↦ μ s) ⁻¹' E) := ⟨E, hE, rfl⟩
    have hle : (borel ℝ≥0∞).comap (fun μ : Measure S ↦ μ s) ≤
        (⨆ (s : Set S) (_ : MeasurableSet s),
          (borel ℝ≥0∞).comap (fun μ : Measure S ↦ μ s)) :=
      le_iSup₂ (f := fun (s : Set S) (_ : MeasurableSet s) ↦
        (borel ℝ≥0∞).comap (fun μ : Measure S ↦ μ s)) s hs
    exact (MeasurableSpace.le_def.mp hle) _ hm

/-- The measurable space generated by the restriction to `A` of the Poisson random measure is
generated by its values on measurable subsets of `A`. -/
private lemma comap_restrict_measurableSpace_eq_generateFrom {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {η : Ω → Measure S}
    {A : Set S} (hA : MeasurableSet A) :
    (Measure.instMeasurableSpace (α := S)).comap (fun ω ↦ (η ω).restrict A) =
      MeasurableSpace.generateFrom { U : Set Ω | ∃ C : Set S, ∃ E : Set ℝ≥0∞,
        MeasurableSet C ∧ C ⊆ A ∧ MeasurableSet E ∧ U = {ω | η ω C ∈ E} } := by
  rw [measure_measurableSpace_eq_generateFrom, MeasurableSpace.comap_generateFrom]
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro t ⟨U, ⟨s, hs, E, hE, rfl⟩, rfl⟩
    have heq : (fun ω ↦ (η ω).restrict A) ⁻¹' ((fun μ : Measure S ↦ μ s) ⁻¹' E) =
        {ω | η ω (s ∩ A) ∈ E} := by
      ext ω
      simp [Measure.restrict_apply hs]
    rw [heq]
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨s ∩ A, E, hs.inter hA, Set.inter_subset_right, hE, rfl⟩
  · apply MeasurableSpace.generateFrom_le
    rintro t ⟨C, E, hC, hCA, hE, rfl⟩
    have heq : {ω | η ω C ∈ E} = (fun ω ↦ (η ω).restrict A) ⁻¹'
        ((fun μ : Measure S ↦ μ C) ⁻¹' E) := by
      ext ω
      simp [Measure.restrict_apply hC, Set.inter_eq_self_of_subset_left hCA]
    refine MeasurableSpace.measurableSet_generateFrom ⟨(fun μ : Measure S ↦ μ C) ⁻¹' E,
      ⟨C, hC, E, hE, rfl⟩, heq.symm⟩

/-- An upper bound for the probability that a Poisson variable with rate at least `1` is at most
`K`. -/
private lemma poissonMeasure_map_Iic_le_bound (K : ℕ) {r : ℝ≥0} (hr : 1 ≤ r) :
    (poissonMeasure r).map (Nat.cast : ℕ → ℝ≥0∞) {x | x ≤ (K : ℝ≥0∞)} ≤
      ENNReal.ofReal ((K + 1 : ℝ) * (r : ℝ) ^ K * Real.exp (-(r : ℝ))) := by
  have hmeas : MeasurableSet {x : ℝ≥0∞ | x ≤ (K : ℝ≥0∞)} := measurableSet_Iic
  have hset : {n : ℕ | (n : ℝ≥0∞) ≤ (K : ℝ≥0∞)} = (Finset.range (K + 1) : Set ℕ) := by
    ext n
    simp
  have hpois : (poissonMeasure r).map (Nat.cast : ℕ → ℝ≥0∞) {x | x ≤ (K : ℝ≥0∞)} =
      ∑ n ∈ Finset.range (K + 1), ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)) := by
    rw [Measure.map_apply measurable_from_nat hmeas]
    change (poissonMeasure r) {n : ℕ | (n : ℝ≥0∞) ≤ (K : ℝ≥0∞)} = _
    rw [hset, poissonMeasure, Measure.sum_apply _ (Finset.measurableSet _)]
    rw [tsum_eq_sum (s := Finset.range (K + 1)) (fun n hn ↦ by
      have hnot : n ∉ (Finset.range (K + 1) : Set ℕ) := by simpa using hn
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_of_notMem hnot,
        mul_zero])]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hmem : n ∈ (Finset.range (K + 1) : Set ℕ) := by simpa using hn
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_of_mem hmem]
    simp
  rw [hpois]
  have hsum_le : ∑ n ∈ Finset.range (K + 1), Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ) ≤
      ∑ _n ∈ Finset.range (K + 1), Real.exp (-(r : ℝ)) * (r : ℝ) ^ K := by
    apply Finset.sum_le_sum
    intro n hn
    have hnr : n ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hn1 : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
    have hpow : (r : ℝ) ^ n ≤ (r : ℝ) ^ K := pow_le_pow_right₀ (by exact_mod_cast hr) hnr
    have hexp : 0 ≤ Real.exp (-(r : ℝ)) := Real.exp_nonneg _
    calc Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ) ≤
        Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / 1 := by
          apply div_le_div_of_nonneg_left (by positivity) (by norm_num) hn1
      _ = Real.exp (-(r : ℝ)) * (r : ℝ) ^ n := by ring
      _ ≤ Real.exp (-(r : ℝ)) * (r : ℝ) ^ K := by gcongr
  have hsum_eq : ∑ _n ∈ Finset.range (K + 1), Real.exp (-(r : ℝ)) * (r : ℝ) ^ K =
      (K + 1 : ℝ) * (r : ℝ) ^ K * Real.exp (-(r : ℝ)) := by
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  calc ∑ n ∈ Finset.range (K + 1), ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ))
      = ENNReal.ofReal
          (∑ n ∈ Finset.range (K + 1), Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun n hn ↦ by positivity)]
    _ ≤ ENNReal.ofReal ((K + 1 : ℝ) * (r : ℝ) ^ K * Real.exp (-(r : ℝ))) := by
          apply ENNReal.ofReal_le_ofReal
          exact hsum_le.trans_eq hsum_eq

/-- For large Poisson rate, the probability of being at most `K` tends to zero. -/
private lemma tendsto_poissonMeasure_map_Iic (K : ℕ) :
    Tendsto (fun r : ℝ≥0 ↦ (poissonMeasure r).map (Nat.cast : ℕ → ℝ≥0∞) {x | x ≤ (K : ℝ≥0∞)})
      atTop (𝓝 0) := by
  have hreal : Tendsto (fun x : ℝ ↦ (K + 1 : ℝ) * x ^ K * Real.exp (-x)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero K).const_mul (K + 1 : ℝ)
    simpa [mul_assoc, mul_comm, mul_left_comm] using h
  have hnn : Tendsto (fun r : ℝ≥0 ↦ (K + 1 : ℝ) * (r : ℝ) ^ K * Real.exp (-(r : ℝ)))
      atTop (𝓝 0) :=
    hreal.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have hbound_tendsto :
      Tendsto (fun r : ℝ≥0 ↦
        ENNReal.ofReal ((K + 1 : ℝ) * (r : ℝ) ^ K * Real.exp (-(r : ℝ)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hnn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tendsto ?_ ?_
  · exact Eventually.of_forall fun r ↦ (bot_le : (0 : ℝ≥0∞) ≤ _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with r hr
    exact poissonMeasure_map_Iic_le_bound K hr

/-- A measurable set of infinite intensity has infinite Poisson process value almost surely. -/
private lemma ae_poisson_apply_eq_top {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsPoissonProcess η ν P) {C : Set S} (hC : MeasurableSet C) (hνC : ν C = ∞) :
    ∀ᵐ ω ∂P, η ω C = ∞ := by
  have : SigmaFinite ν := h.sigmaFinite
  classical
  let D : ℕ → Set S := fun n ↦ disjointed (spanningSets ν) n
  have hDmeas : ∀ n, MeasurableSet (D n) :=
    fun n ↦ MeasurableSet.disjointed (fun i ↦ measurableSet_spanningSets ν i) n
  have hDfin : ∀ n, ν (D n) < ∞ := fun n ↦
    (measure_mono (disjointed_subset (spanningSets ν) n)).trans_lt (measure_spanningSets_lt_top ν n)
  let CN : ℕ → Set S := fun N ↦ C ∩ ⋃ n ∈ Finset.range N, D n
  have hCNmeas : ∀ N, MeasurableSet (CN N) := fun N ↦
    hC.inter (Finset.measurableSet_biUnion _ fun n _ ↦ hDmeas n)
  have hCNsub : ∀ N, CN N ⊆ C := fun N ↦ Set.inter_subset_left
  have hCNfin : ∀ N, ν (CN N) < ∞ := by
    intro N
    have hle : ν (CN N) ≤ ν (⋃ n ∈ Finset.range N, D n) :=
      measure_mono (Set.inter_subset_right)
    exact hle.trans_lt (measure_biUnion_lt_top (Finset.finite_toSet _) fun n _ ↦ hDfin n)
  have hCNmono : Monotone CN := by
    intro N M hNM x hx
    simp only [CN, Set.mem_inter_iff, Set.mem_iUnion] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rcases hx.2 with ⟨n, hn, hxn⟩
    exact ⟨n, Finset.range_mono hNM hn, hxn⟩
  have hCNunion : (⋃ N, CN N) = C := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨N, hxN⟩
      exact hxN.1
    · intro hx
      have hmem : x ∈ ⋃ n, D n := by
        rw [iUnion_disjointed, iUnion_spanningSets]
        exact Set.mem_univ x
      rcases Set.mem_iUnion.mp hmem with ⟨n, hn⟩
      refine Set.mem_iUnion.mpr ⟨n + 1, ⟨hx, ?_⟩⟩
      simp only [Set.mem_iUnion]
      exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hn⟩
  have htend : Tendsto (fun N ↦ ν (CN N)) atTop (𝓝 ∞) := by
    have heq : (⨆ N, ν (CN N)) = ∞ := by
      rw [← hCNmono.measure_iUnion, hCNunion, hνC]
    rw [← heq]
    exact tendsto_atTop_iSup (fun N M hNM ↦ measure_mono (hCNmono hNM))
  let rN : ℕ → ℝ≥0 := fun N ↦ (ν (CN N)).toNNReal
  have hrN_tend : Tendsto rN atTop atTop := by
    rw [← ENNReal.tendsto_coe_nhds_top]
    have heq : (fun N ↦ (rN N : ℝ≥0∞)) = fun N ↦ ν (CN N) := by
      funext N
      exact ENNReal.coe_toNNReal (ne_of_lt (hCNfin N))
    rw [heq]
    exact htend
  have hK : ∀ K : ℕ, P {ω | η ω C ≤ (K : ℝ≥0∞)} = 0 := by
    intro K
    apply le_antisymm _ (bot_le : (0 : ℝ≥0∞) ≤ _)
    have hlim : Tendsto (fun N ↦ ((poissonMeasure (rN N)).map (Nat.cast : ℕ → ℝ≥0∞)
        {x | x ≤ (K : ℝ≥0∞)})) atTop (𝓝 0) :=
      (tendsto_poissonMeasure_map_Iic K).comp hrN_tend
    refine ge_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
    have hsub : {ω | η ω C ≤ (K : ℝ≥0∞)} ⊆ {ω | η ω (CN N) ≤ (K : ℝ≥0∞)} := by
      intro ω hω
      exact le_trans (measure_mono (hCNsub N)) hω
    have hlaw := h.hasLaw_apply (CN N) (hCNmeas N) (ne_of_lt (hCNfin N))
    have hmeasIic : MeasurableSet {x : ℝ≥0∞ | x ≤ (K : ℝ≥0∞)} := measurableSet_Iic
    calc P {ω | η ω C ≤ (K : ℝ≥0∞)}
        ≤ P {ω | η ω (CN N) ≤ (K : ℝ≥0∞)} := measure_mono hsub
      _ = ((poissonMeasure (rN N)).map (Nat.cast : ℕ → ℝ≥0∞)) {x | x ≤ (K : ℝ≥0∞)} := by
            rw [hlaw.measure_eq (p := fun x ↦ x ≤ (K : ℝ≥0∞)) hmeasIic]
  have hfinite : P {ω | η ω C < ∞} = 0 := by
    have hsub : {ω | η ω C < ∞} ⊆ ⋃ K : ℕ, {ω | η ω C ≤ (K : ℝ≥0∞)} := by
      intro ω hω
      obtain ⟨K, hKgt⟩ := exists_nat_gt (η ω C).toReal
      refine Set.mem_iUnion.mpr ⟨K, ?_⟩
      have hne : η ω C ≠ ∞ := ne_of_lt hω
      have htoReal : ENNReal.ofReal (η ω C).toReal = η ω C := ENNReal.ofReal_toReal hne
      change η ω C ≤ (K : ℝ≥0∞)
      rw [← htoReal]
      calc ENNReal.ofReal (η ω C).toReal ≤ ENNReal.ofReal (K : ℝ) :=
            ENNReal.ofReal_le_ofReal (le_of_lt hKgt)
        _ = (K : ℝ≥0∞) := by simp
    apply le_antisymm _ (bot_le : (0 : ℝ≥0∞) ≤ _)
    calc P {ω | η ω C < ∞} ≤ P (⋃ K : ℕ, {ω | η ω C ≤ (K : ℝ≥0∞)}) := measure_mono hsub
      _ = 0 := measure_iUnion_null hK
  rw [ae_iff]
  have hne : P {ω | η ω C ≠ ∞} = 0 := by
    simpa [lt_top_iff_ne_top] using hfinite
  simpa using hne

/-- Independence of the restrictions of a Poisson process to two disjoint measurable sets. -/
theorem indepFun_restrict_poisson {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsPoissonProcess η ν P) {A B : Set S} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) :
    IndepFun (fun ω ↦ (η ω).restrict A) (fun ω ↦ (η ω).restrict B) P := by
  classical
  let f : Ω → Measure S := fun ω ↦ (η ω).restrict A
  let g : Ω → Measure S := fun ω ↦ (η ω).restrict B
  let genA : Set (Set Ω) :=
    { U | ∃ C : Set S, ∃ E : Set ℝ≥0∞, MeasurableSet C ∧ C ⊆ A ∧ MeasurableSet E ∧
      U = {ω | η ω C ∈ E} }
  let genB : Set (Set Ω) :=
    { U | ∃ D : Set S, ∃ F : Set ℝ≥0∞, MeasurableSet D ∧ D ⊆ B ∧ MeasurableSet F ∧
      U = {ω | η ω D ∈ F} }
  have hgenA : (Measure.instMeasurableSpace (α := S)).comap f = MeasurableSpace.generateFrom genA :=
    comap_restrict_measurableSpace_eq_generateFrom hA
  have hgenB : (Measure.instMeasurableSpace (α := S)).comap g = MeasurableSpace.generateFrom genB :=
    comap_restrict_measurableSpace_eq_generateFrom hB
  have hgenA_le : MeasurableSpace.generateFrom genA ≤ (‹MeasurableSpace Ω›) := by
    apply MeasurableSpace.generateFrom_le
    rintro U ⟨C, E, hC, hCA, hE, rfl⟩
    exact ((Measure.measurable_coe hC).comp h.measurable) hE
  have hgenB_le : MeasurableSpace.generateFrom genB ≤ (‹MeasurableSpace Ω›) := by
    apply MeasurableSpace.generateFrom_le
    rintro U ⟨D, F, hD, hDB, hF, rfl⟩
    exact ((Measure.measurable_coe hD).comp h.measurable) hF
  have hind : Indep (MeasurableSpace.generateFrom genA) (MeasurableSpace.generateFrom genB) P := by
    rw [← generateFrom_generatePiSystem_eq (g := genA),
      ← generateFrom_generatePiSystem_eq (g := genB)]
    apply IndepSets.indep' (p1 := generatePiSystem genA) (p2 := generatePiSystem genB)
    · intro U hU
      exact (MeasurableSpace.le_def.mp hgenA_le) U
        (generateFrom_measurableSet_of_generatePiSystem U hU)
    · intro U hU
      exact (MeasurableSpace.le_def.mp hgenB_le) U
        (generateFrom_measurableSet_of_generatePiSystem U hU)
    · exact isPiSystem_generatePiSystem genA
    · exact isPiSystem_generatePiSystem genB
    · rw [IndepSets_iff]
      intro s t hs ht
      have h_pi_A : ∀ b : genA, IsPiSystem ({b.1} : Set (Set Ω)) := fun b ↦
        IsPiSystem.singleton b.1
      have h_pi_B : ∀ b : genB, IsPiSystem ({b.1} : Set (Set Ω)) := fun b ↦
        IsPiSystem.singleton b.1
      have hunionA : (⋃ b : genA, ({b.1} : Set (Set Ω))) = genA := by
        ext U; simp
      have hunionB : (⋃ b : genB, ({b.1} : Set (Set Ω))) = genB := by
        ext U; simp
      rw [← hunionA] at hs
      rw [← hunionB] at ht
      rcases mem_generatePiSystem_iUnion_elim h_pi_A s hs with ⟨T, fT, hsT, hfT⟩
      rcases mem_generatePiSystem_iUnion_elim h_pi_B t ht with ⟨U, fU, htU, hfU⟩
      have hfT' : ∀ b ∈ T, fT b = b.1 := fun b hb ↦ by
        simpa using hfT b hb
      have hfU' : ∀ b ∈ U, fU b = b.1 := fun b hb ↦ by
        simpa using hfU b hb
      have hT_eq : (⋂ b ∈ T, fT b) = ⋂ b ∈ T, b.1 := by
        ext ω
        simp only [Set.mem_iInter]
        constructor
        · intro h b hb
          rw [← hfT' b hb]
          exact h b hb
        · intro h b hb
          rw [hfT' b hb]
          exact h b hb
      have hU_eq : (⋂ b ∈ U, fU b) = ⋂ b ∈ U, b.1 := by
        ext ω
        simp only [Set.mem_iInter]
        constructor
        · intro h b hb
          rw [← hfU' b hb]
          exact h b hb
        · intro h b hb
          rw [hfU' b hb]
          exact h b hb
      rw [hsT, htU, hT_eq, hU_eq]
      choose Cgen Egen hCgen hCAgen hEgen hTeqgen using fun b : genA ↦ b.2
      choose Dgen Fgen hDgen hDBgen hFgen hUeqgen using fun b : genB ↦ b.2
      simp_rw [hTeqgen, hUeqgen]
      let Tfin : Finset genA := T.filter (fun b : genA ↦ ν (Cgen b) ≠ ∞)
      let Tin : Finset genA := T.filter (fun b : genA ↦ ν (Cgen b) = ∞)
      let Ufin : Finset genB := U.filter (fun b : genB ↦ ν (Dgen b) ≠ ∞)
      let Uin : Finset genB := U.filter (fun b : genB ↦ ν (Dgen b) = ∞)
      let sT := ⋂ b ∈ T, {ω | η ω (Cgen b) ∈ Egen b}
      let sU := ⋂ b ∈ U, {ω | η ω (Dgen b) ∈ Fgen b}
      let sTfin := ⋂ b ∈ Tfin, {ω | η ω (Cgen b) ∈ Egen b}
      let sUfin := ⋂ b ∈ Ufin, {ω | η ω (Dgen b) ∈ Fgen b}
      have hT_ae : ∀ᵐ ω ∂P, ∀ b ∈ Tin, η ω (Cgen b) = ∞ := by
        rw [Finset.eventually_all]
        intro b hb
        exact ae_poisson_apply_eq_top h (hCgen b) (Finset.mem_filter.mp hb).2
      have hU_ae : ∀ᵐ ω ∂P, ∀ b ∈ Uin, η ω (Dgen b) = ∞ := by
        rw [Finset.eventually_all]
        intro b hb
        exact ae_poisson_apply_eq_top h (hDgen b) (Finset.mem_filter.mp hb).2
      by_cases hallT : ∀ b ∈ Tin, (∞ : ℝ≥0∞) ∈ Egen b
      · by_cases hallU : ∀ b ∈ Uin, (∞ : ℝ≥0∞) ∈ Fgen b
        · have hEqT : sT =ᵐ[P] sTfin := by
            filter_upwards [hT_ae] with ω hω
            apply propext
            simp only [sT, sTfin, Set.mem_iInter]
            constructor
            · intro h b hb
              exact h b (Finset.mem_filter.mp hb).1
            · intro h b hb
              by_cases hfin : ν (Cgen b) ≠ ∞
              · exact h b (Finset.mem_filter.mpr ⟨hb, hfin⟩)
              · have hbin : b ∈ Tin := Finset.mem_filter.mpr ⟨hb, not_not.mp hfin⟩
                have hinf : η ω (Cgen b) = ∞ := hω b hbin
                have hmem : (∞ : ℝ≥0∞) ∈ Egen b := hallT b hbin
                simpa [hinf] using hmem
          have hEqU : sU =ᵐ[P] sUfin := by
            filter_upwards [hU_ae] with ω hω
            apply propext
            simp only [sU, sUfin, Set.mem_iInter]
            constructor
            · intro h b hb
              exact h b (Finset.mem_filter.mp hb).1
            · intro h b hb
              by_cases hfin : ν (Dgen b) ≠ ∞
              · exact h b (Finset.mem_filter.mpr ⟨hb, hfin⟩)
              · have hbin : b ∈ Uin := Finset.mem_filter.mpr ⟨hb, not_not.mp hfin⟩
                have hinf : η ω (Dgen b) = ∞ := hω b hbin
                have hmem : (∞ : ℝ≥0∞) ∈ Fgen b := hallU b hbin
                simpa [hinf] using hmem
          have hEqInter : sT ∩ sU =ᵐ[P] sTfin ∩ sUfin := by
            filter_upwards [hEqT, hEqU] with ω h1 h2
            apply propext
            constructor
            · intro h
              exact ⟨h1.mp h.1, h2.mp h.2⟩
            · intro h
              exact ⟨h1.mpr h.1, h2.mpr h.2⟩
          rw [measure_congr hEqInter, measure_congr hEqT, measure_congr hEqU]
          let Cfin : Tfin → Set S := fun i ↦ Cgen i.1
          let Dfin : Ufin → Set S := fun j ↦ Dgen j.1
          have hCfin_meas : ∀ i : Tfin, MeasurableSet (Cfin i) := fun i ↦ hCgen i.1
          have hDfin_meas : ∀ j : Ufin, MeasurableSet (Dfin j) := fun j ↦ hDgen j.1
          have hCfin_ν : ∀ i : Tfin, ν (Cfin i) ≠ ∞ := fun i ↦
            (Finset.mem_filter.mp i.2).2
          have hDfin_ν : ∀ j : Ufin, ν (Dfin j) ≠ ∞ := fun j ↦
            (Finset.mem_filter.mp j.2).2
          have hCfin_sub : ∀ i : Tfin, Cfin i ⊆ A := fun i ↦ hCAgen i.1
          have hDfin_sub : ∀ j : Ufin, Dfin j ⊆ B := fun j ↦ hDBgen j.1
          have hX := indep_counts_finset h hAB Cfin Dfin hCfin_meas hDfin_meas hCfin_ν hDfin_ν
            hCfin_sub hDfin_sub
          let UA : Set (Tfin → ℝ≥0∞) := {v | ∀ i : Tfin, v i ∈ Egen i.1}
          let UB : Set (Ufin → ℝ≥0∞) := {v | ∀ j : Ufin, v j ∈ Fgen j.1}
          have hUA : MeasurableSet UA := by
            have hUA_eq : UA = ⋂ i : Tfin, (fun v : Tfin → ℝ≥0∞ ↦ v i) ⁻¹' Egen i.1 := by
              ext v
              simp [UA]
            rw [hUA_eq]
            apply MeasurableSet.iInter
            intro i
            exact (measurable_pi_apply i) (hEgen i.1)
          have hUB : MeasurableSet UB := by
            have hUB_eq : UB = ⋂ j : Ufin, (fun v : Ufin → ℝ≥0∞ ↦ v j) ⁻¹' Fgen j.1 := by
              ext v
              simp [UB]
            rw [hUB_eq]
            apply MeasurableSet.iInter
            intro j
            exact (measurable_pi_apply j) (hFgen j.1)
          have hsTfin_eq : sTfin = (fun ω (i : Tfin) ↦ η ω (Cfin i)) ⁻¹' UA := by
            ext ω
            simp only [sTfin, Set.mem_iInter, Set.mem_preimage, UA, Set.mem_ofPred_eq, Cfin]
            constructor
            · intro h i
              exact h i.1 i.2
            · intro h b hb
              exact h ⟨b, hb⟩
          have hsUfin_eq : sUfin = (fun ω (j : Ufin) ↦ η ω (Dfin j)) ⁻¹' UB := by
            ext ω
            simp only [sUfin, Set.mem_iInter, Set.mem_preimage, UB, Set.mem_ofPred_eq, Dfin]
            constructor
            · intro h j
              exact h j.1 j.2
            · intro h b hb
              exact h ⟨b, hb⟩
          rw [hsTfin_eq, hsUfin_eq]
          exact hX.measure_inter_preimage_eq_mul UA UB hUA hUB
        · -- some set in `Uin` fails to contain `∞`
          have hnot : ¬ ∀ b ∈ Uin, (∞ : ℝ≥0∞) ∈ Fgen b := hallU
          have hex : ∃ b ∈ Uin, (∞ : ℝ≥0∞) ∉ Fgen b := by
            by_contra h
            apply hnot
            intro b hb
            by_contra hmb
            exact h ⟨b, hb, hmb⟩
          obtain ⟨b0, hb0Uin, hb0F⟩ := hex
          have hb0U : b0 ∈ U := (Finset.mem_filter.mp hb0Uin).1
          have hb0ν : ν (Dgen b0) = ∞ := (Finset.mem_filter.mp hb0Uin).2
          have hae : ∀ᵐ ω ∂P, ω ∉ ({ω | η ω (Dgen b0) ∈ Fgen b0} : Set Ω) := by
            filter_upwards [ae_poisson_apply_eq_top h (hDgen b0) hb0ν] with ω hω
            simpa [hω] using hb0F
          have hzero : P {ω | η ω (Dgen b0) ∈ Fgen b0} = 0 := by
            have h := (ae_iff (μ := P)).mp hae
            simpa using h
          have hzero_sU : P sU = 0 := by
            apply le_antisymm _ (bot_le : (0 : ℝ≥0∞) ≤ _)
            calc P sU ≤ P {ω | η ω (Dgen b0) ∈ Fgen b0} := by
                  apply measure_mono
                  intro ω hω
                  have hmem : ω ∈ (⋂ b ∈ U, {ω | η ω (Dgen b) ∈ Fgen b}) := by
                    simpa [sU] using hω
                  exact Set.mem_iInter₂.mp hmem b0 hb0U
              _ = 0 := hzero
          have hzero_inter : P (sT ∩ sU) = 0 := by
            apply le_antisymm _ (bot_le : (0 : ℝ≥0∞) ≤ _)
            calc P (sT ∩ sU) ≤ P sU := measure_mono Set.inter_subset_right
              _ = 0 := hzero_sU
          rw [hzero_inter, hzero_sU]
          simp
      · -- some set in `Tin` fails to contain `∞`
        have hex : ∃ b ∈ Tin, (∞ : ℝ≥0∞) ∉ Egen b := by
          by_contra h
          apply hallT
          intro b hb
          by_contra hmb
          exact h ⟨b, hb, hmb⟩
        obtain ⟨b0, hb0Tin, hb0E⟩ := hex
        have hb0T : b0 ∈ T := (Finset.mem_filter.mp hb0Tin).1
        have hb0ν : ν (Cgen b0) = ∞ := (Finset.mem_filter.mp hb0Tin).2
        have hae : ∀ᵐ ω ∂P, ω ∉ ({ω | η ω (Cgen b0) ∈ Egen b0} : Set Ω) := by
          filter_upwards [ae_poisson_apply_eq_top h (hCgen b0) hb0ν] with ω hω
          simpa [hω] using hb0E
        have hzero : P {ω | η ω (Cgen b0) ∈ Egen b0} = 0 := by
          have h := (ae_iff (μ := P)).mp hae
          simpa using h
        have hzero_sT : P sT = 0 := by
          apply le_antisymm _ (bot_le : (0 : ℝ≥0∞) ≤ _)
          calc P sT ≤ P {ω | η ω (Cgen b0) ∈ Egen b0} := by
                apply measure_mono
                intro ω hω
                have hmem : ω ∈ (⋂ b ∈ T, {ω | η ω (Cgen b) ∈ Egen b}) := by
                  simpa [sT] using hω
                exact Set.mem_iInter₂.mp hmem b0 hb0T
            _ = 0 := hzero
        have hzero_inter : P (sT ∩ sU) = 0 := by
          apply le_antisymm _ (bot_le : (0 : ℝ≥0∞) ≤ _)
          calc P (sT ∩ sU) ≤ P sT := measure_mono Set.inter_subset_left
            _ = 0 := hzero_sT
        rw [hzero_inter, hzero_sT]
        simp
  have hfmeas : Measurable f := by
    apply Measure.measurable_of_measurable_coe
    intro C hC
    simpa [f, Measure.restrict_apply hC, Function.comp_def] using
      (Measure.measurable_coe (hC.inter hA)).comp h.measurable
  have hgmeas : Measurable g := by
    apply Measure.measurable_of_measurable_coe
    intro C hC
    simpa [g, Measure.restrict_apply hC, Function.comp_def] using
      (Measure.measurable_coe (hC.inter hB)).comp h.measurable
  change Indep ((Measure.instMeasurableSpace (α := S)).comap f)
    ((Measure.instMeasurableSpace (α := S)).comap g) P
  rw [hgenA, hgenB]
  exact hind

/-- The exponential formula for a simple function. -/
private lemma integral_cexp_poisson_simple {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {k : ℕ} {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsPoissonProcess η ν P) {A : Set S} (hA : MeasurableSet A) (hνA : ν A ≠ ∞)
    (g : SimpleFunc S (EuclideanSpace ℝ (Fin k))) (u : EuclideanSpace ℝ (Fin k)) :
    ∫ ω, cexp (⟪u, ∫ x in A, g x ∂η ω⟫ * I) ∂P =
      cexp (∫ x in A, (cexp (⟪u, g x⟫ * I) - 1) ∂ν) := by
  classical
  let E := EuclideanSpace ℝ (Fin k)
  let ι := ↥g.range
  let C : ι → Set S := fun i ↦ A ∩ g ⁻¹' {i.1}
  have hCmeas : ∀ i : ι, MeasurableSet (C i) := fun i ↦
    hA.inter (g.measurableSet_fiber i.1)
  have hCsub : ∀ i : ι, C i ⊆ A := fun i ↦ Set.inter_subset_left
  have hνC : ∀ i : ι, ν (C i) ≠ ∞ := fun i ↦
    ne_top_of_le_ne_top hνA (measure_mono (hCsub i))
  have hCdisj : Pairwise (fun i j : ι ↦ Disjoint (C i) (C j)) := by
    intro i j hij
    have hval : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
    rw [Set.disjoint_left]
    intro x hx hx'
    have hxi : g x = i.1 := by simpa [C] using hx.2
    have hxj : g x = j.1 := by simpa [C] using hx'.2
    exact hval (hxi.symm.trans hxj)
  have hI := iIndepFun_apply_finset h C hCmeas hνC hCdisj
  let Y : ι → Ω → ℝ := fun i ω ↦ (η ω).real (C i)
  have hYmeas : ∀ i : ι, Measurable (Y i) := fun i ↦
    ENNReal.measurable_toReal.comp ((Measure.measurable_coe (hCmeas i)).comp h.measurable)
  have hY : iIndepFun Y P := by
    have h' := hI.comp (fun _ ↦ ENNReal.toReal) (fun _ ↦ ENNReal.measurable_toReal)
    simpa [Y, measureReal_def, Function.comp_def] using h'
  let Z : ι → Ω → E := fun i ω ↦ Y i ω • i.1
  have hZfun : ∀ i : ι, Measurable (fun y : ℝ ↦ y • i.1) := fun i ↦ by fun_prop
  have hZmeas : ∀ i : ι, Measurable (Z i) := fun i ↦
    (hZfun i).comp (hYmeas i)
  have hZ : iIndepFun Z P := by
    have h' := hY.comp (fun i y ↦ y • i.1) hZfun
    simpa [Z, Function.comp_def] using h'
  have hcont : Continuous fun y : E ↦ cexp (⟪u, y⟫ * I) := by fun_prop
  have hchar := hZ.charFun_map_sum_eq_prod (fun i ↦ (hZmeas i).aemeasurable)
  have hInt_g : ∀ᵐ ω ∂P, IntegrableOn g A (η ω) := by
    filter_upwards [ae_poisson_apply_lt_top h hA hνA] with ω hωA
    have : IsFiniteMeasure ((η ω).restrict A) := ⟨by simpa using hωA⟩
    exact SimpleFunc.integrable_of_isFiniteMeasure (μ := (η ω).restrict A) g
  have hsum_eq : ∀ᵐ ω ∂P, ∫ x in A, g x ∂η ω = ∑ i : ι, Z i ω := by
    filter_upwards [hInt_g] with ω hω
    rw [show ∫ x in A, g x ∂η ω = ∫ x, g x ∂((η ω).restrict A) from rfl]
    rw [SimpleFunc.integral_eq_sum g hω, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hYeq : ((η ω).restrict A).real (g ⁻¹' {i.1}) = Y i ω := by
      simp [Y, C, measureReal_def, Measure.restrict_apply (g.measurableSet_fiber i.1),
        Set.inter_comm]
    rw [hYeq]
  have hflow_meas : Measurable (fun ω ↦ ∑ i : ι, Z i ω) :=
    Finset.measurable_sum _ fun i _ ↦ hZmeas i
  have hleft : ∫ ω, cexp (⟪u, ∫ x in A, g x ∂η ω⟫ * I) ∂P =
      charFun (P.map (fun ω ↦ ∑ i : ι, Z i ω)) u := by
    rw [charFun_apply]
    calc ∫ ω, cexp (⟪u, ∫ x in A, g x ∂η ω⟫ * I) ∂P
        = ∫ ω, cexp (⟪∫ x in A, g x ∂η ω, u⟫ * I) ∂P := by
            apply integral_congr_ae
            filter_upwards with ω
            simp [real_inner_comm]
      _ = ∫ ω, cexp (⟪∑ i : ι, Z i ω, u⟫ * I) ∂P := by
            apply integral_congr_ae
            filter_upwards [hsum_eq] with ω hω
            rw [hω]
      _ = ∫ y, cexp (⟪y, u⟫ * I) ∂(P.map (fun ω ↦ ∑ i : ι, Z i ω)) := by
            exact (integral_map hflow_meas.aemeasurable
              (f := fun y : E ↦ cexp (⟪y, u⟫ * I)) (by fun_prop)).symm
  have hterm : ∀ i : ι, charFun (P.map (Z i)) u =
      cexp (((ν.real (C i) : ℝ) : ℂ) * (cexp (⟪u, i.1⟫ * I) - 1)) := by
    intro i
    have h1 : charFun (P.map (Z i)) u = ∫ ω, cexp (⟪u, Z i ω⟫ * I) ∂P := by
      rw [charFun_apply]
      calc ∫ y, cexp (⟪y, u⟫ * I) ∂(P.map (Z i))
          = ∫ ω, cexp (⟪Z i ω, u⟫ * I) ∂P :=
              integral_map (hZmeas i).aemeasurable (f := fun y : E ↦ cexp (⟪y, u⟫ * I))
                (by fun_prop)
        _ = ∫ ω, cexp (⟪u, Z i ω⟫ * I) ∂P := by
              apply integral_congr_ae
              filter_upwards with ω
              simp [real_inner_comm]
    rw [h1]
    have h2 : ∫ ω, cexp (⟪u, Z i ω⟫ * I) ∂P =
        ∫ ω, cexp (((η ω).real (C i) : ℝ) * ⟪u, i.1⟫ * I) ∂P := by
      apply integral_congr_ae
      filter_upwards with ω
      simp [Z, Y, real_inner_smul_right]
    rw [h2]
    exact integral_cexp_poisson_apply h (hCmeas i) (hνC i) ⟪u, i.1⟫
  have hC_union : (⋃ i : ι, C i) = A := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
      exact hi.1
    · intro hx
      let i : ι := ⟨g x, g.mem_range_self x⟩
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      exact ⟨hx, by simp [i]⟩
  let hc : S → ℂ := fun x ↦ cexp (⟪u, g x⟫ * I) - 1
  have hc_meas : Measurable hc :=
    (hcont.measurable.comp g.measurable).sub measurable_const
  have hc_bound : ∀ x, ‖hc x‖ ≤ 2 := by
    intro x
    calc ‖cexp (⟪u, g x⟫ * I) - 1‖ ≤ ‖cexp (⟪u, g x⟫ * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
        rw [Complex.norm_exp_ofReal_mul_I]; norm_num
  have hc_intOn : ∀ i : ι, IntegrableOn hc (C i) ν := by
    intro i
    apply IntegrableOn.of_bound (lt_top_iff_ne_top.mpr (hνC i)) hc_meas.aestronglyMeasurable 2
    filter_upwards with x
    exact hc_bound x
  have hC_eval : ∀ (i : ι) (x : S), x ∈ C i → g x = i.1 := by
    intro i x hx
    have hx2 : x ∈ g ⁻¹' {i.1} := hx.2
    simpa using hx2
  have hC_integral : ∀ i : ι, ∫ x in C i, hc x ∂ν =
      ((ν.real (C i) : ℝ) : ℂ) * (cexp (⟪u, i.1⟫ * I) - 1) := by
    intro i
    have h_eq : ∫ x in C i, hc x ∂ν =
        ∫ x in C i, (cexp (⟪u, i.1⟫ * I) - 1) ∂ν := by
      apply setIntegral_congr_fun (hCmeas i)
      intro x hx
      simp [hc, hC_eval i x hx]
    rw [h_eq, setIntegral_const]
    simp [Complex.real_smul]
  have hsum_int : ∫ x in A, hc x ∂ν =
      ∑ i : ι, (((ν.real (C i) : ℝ) : ℂ) * (cexp (⟪u, i.1⟫ * I) - 1)) := by
    calc ∫ x in A, hc x ∂ν
        = ∫ x in ⋃ i : ι, C i, hc x ∂ν := by rw [hC_union]
      _ = ∑ i : ι, ∫ x in C i, hc x ∂ν :=
            integral_iUnion_fintype (fun i ↦ hCmeas i) hCdisj (fun i ↦ hc_intOn i)
      _ = ∑ i : ι, (((ν.real (C i) : ℝ) : ℂ) * (cexp (⟪u, i.1⟫ * I) - 1)) :=
            Finset.sum_congr rfl fun i _ ↦ hC_integral i
  calc ∫ ω, cexp (⟪u, ∫ x in A, g x ∂η ω⟫ * I) ∂P
      = charFun (P.map (fun ω ↦ ∑ i : ι, Z i ω)) u := hleft
    _ = ∏ i : ι, charFun (P.map (Z i)) u := by
          have hsum_fun : (∑ i : ι, Z i) = fun ω ↦ ∑ i : ι, Z i ω := by
            funext ω
            simp [Finset.sum_apply]
          rw [hsum_fun] at hchar
          simpa [Finset.prod_apply] using congrFun hchar u
    _ = ∏ i : ι, cexp (((ν.real (C i) : ℝ) : ℂ) * (cexp (⟪u, i.1⟫ * I) - 1)) :=
          Finset.prod_congr rfl fun i _ ↦ hterm i
    _ = cexp (∑ i : ι, (((ν.real (C i) : ℝ) : ℂ) * (cexp (⟪u, i.1⟫ * I) - 1))) := by
          rw [← Complex.exp_sum]
    _ = cexp (∫ x in A, (cexp (⟪u, g x⟫ * I) - 1) ∂ν) := by
          rw [hsum_int]

/-- For a measurable function on a set of finite intensity, almost every Poisson integral is
integrable: the level sets of the norm are integer-valued and decrease to the empty set. -/
private lemma ae_integrableOn_poisson {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {k : ℕ} {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsPoissonProcess η ν P) {A : Set S} (hA : MeasurableSet A) (hνA : ν A ≠ ∞)
    {f : S → EuclideanSpace ℝ (Fin k)} (hf : Measurable f) :
    ∀ᵐ ω ∂P, IntegrableOn f A (η ω) := by
  classical
  let C : ℕ → Set S := fun N ↦ A ∩ {x | (N : ℝ) < ‖f x‖}
  have hCmeas : ∀ N, MeasurableSet (C N) := fun N ↦
    hA.inter ((measurableSet_Ioi (a := (N : ℝ))).preimage hf.norm)
  have hCsub : ∀ N, C N ⊆ A := fun N ↦ Set.inter_subset_left
  have hνC : ∀ N, ν (C N) ≠ ∞ := fun N ↦
    ne_top_of_le_ne_top hνA (measure_mono (hCsub N))
  have hnat_all : ∀ᵐ ω ∂P, ∀ N : ℕ, η ω (C N) ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞) := by
    rw [ae_all_iff]
    intro N
    exact ae_poisson_apply_mem_range_natCast h (hCmeas N) (hνC N)
  filter_upwards [ae_poisson_apply_lt_top h hA hνA, hnat_all] with ω hωA hωnat
  let μ := (η ω).restrict A
  have hμC : ∀ N, μ (C N) = η ω (C N) := fun N ↦ by
    rw [Measure.restrict_apply (hCmeas N), Set.inter_eq_self_of_subset_left (hCsub N)]
  have hCanti : Antitone C := by
    intro N M hNM x hx
    simp only [C, Set.mem_inter_iff] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have hM : (M : ℝ) < ‖f x‖ := by simpa using hx.2
    have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
    simpa using (lt_of_le_of_lt hNM' hM)
  have hCinter : (⋂ N, C N) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hlt : ∀ N : ℕ, (N : ℝ) < ‖f x‖ := fun N ↦ by
      have hN : x ∈ C N := hx N
      simp only [C, Set.mem_inter_iff] at hN
      exact hN.2
    obtain ⟨N, hN⟩ := exists_nat_gt ‖f x‖
    exact absurd (hlt N) (not_lt.mpr (le_of_lt hN))
  have hlim : Tendsto (fun N ↦ μ (C N)) atTop (𝓝 (μ (⋂ N, C N))) :=
    tendsto_measure_iInter_atTop (fun N ↦ (hCmeas N).nullMeasurableSet) hCanti
      ⟨0, by
        rw [hμC 0]
        exact ne_top_of_le_ne_top (ne_of_lt hωA) (measure_mono (hCsub 0))⟩
  have htend : Tendsto (fun N ↦ η ω (C N)) atTop (𝓝 0) := by
    have hlim' : Tendsto (fun N ↦ μ (C N)) atTop (𝓝 0) := by
      simpa [hCinter] using hlim
    simpa [hμC] using hlim'
  have hev : ∀ᶠ N in atTop, η ω (C N) < (1 : ℝ≥0∞) :=
    htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  rcases eventually_atTop.mp hev with ⟨N0, hN0⟩
  have hN0lt : η ω (C N0) < (1 : ℝ≥0∞) := hN0 N0 le_rfl
  rcases hωnat N0 with ⟨n, hn⟩
  have hn0 : n = 0 := by
    have hlt : (n : ℝ≥0∞) < ((1 : ℕ) : ℝ≥0∞) := by simpa [hn] using hN0lt
    have hlt' : n < 1 := by exact_mod_cast hlt
    omega
  have hzero : μ (C N0) = 0 := by
    rw [hμC N0, ← hn, hn0]
    simp
  have hmeas_s : MeasurableSet {x : S | (N0 : ℝ) < ‖f x‖} :=
    (measurableSet_Ioi (a := (N0 : ℝ))).preimage hf.norm
  have hμs : μ {x : S | (N0 : ℝ) < ‖f x‖} = μ (C N0) := by
    simp only [μ, Measure.restrict_apply' hA]
    congr 1
    ext x
    simp [C]
    tauto
  have hnull : μ {x : S | (N0 : ℝ) < ‖f x‖} = 0 := by
    rw [hμs, hzero]
  have hbdd : ∀ᵐ x ∂μ, ‖f x‖ ≤ (N0 : ℝ) := by
    have h : ∀ᵐ x ∂μ, ¬ ((N0 : ℝ) < ‖f x‖) :=
      (ae_iff (μ := μ) (p := fun x ↦ ¬ ((N0 : ℝ) < ‖f x‖))).mpr (by simpa using hnull)
    filter_upwards [h] with x hx
    exact le_of_not_gt hx
  exact IntegrableOn.of_bound hωA hf.aestronglyMeasurable.restrict (N0 : ℝ) hbdd

/-- [kallenberg2021], Lemma 7.1: the exponential formula for the Poisson integral of a measurable
map into `ℝ^k`, together with a.e. integrability and a.e. measurability of the integral. -/
theorem integral_cexp_poisson {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {k : ℕ}
    {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsPoissonProcess η ν P) {A : Set S} (hA : MeasurableSet A) (hνA : ν A ≠ ∞)
    {f : S → EuclideanSpace ℝ (Fin k)} (hf : Measurable f) (u : EuclideanSpace ℝ (Fin k)) :
    AEMeasurable (fun ω ↦ ∫ x in A, f x ∂η ω) P ∧ (∀ᵐ ω ∂P, IntegrableOn f A (η ω)) ∧
      ∫ ω, cexp (⟪u, ∫ x in A, f x ∂η ω⟫ * I) ∂P =
        cexp (∫ x in A, (cexp (⟪u, f x⟫ * I) - 1) ∂ν) := by
  classical
  let E := EuclideanSpace ℝ (Fin k)
  let g : ℕ → SimpleFunc S E := fun n ↦
    SimpleFunc.approxOn f hf (Set.range f ∪ {0}) 0 (by simp) n
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦ (g n).measurable
  have hg_tend : ∀ x : S, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := fun x ↦
    SimpleFunc.tendsto_approxOn hf (s := Set.range f ∪ {0}) (by simp)
      (subset_closure (by simp))
  have hg_bound : ∀ n x, ‖g n x‖ ≤ 2 * ‖f x‖ := by
    intro n x
    have h := SimpleFunc.norm_approxOn_zero_le (f := f) hf (s := Set.range f ∪ {0})
      (by simp) x n
    have h' : ‖g n x‖ ≤ ‖f x‖ + ‖f x‖ := by simpa [g] using h
    linarith
  have hInt_f : ∀ᵐ ω ∂P, IntegrableOn f A (η ω) :=
    ae_integrableOn_poisson h hA hνA hf
  have hConv_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∫ x in A, g n x ∂η ω) atTop
      (𝓝 (∫ x in A, f x ∂η ω)) := by
    filter_upwards [hInt_f] with ω hω
    have hbound_int : Integrable (fun x ↦ 3 * ‖f x‖) ((η ω).restrict A) := by
      have hnorm : Integrable (fun x ↦ ‖f x‖) ((η ω).restrict A) := hω.norm
      simpa [mul_comm] using hnorm.const_mul 3
    apply tendsto_integral_of_dominated_convergence
      (F := fun n x ↦ g n x) (f := fun x ↦ f x) (bound := fun x ↦ 3 * ‖f x‖)
    · intro n
      exact (hg_meas n).aestronglyMeasurable
    · exact hbound_int
    · intro n
      filter_upwards with x
      have hfx : 0 ≤ ‖f x‖ := norm_nonneg _
      have h2 := hg_bound n x
      nlinarith
    · filter_upwards with x
      exact hg_tend x
  let F : ℕ → Ω → E := fun n ω ↦
    ∑ v ∈ (g n).range, ((η ω).real (A ∩ (g n) ⁻¹' {v})) • v
  have hF_meas : ∀ n, Measurable (F n) := by
    intro n
    apply Finset.measurable_sum
    intro v hv
    have hCn : MeasurableSet (A ∩ (g n) ⁻¹' {v}) :=
      hA.inter ((g n).measurableSet_fiber v)
    have hreal_meas : Measurable (fun ω : Ω ↦ (η ω).real (A ∩ (g n) ⁻¹' {v})) := by
      have hcoe : Measurable (fun ω : Ω ↦ (η ω) (A ∩ (g n) ⁻¹' {v})) :=
        (Measure.measurable_coe hCn).comp h.measurable
      simpa [measureReal_def, Function.comp_def] using ENNReal.measurable_toReal.comp hcoe
    exact hreal_meas.smul_const v
  have hF_ae : ∀ n, (fun ω ↦ ∫ x in A, g n x ∂η ω) =ᵐ[P] F n := by
    intro n
    filter_upwards [ae_poisson_apply_lt_top h hA hνA] with ω hωA
    have : IsFiniteMeasure ((η ω).restrict A) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hωA⟩
    rw [show ∫ x in A, g n x ∂η ω = ∫ x, g n x ∂((η ω).restrict A) from rfl]
    rw [SimpleFunc.integral_eq_sum (g n)
      (SimpleFunc.integrable_of_isFiniteMeasure (μ := (η ω).restrict A) (g n))]
    simp only [F]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hrestrict : ((η ω).restrict A).real ((g n) ⁻¹' {v}) =
        (η ω).real (A ∩ (g n) ⁻¹' {v}) := by
      simp [measureReal_def, Measure.restrict_apply ((g n).measurableSet_fiber v), Set.inter_comm]
    rw [hrestrict]
  have hAEM_simple : ∀ n, AEMeasurable (fun ω ↦ ∫ x in A, g n x ∂η ω) P :=
    fun n ↦ (hF_meas n).aemeasurable.congr (hF_ae n).symm
  have hAEM_f : AEMeasurable (fun ω ↦ ∫ x in A, f x ∂η ω) P :=
    aemeasurable_of_tendsto_metrizable_ae' hAEM_simple hConv_ae
  have hcont : Continuous fun y : E ↦ cexp (⟪u, y⟫ * I) := by fun_prop
  have hConv_cexp : Tendsto
      (fun n ↦ ∫ ω, cexp (⟪u, ∫ x in A, g n x ∂η ω⟫ * I) ∂P) atTop
      (𝓝 (∫ ω, cexp (⟪u, ∫ x in A, f x ∂η ω⟫ * I) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (bound := fun _ : Ω ↦ (1 : ℝ))
    · intro n
      exact hcont.comp_aestronglyMeasurable (hAEM_simple n).aestronglyMeasurable
    · exact integrable_const 1
    · intro n
      filter_upwards with ω
      simp
    · filter_upwards [hConv_ae] with ω hω
      exact (hcont.tendsto (∫ x in A, f x ∂η ω)).comp hω
  have hConv_RHS : Tendsto
      (fun n ↦ ∫ x in A, (cexp (⟪u, g n x⟫ * I) - 1) ∂ν) atTop
      (𝓝 (∫ x in A, (cexp (⟪u, f x⟫ * I) - 1) ∂ν)) := by
    have : IsFiniteMeasure (ν.restrict A) :=
      ⟨by simpa [Measure.restrict_apply_univ] using (lt_top_iff_ne_top.mpr hνA)⟩
    apply tendsto_integral_of_dominated_convergence
      (F := fun n x ↦ cexp (⟪u, g n x⟫ * I) - 1)
      (f := fun x ↦ cexp (⟪u, f x⟫ * I) - 1)
      (bound := fun _ : S ↦ (2 : ℝ))
    · intro n
      exact ((hcont.measurable.comp (hg_meas n)).sub measurable_const).aestronglyMeasurable
    · exact integrable_const 2
    · intro n
      filter_upwards with x
      calc ‖cexp (⟪u, g n x⟫ * I) - 1‖
          ≤ ‖cexp (⟪u, g n x⟫ * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by
              rw [Complex.norm_exp_ofReal_mul_I]
              norm_num
    · filter_upwards with x
      exact ((hcont.tendsto (f x)).comp (hg_tend x)).sub tendsto_const_nhds
  have hcexp_conv : Tendsto
      (fun n ↦ cexp (∫ x in A, (cexp (⟪u, g n x⟫ * I) - 1) ∂ν)) atTop
      (𝓝 (cexp (∫ x in A, (cexp (⟪u, f x⟫ * I) - 1) ∂ν))) :=
    (Complex.continuous_exp.tendsto _).comp hConv_RHS
  have hL_via_simple : Tendsto
      (fun n ↦ ∫ ω, cexp (⟪u, ∫ x in A, g n x ∂η ω⟫ * I) ∂P) atTop
      (𝓝 (cexp (∫ x in A, (cexp (⟪u, f x⟫ * I) - 1) ∂ν))) := by
    refine hcexp_conv.congr' ?_
    filter_upwards with n
    exact (integral_cexp_poisson_simple h hA hνA (g n) u).symm
  refine ⟨hAEM_f, hInt_f, ?_⟩
  exact tendsto_nhds_unique hConv_cexp hL_via_simple

end Kallenberg.Internal.InfinitelyDivisible
