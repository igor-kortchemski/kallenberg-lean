/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.SymmetricPointProcess
public import Kallenberg.Internal.PointProcesses.QuantileMap

/-! # CellPermutation

Measure-preserving permutations and maps of measurable cells, and the resulting invariance of
symmetric point process counts under permutations of equal-mass cells. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval Asymptotics

namespace Kallenberg.Internal.PointProcesses

/-- Normalizing the restriction of a measure to a set of positive finite mass gives a probability
measure. -/
lemma isProbabilityMeasure_normalized_restrict {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {C : Set S} (hpos : 0 < μ C) (hfin : μ C < ∞) :
    IsProbabilityMeasure ((μ C)⁻¹ • μ.restrict C) := by
  constructor
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hpos.ne' hfin.ne

/-- Normalizing the restriction of an atomless measure to a measurable set preserves atomlessness.
-/
lemma nullSingletonClass_normalized_restrict {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] {μ : Measure S} [NullSingletonClass μ] (C : Set S) :
    NullSingletonClass ((μ C)⁻¹ • μ.restrict C) := by
  refine ⟨fun x => ?_⟩
  rw [Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton x)]
  have h0 : μ ({x} ∩ C) = 0 := measure_mono_null Set.inter_subset_left (measure_singleton x)
  rw [h0, smul_eq_mul, mul_zero]

/-- An atomless probability measure restricted to a set of positive finite mass admits a measurable
distribution map to the unit interval and a measurable quantile inverse that is injective off a null
set. -/
lemma exists_cdfMap_and_quantile_restrict_inj {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] {μ : Measure S} [NullSingletonClass μ] {C : Set S}
    (hpos : 0 < μ C) (hfin : μ C < ∞) :
    ∃ (g : S → I) (q : I → S) (N : Set S), Measurable g ∧ Measurable q ∧
      MeasurePreserving g ((μ C)⁻¹ • μ.restrict C) volume ∧
      MeasurePreserving q volume ((μ C)⁻¹ • μ.restrict C) ∧
      (∀ᵐ u ∂volume, g (q u) = u) ∧
      MeasurableSet N ∧ ((μ C)⁻¹ • μ.restrict C) N = 0 ∧ Set.InjOn g Nᶜ := by
  have := isProbabilityMeasure_normalized_restrict (μ := μ) hpos hfin
  have := nullSingletonClass_normalized_restrict (μ := μ) C
  obtain ⟨g, N, q, hg, hgmp, hNm, hN0, hInj, hq, hqmp, hgq⟩ :=
    exists_cdfMap_and_quantile (m := (μ C)⁻¹ • μ.restrict C)
  exact ⟨g, q, N, hg, hq, hgmp, hqmp, hgq, hNm, hN0, hInj⟩

private lemma exists_cdfMap_and_quantile_restrict {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] {μ : Measure S} [NullSingletonClass μ] {C : Set S}
    (hpos : 0 < μ C) (hfin : μ C < ∞) :
    ∃ (g : S → I) (q : I → S), Measurable g ∧ Measurable q ∧
      MeasurePreserving g ((μ C)⁻¹ • μ.restrict C) volume ∧
      MeasurePreserving q volume ((μ C)⁻¹ • μ.restrict C) ∧
      ∀ᵐ u ∂volume, g (q u) = u :=
  let ⟨g, q, _, hg, hq, hgmp, hqmp, hgq, _⟩ := exists_cdfMap_and_quantile_restrict_inj hpos hfin
  ⟨g, q, hg, hq, hgmp, hqmp, hgq⟩

open Classical in
private noncomputable def cellPiecewise {S : Type*} {N : ℕ} (C : Fin N → Set S)
    (F : Fin N → S → S) (x : S) : S :=
  if h : ∃ i, x ∈ C i then F h.choose x else x

private lemma cellPiecewise_apply_of_mem {S : Type*} {N : ℕ} {C : Fin N → Set S}
    (hCdisj : Pairwise fun i j => Disjoint (C i) (C j)) {F : Fin N → S → S}
    {i : Fin N} {x : S} (hx : x ∈ C i) : cellPiecewise C F x = F i x := by
  classical
  have hex : ∃ j, x ∈ C j := ⟨i, hx⟩
  have hmem : x ∈ C hex.choose := hex.choose_spec
  have hchoose : hex.choose = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hCdisj hne) hmem hx
  simp only [cellPiecewise, hex, dite_true, hchoose]

private lemma cellPiecewise_apply_of_notMem {S : Type*} {N : ℕ} {C : Fin N → Set S}
    {F : Fin N → S → S} {x : S} (hx : ∀ i, x ∉ C i) : cellPiecewise C F x = x := by
  classical
  have hex : ¬ ∃ i, x ∈ C i := fun h => hx h.choose h.choose_spec
  simp only [cellPiecewise, hex, dite_false]

private lemma measurable_cellPiecewise {S : Type*} [MeasurableSpace S] {N : ℕ}
    {C : Fin N → Set S} (hCm : ∀ i, MeasurableSet (C i))
    (hCdisj : Pairwise fun i j => Disjoint (C i) (C j)) {F : Fin N → S → S}
    (hFm : ∀ i, Measurable (F i)) : Measurable (cellPiecewise C F) := by
  intro A hA
  have hpre : cellPiecewise C F ⁻¹' A =
      (⋃ i : Fin N, C i ∩ F i ⁻¹' A) ∪ ((⋃ i : Fin N, C i)ᶜ ∩ A) := by
    ext x
    constructor
    · intro hx
      change cellPiecewise C F x ∈ A at hx
      by_cases hex : ∃ i, x ∈ C i
      · have hval : cellPiecewise C F x = F hex.choose x := by
          classical
          simp only [cellPiecewise, hex, dite_true]
        rw [hval] at hx
        exact Or.inl (Set.mem_iUnion.2 ⟨hex.choose, hex.choose_spec, hx⟩)
      · have hval : cellPiecewise C F x = x := by
          classical
          simp only [cellPiecewise, hex, dite_false]
        rw [hval] at hx
        exact Or.inr ⟨fun hmem => hex (Set.mem_iUnion.1 hmem), hx⟩
    · rintro (hx | hx)
      · rcases Set.mem_iUnion.1 hx with ⟨i, hi, hFi⟩
        have hval : cellPiecewise C F x = F i x := cellPiecewise_apply_of_mem hCdisj hi
        rw [Set.mem_preimage, hval]
        exact hFi
      · rcases hx with ⟨hnotin, hxA⟩
        have hval : cellPiecewise C F x = x :=
          cellPiecewise_apply_of_notMem fun i hi => hnotin (Set.mem_iUnion.2 ⟨i, hi⟩)
        rw [Set.mem_preimage, hval]
        exact hxA
  rw [hpre]
  exact (MeasurableSet.iUnion fun i => (hCm i).inter (hFm i hA)).union
    ((MeasurableSet.iUnion hCm).compl.inter hA)

private lemma measurePreserving_cellPiecewise {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {N : ℕ} [NeZero N] {C : Fin N → Set S} (hCm : ∀ i, MeasurableSet (C i))
    (hCdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hCpos : 0 < μ (C 0)) (hCfin : μ (C 0) < ∞) (hCμ : ∀ i, μ (C i) = μ (C 0))
    (perm : Equiv.Perm (Fin N)) {F : Fin N → S → S} (hFm : ∀ i, Measurable (F i))
    (hFmp : ∀ i, MeasurePreserving (F i) ((μ (C i))⁻¹ • μ.restrict (C i))
      ((μ (C (perm i)))⁻¹ • μ.restrict (C (perm i)))) :
    MeasurePreserving (cellPiecewise C F) μ μ := by
  let c : ℝ≥0∞ := μ (C 0)
  have hfm : Measurable (cellPiecewise C F) := measurable_cellPiecewise hCm hCdisj hFm
  have hpush_i : ∀ i, (μ.restrict (C i)).map (F i) = μ.restrict (C (perm i)) := by
    intro i
    have hci : (μ (C i))⁻¹ = c⁻¹ := by dsimp [c]; rw [hCμ i]
    have hcsig : (μ (C (perm i)))⁻¹ = c⁻¹ := by dsimp [c]; rw [hCμ (perm i)]
    calc
      (μ.restrict (C i)).map (F i)
          = c • ((c⁻¹ • μ.restrict (C i)).map (F i)) := by
              rw [Measure.map_smul (c⁻¹) (hFm i).aemeasurable, smul_smul]
              rw [ENNReal.mul_inv_cancel hCpos.ne' hCfin.ne, one_smul]
      _ = c • (((μ (C i))⁻¹ • μ.restrict (C i)).map (F i)) := by rw [← hci]
      _ = c • ((μ (C (perm i)))⁻¹ • μ.restrict (C (perm i))) := by rw [(hFmp i).map_eq]
      _ = c • (c⁻¹ • μ.restrict (C (perm i))) := by rw [hcsig]
      _ = μ.restrict (C (perm i)) := by
              rw [smul_smul, ENNReal.mul_inv_cancel hCpos.ne' hCfin.ne, one_smul]
  let S : Set S := ⋃ i : Fin N, C i
  have hS : MeasurableSet S := MeasurableSet.iUnion hCm
  have hsum : μ.restrict S = Measure.sum fun i : Fin N => μ.restrict (C i) :=
    Measure.restrict_iUnion hCdisj hCm
  have hf_on_Ci : ∀ i, (μ.restrict (C i)).map (cellPiecewise C F) = μ.restrict (C (perm i)) := by
    intro i
    rw [← hpush_i i]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem (hCm i)] with x hx
    exact cellPiecewise_apply_of_mem hCdisj hx
  have hmap_restrict : (μ.restrict S).map (cellPiecewise C F) = μ.restrict S := by
    rw [hsum, Measure.map_sum hfm.aemeasurable]
    have hfun : (fun i : Fin N => (μ.restrict (C i)).map (cellPiecewise C F)) =
        fun i : Fin N => μ.restrict (C (perm i)) := funext hf_on_Ci
    rw [hfun]
    apply Measure.ext
    intro A hA
    simp only [Measure.sum_apply _ hA]
    exact Equiv.tsum_eq perm (fun i => (μ.restrict (C i)) A)
  have hmap_compl : (μ.restrict Sᶜ).map (cellPiecewise C F) = μ.restrict Sᶜ := by
    have hae : (cellPiecewise C F) =ᵐ[μ.restrict Sᶜ] id := by
      filter_upwards [ae_restrict_mem hS.compl] with x hx
      exact cellPiecewise_apply_of_notMem fun i hi => hx (Set.mem_iUnion.2 ⟨i, hi⟩)
    rw [Measure.map_congr hae, Measure.map_id]
  refine ⟨hfm, ?_⟩
  calc
    Measure.map (cellPiecewise C F) μ
        = Measure.map (cellPiecewise C F) (μ.restrict S + μ.restrict Sᶜ) := by
            rw [Measure.restrict_add_restrict_compl hS]
    _ = (μ.restrict S).map (cellPiecewise C F) + (μ.restrict Sᶜ).map (cellPiecewise C F) :=
          Measure.map_add _ _ hfm
    _ = μ.restrict S + μ.restrict Sᶜ := by rw [hmap_restrict, hmap_compl]
    _ = μ := Measure.restrict_add_restrict_compl hS

/-- For finitely many disjoint measurable cells of equal positive finite mass, every permutation of
the cells is induced by a measure-preserving self-map. -/
lemma exists_measurePreserving_perm_cells {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] {μ : Measure S}
    [NullSingletonClass μ] {N : ℕ} [NeZero N] {C : Fin N → Set S}
    (hCm : ∀ i, MeasurableSet (C i))
    (hCdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hCpos : 0 < μ (C 0)) (hCfin : μ (C 0) < ∞) (hCμ : ∀ i, μ (C i) = μ (C 0))
    (perm : Equiv.Perm (Fin N)) :
    ∃ f : S → S, MeasurePreserving f μ μ ∧
      (∀ i, ∀ᵐ x ∂(μ.restrict (C i)), f x ∈ C (perm i)) ∧
      (∀ x, x ∉ ⋃ j : Fin N, C j → f x = x) := by
  classical
  have hgc : ∀ i : Fin N, ∃ (g : S → I) (q : I → S), Measurable g ∧ Measurable q ∧
      MeasurePreserving g ((μ (C i))⁻¹ • μ.restrict (C i)) volume ∧
      MeasurePreserving q volume ((μ (C i))⁻¹ • μ.restrict (C i)) ∧
      ∀ᵐ u ∂volume, g (q u) = u := by
    intro i
    exact exists_cdfMap_and_quantile_restrict (μ := μ)
      (by rw [hCμ i]; exact hCpos) (by rw [hCμ i]; exact hCfin)
  choose g q hgm hqm hgmp hqmp hgq using hgc
  let F : Fin N → S → S := fun i x => q (perm i) (g i x)
  have hFm : ∀ i, Measurable (F i) := fun i => (hqm (perm i)).comp (hgm i)
  have hFmp : ∀ i, MeasurePreserving (F i) ((μ (C i))⁻¹ • μ.restrict (C i))
      ((μ (C (perm i)))⁻¹ • μ.restrict (C (perm i))) := by
    intro i
    exact (hqmp (perm i)).comp (hgmp i)
  let f : S → S := cellPiecewise C F
  have hf_mp : MeasurePreserving f μ μ :=
    measurePreserving_cellPiecewise hCm hCdisj hCpos hCfin hCμ perm hFm hFmp
  have hf_push : ∀ i, (μ.restrict (C i)).map (F i) = μ.restrict (C (perm i)) := by
    intro i
    let c : ℝ≥0∞ := μ (C 0)
    have hci : (μ (C i))⁻¹ = c⁻¹ := by dsimp [c]; rw [hCμ i]
    have hcsig : (μ (C (perm i)))⁻¹ = c⁻¹ := by dsimp [c]; rw [hCμ (perm i)]
    calc
      (μ.restrict (C i)).map (F i)
          = c • ((c⁻¹ • μ.restrict (C i)).map (F i)) := by
              rw [Measure.map_smul (c⁻¹) (hFm i).aemeasurable, smul_smul]
              rw [ENNReal.mul_inv_cancel hCpos.ne' hCfin.ne, one_smul]
      _ = c • (((μ (C i))⁻¹ • μ.restrict (C i)).map (F i)) := by rw [← hci]
      _ = c • ((μ (C (perm i)))⁻¹ • μ.restrict (C (perm i))) := by rw [(hFmp i).map_eq]
      _ = c • (c⁻¹ • μ.restrict (C (perm i))) := by rw [hcsig]
      _ = μ.restrict (C (perm i)) := by
              rw [smul_smul, ENNReal.mul_inv_cancel hCpos.ne' hCfin.ne, one_smul]
  have hzero : ∀ i, (μ.restrict (C i)) (F i ⁻¹' (C (perm i))ᶜ) = 0 := by
    intro i
    have h1 : ((μ.restrict (C i)).map (F i)) (C (perm i))ᶜ = 0 := by
      rw [hf_push i, Measure.restrict_apply (hCm (perm i)).compl, Set.compl_inter_self, measure_empty]
    rw [Measure.map_apply (hFm i) (hCm (perm i)).compl] at h1
    exact h1
  refine ⟨f, hf_mp, ?_⟩
  constructor
  · intro i
    have h0 : (μ.restrict (C i)) (f ⁻¹' (C (perm i))ᶜ) = 0 := by
      have hEq : f ⁻¹' (C (perm i))ᶜ =ᵐ[μ.restrict (C i)] F i ⁻¹' (C (perm i))ᶜ := by
        filter_upwards [ae_restrict_mem (hCm i)] with x hx
        have hfx : f x = F i x := by
          dsimp [f]
          exact cellPiecewise_apply_of_mem hCdisj hx
        simp only [Set.mem_preimage, Set.mem_compl_iff]
        rw [hfx]
      rw [measure_congr hEq]
      exact hzero i
    rw [ae_iff]
    have hset : {a : S | ¬ f a ∈ C (perm i)} = f ⁻¹' (C (perm i))ᶜ := by
      ext a; simp
    rw [hset]
    exact h0
  · intro x hx
    dsimp [f]
    exact cellPiecewise_apply_of_notMem fun j hj => hx (Set.mem_iUnion.2 ⟨j, hj⟩)

/-- If two measurable sets differ only inside a null set, they have the same measure. -/
lemma measure_eq_of_subset_sdiff_of_measure_zero {S : Type*} [MeasurableSpace S]
    {ν : Measure S} {A B E : Set S} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A \ B ⊆ E) (hBA : B \ A ⊆ E) (hE : ν E = 0) : ν A = ν B := by
  have hzeroAB : ν (A \ B) = 0 := measure_mono_null hAB hE
  have hzeroBA : ν (B \ A) = 0 := measure_mono_null hBA hE
  have hAeq : A = (A ∩ B) ∪ (A \ B) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  have hBeq : B = (B ∩ A) ∪ (B \ A) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  have hdisjA : Disjoint (A ∩ B) (A \ B) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hx2.2 hx1.2
  have hdisjB : Disjoint (B ∩ A) (B \ A) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hx2.2 hx1.2
  calc
    ν A = ν ((A ∩ B) ∪ (A \ B)) := by rw [← hAeq]
    _ = ν (A ∩ B) + ν (A \ B) := measure_union hdisjA (hA.diff hB)
    _ = ν (A ∩ B) := by rw [hzeroAB, add_zero]
    _ = ν (B ∩ A) := by rw [Set.inter_comm]
    _ = ν (B ∩ A) + ν (B \ A) := by rw [hzeroBA, add_zero]
    _ = ν ((B ∩ A) ∪ (B \ A)) := (measure_union hdisjB (hB.diff hA)).symm
    _ = ν B := by conv_rhs => rw [hBeq]

/-- For a symmetric point process and a measure-preserving permutation of equal-mass cells, the
preimage of each cell under the permutation has the mass of the original cell almost surely. -/
lemma ae_apply_preimage_eq_of_perm_cells {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] {ξ : Ω → Measure S} {μ : Measure S} [NullSingletonClass μ] (hμ : μ ≠ 0)
    (hξ : IsPointProcess ξ P) (hsym : IsSymmetricUnder ξ μ P)
    {N : ℕ} {C : Fin N → Set S} (hCm : ∀ i, MeasurableSet (C i))
    (hCdisj : Pairwise fun i j => Disjoint (C i) (C j))
    {perm : Equiv.Perm (Fin N)} {f : S → S} (hf : MeasurePreserving f μ μ)
    (hfmap : ∀ i, ∀ᵐ x ∂(μ.restrict (C i)), f x ∈ C (perm i))
    (hfout : ∀ x, x ∉ ⋃ j : Fin N, C j → f x = x) (i : Fin N) :
    ∀ᵐ ω ∂P, ξ ω (f ⁻¹' (C i)) = ξ ω (C (perm.symm i)) := by
  classical
  let Bad : Fin N → Set S := fun j => C j ∩ f ⁻¹' (C (perm j))ᶜ
  have hBadm : ∀ j, MeasurableSet (Bad j) := fun j =>
    (hCm j).inter (hf.measurable (hCm (perm j)).compl)
  have hBad0 : ∀ j, μ (Bad j) = 0 := by
    intro j
    have hae := hfmap j
    rw [ae_iff] at hae
    have hset : {x : S | ¬ f x ∈ C (perm j)} = f ⁻¹' (C (perm j))ᶜ := by
      ext x; simp
    rw [hset] at hae
    calc
      μ (Bad j) = μ (C j ∩ f ⁻¹' (C (perm j))ᶜ) := rfl
      _ = μ ((f ⁻¹' (C (perm j))ᶜ) ∩ C j) := by rw [Set.inter_comm]
      _ = (μ.restrict (C j)) (f ⁻¹' (C (perm j))ᶜ) := by
            rw [Measure.restrict_apply (hf.measurable (hCm (perm j)).compl)]
      _ = 0 := hae
  let E : Set S := ⋃ j : Fin N, Bad j
  have hEm : MeasurableSet E := MeasurableSet.iUnion hBadm
  have hE0 : μ E = 0 := measure_iUnion_null hBad0
  have hξE : ∀ᵐ ω ∂P, ξ ω E = 0 :=
    ae_apply_eq_zero_of_measure_eq_zero_of_isSymmetricUnder hμ hξ hsym hEm hE0
  have hsub1 : C (perm.symm i) \ E ⊆ f ⁻¹' (C i) := by
    intro x hx
    rcases hx with ⟨hxC, hxE⟩
    have hxnotBad : x ∉ Bad (perm.symm i) := fun h => hxE (Set.mem_iUnion.2 ⟨perm.symm i, h⟩)
    have hxnot : ¬ x ∈ f ⁻¹' (C (perm (perm.symm i)))ᶜ := fun h => hxnotBad ⟨hxC, h⟩
    rw [Set.mem_preimage]
    have hpj : perm (perm.symm i) = i := perm.apply_symm_apply i
    by_contra hnot
    exact hxnot (by simpa [hpj] using hnot)
  have hsub2 : f ⁻¹' (C i) \ E ⊆ C (perm.symm i) := by
    intro x hx
    rcases hx with ⟨hxf, hxE⟩
    rw [Set.mem_preimage] at hxf
    by_cases hxS : x ∈ ⋃ j : Fin N, C j
    · rcases Set.mem_iUnion.1 hxS with ⟨j, hxj⟩
      have hxnotBad : x ∉ Bad j := fun h => hxE (Set.mem_iUnion.2 ⟨j, h⟩)
      have hxnot : ¬ x ∈ f ⁻¹' (C (perm j))ᶜ := fun h => hxnotBad ⟨hxj, h⟩
      have hfxperm : f x ∈ C (perm j) := by
        by_contra hn
        exact hxnot (by simpa using hn)
      have hpermj : perm j = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hCdisj hne) hfxperm hxf
      have hjs : j = perm.symm i := by
        have h1 := congrArg perm.symm hpermj
        simpa using h1
      rw [← hjs]
      exact hxj
    · have hxout : f x = x := hfout x hxS
      have hxC : x ∈ C i := hxout ▸ hxf
      exact absurd (Set.mem_iUnion.2 ⟨i, hxC⟩) hxS
  have hA : MeasurableSet (f ⁻¹' (C i)) := hf.measurable (hCm i)
  have hB : MeasurableSet (C (perm.symm i)) := hCm (perm.symm i)
  have hAB : f ⁻¹' (C i) \ C (perm.symm i) ⊆ E := by
    intro x hx
    by_contra hxE
    exact hx.2 (hsub2 ⟨hx.1, hxE⟩)
  have hBA : C (perm.symm i) \ f ⁻¹' (C i) ⊆ E := by
    intro x hx
    by_contra hxE
    exact hx.2 (hsub1 ⟨hx.1, hxE⟩)
  filter_upwards [hξE] with ω hω
  exact measure_eq_of_subset_sdiff_of_measure_zero hA hB hAB hBA hω

private lemma exists_measurePreserving_normalized_restrict {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] {μ : Measure S} [NullSingletonClass μ] (a : S)
    {A C : Set S} (_hAm : MeasurableSet A) (_hCm : MeasurableSet C)
    (hAfin : μ A < ∞) (hCfin : μ C < ∞) (hμAC : μ A = μ C) :
    ∃ F : S → S, Measurable F ∧
      MeasurePreserving F ((μ A)⁻¹ • μ.restrict A) ((μ C)⁻¹ • μ.restrict C) := by
  by_cases h0 : μ A = 0
  · have hC0 : μ C = 0 := hμAC ▸ h0
    have hzeroA : ((μ A)⁻¹ • μ.restrict A) = 0 := by
      rw [Measure.restrict_eq_zero.mpr h0]
      simp
    have hzeroC : ((μ C)⁻¹ • μ.restrict C) = 0 := by
      rw [Measure.restrict_eq_zero.mpr hC0]
      simp
    refine ⟨fun _ => a, measurable_const, ?_⟩
    rw [hzeroA, hzeroC]
    exact ⟨measurable_const, by simp⟩
  · have hApos : 0 < μ A := pos_iff_ne_zero.mpr h0
    have hCpos : 0 < μ C := hμAC ▸ hApos
    obtain ⟨gA, _, hgA, _, hgAmp, _, _⟩ :=
      exists_cdfMap_and_quantile_restrict (μ := μ) (C := A) hApos hAfin
    obtain ⟨_, qC, _, hqC, _, hqCmp, _⟩ :=
      exists_cdfMap_and_quantile_restrict (μ := μ) (C := C) hCpos hCfin
    exact ⟨qC ∘ gA, hqC.comp hgA, hqCmp.comp hgAmp⟩

private lemma ae_mem_of_measurePreserving_normalized_restrict {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {A C : Set S} (_hAm : MeasurableSet A) (hCm : MeasurableSet C)
    (hAfin : μ A < ∞) (hμAC : μ A = μ C) {F : S → S} (hFm : Measurable F)
    (hFmp : MeasurePreserving F ((μ A)⁻¹ • μ.restrict A) ((μ C)⁻¹ • μ.restrict C)) :
    ∀ᵐ x ∂(μ.restrict A), F x ∈ C := by
  by_cases h0 : μ A = 0
  · rw [ae_iff, show μ.restrict A = 0 from Measure.restrict_eq_zero.mpr h0]
    simp
  · have hApos : 0 < μ A := pos_iff_ne_zero.mpr h0
    have hAfin' : μ A ≠ ∞ := hAfin.ne
    have hpush : (μ.restrict A).map F = μ.restrict C := by
      let c : ℝ≥0∞ := μ A
      have hc : μ C = c := hμAC.symm
      calc (μ.restrict A).map F
          = c • ((c⁻¹ • μ.restrict A).map F) := by
              rw [Measure.map_smul (c⁻¹) hFm.aemeasurable, smul_smul]
              rw [ENNReal.mul_inv_cancel hApos.ne' hAfin', one_smul]
        _ = c • ((μ C)⁻¹ • μ.restrict C) := by rw [hFmp.map_eq]
        _ = c • (c⁻¹ • μ.restrict C) := by rw [hc]
        _ = μ.restrict C := by
              rw [smul_smul, ENNReal.mul_inv_cancel hApos.ne' hAfin', one_smul]
    have hzero : (μ.restrict A) (F ⁻¹' Cᶜ) = 0 := by
      rw [← Measure.map_apply hFm hCm.compl, hpush, Measure.restrict_apply hCm.compl]
      have hdisj : Cᶜ ∩ C = ∅ := by ext x; simp
      rw [hdisj, measure_empty]
    rw [ae_iff]
    have hset : {x | ¬ F x ∈ C} = F ⁻¹' Cᶜ := by ext x; simp
    rw [hset]
    exact hzero

private lemma measurePreserving_cellPiecewise_of_targets {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {N : ℕ} {C D : Fin N → Set S} (hCm : ∀ i, MeasurableSet (C i))
    (hDm : ∀ i, MeasurableSet (D i))
    (hCdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hDdisj : Pairwise fun i j => Disjoint (D i) (D j))
    (hCDμ : ∀ i, μ (C i) = μ (D i)) (hCfin : ∀ i, μ (C i) < ∞)
    (hCun : (⋃ i, C i) = (⋃ i, D i))
    {F : Fin N → S → S} (hFm : ∀ i, Measurable (F i))
    (hFmp : ∀ i, MeasurePreserving (F i) ((μ (C i))⁻¹ • μ.restrict (C i))
      ((μ (D i))⁻¹ • μ.restrict (D i))) :
    MeasurePreserving (cellPiecewise C F) μ μ := by
  have hfm : Measurable (cellPiecewise C F) := measurable_cellPiecewise hCm hCdisj hFm
  have hpush_i : ∀ i, (μ.restrict (C i)).map (F i) = μ.restrict (D i) := by
    intro i
    by_cases h0 : μ (C i) = 0
    · have hD0 : μ (D i) = 0 := (hCDμ i) ▸ h0
      have hzeroC : μ.restrict (C i) = 0 := Measure.restrict_eq_zero.mpr h0
      have hzeroD : μ.restrict (D i) = 0 := Measure.restrict_eq_zero.mpr hD0
      rw [hzeroC, hzeroD]
      simp
    · let c : ℝ≥0∞ := μ (C i)
      have hcpos : 0 < c := pos_iff_ne_zero.mpr h0
      have hcfin : c ≠ ∞ := (hCfin i).ne
      have hci : (μ (C i))⁻¹ = c⁻¹ := rfl
      have hdi : (μ (D i))⁻¹ = c⁻¹ := by rw [← hCDμ i]
      calc (μ.restrict (C i)).map (F i)
          = c • ((c⁻¹ • μ.restrict (C i)).map (F i)) := by
              rw [Measure.map_smul (c⁻¹) (hFm i).aemeasurable, smul_smul]
              rw [ENNReal.mul_inv_cancel hcpos.ne' hcfin, one_smul]
        _ = c • ((μ (C i))⁻¹ • μ.restrict (C i) |>.map (F i)) := by rw [hci]
        _ = c • ((μ (D i))⁻¹ • μ.restrict (D i)) := by rw [(hFmp i).map_eq]
        _ = c • (c⁻¹ • μ.restrict (D i)) := by rw [hdi]
        _ = μ.restrict (D i) := by
              rw [smul_smul, ENNReal.mul_inv_cancel hcpos.ne' hcfin, one_smul]
  let U : Set S := ⋃ i : Fin N, C i
  have hU : MeasurableSet U := MeasurableSet.iUnion hCm
  have hsumC : μ.restrict U = Measure.sum fun i : Fin N => μ.restrict (C i) :=
    Measure.restrict_iUnion hCdisj hCm
  have hf_on_Ci : ∀ i, (μ.restrict (C i)).map (cellPiecewise C F) = μ.restrict (D i) := by
    intro i
    rw [← hpush_i i]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem (hCm i)] with x hx
    exact cellPiecewise_apply_of_mem hCdisj hx
  have hmap_restrict : (μ.restrict U).map (cellPiecewise C F) = μ.restrict U := by
    rw [hsumC, Measure.map_sum hfm.aemeasurable]
    have hfun : (fun i : Fin N => (μ.restrict (C i)).map (cellPiecewise C F)) =
        fun i : Fin N => μ.restrict (D i) := funext hf_on_Ci
    rw [hfun]
    have hsumD : Measure.sum (fun i : Fin N => μ.restrict (D i)) =
        μ.restrict (⋃ i : Fin N, D i) := (Measure.restrict_iUnion hDdisj hDm).symm
    rw [hsumD, ← hCun]
    exact hsumC
  have hmap_compl : (μ.restrict Uᶜ).map (cellPiecewise C F) = μ.restrict Uᶜ := by
    have hae : (cellPiecewise C F) =ᵐ[μ.restrict Uᶜ] id := by
      filter_upwards [ae_restrict_mem hU.compl] with x hx
      exact cellPiecewise_apply_of_notMem fun i hi => hx (Set.mem_iUnion.2 ⟨i, hi⟩)
    rw [Measure.map_congr hae, Measure.map_id]
  refine ⟨hfm, ?_⟩
  calc
    Measure.map (cellPiecewise C F) μ
        = Measure.map (cellPiecewise C F) (μ.restrict U + μ.restrict Uᶜ) := by
            rw [Measure.restrict_add_restrict_compl hU]
    _ = (μ.restrict U).map (cellPiecewise C F) + (μ.restrict Uᶜ).map (cellPiecewise C F) :=
          Measure.map_add _ _ hfm
    _ = μ.restrict U + μ.restrict Uᶜ := by rw [hmap_restrict, hmap_compl]
    _ = μ := Measure.restrict_add_restrict_compl hU

private lemma measure_sdiff_preimage_eq_zero_of_ae_mem {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {f : S → S} (hf : Measurable f) {X Y : Set S} (hY : MeasurableSet Y)
    (hae : ∀ᵐ x ∂(μ.restrict X), f x ∈ Y) : μ (X \ f ⁻¹' Y) = 0 := by
  have h : (μ.restrict X) (f ⁻¹' Yᶜ) = 0 := by
    rw [ae_iff] at hae
    have hset : {x | ¬ f x ∈ Y} = f ⁻¹' Yᶜ := by ext x; simp
    rwa [hset] at hae
  rw [Measure.restrict_apply (hf hY.compl)] at h
  have hset2 : f ⁻¹' Yᶜ ∩ X = X \ f ⁻¹' Y := by
    ext x; simp [Set.sdiff_eq, Set.preimage_compl, and_comm]
  rwa [hset2] at h

/-- Any two measurable subsets of a finite-measure set with the same measure can be exchanged off a
null set by a measure-preserving self-map. -/
lemma exists_measurePreserving_map_subsets {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] {μ : Measure S} [NullSingletonClass μ] (a : S)
    {K A C : Set S} (hKm : MeasurableSet K) (hKfin : μ K < ∞)
    (hAm : MeasurableSet A) (hCm : MeasurableSet C)
    (hAK : A ⊆ K) (hCK : C ⊆ K) (hμAC : μ A = μ C) :
    ∃ f : S → S, Measurable f ∧ MeasurePreserving f μ μ ∧
      μ (A \ f ⁻¹' C) = 0 ∧ μ (f ⁻¹' C \ A) = 0 ∧
      μ (K \ f ⁻¹' K) = 0 ∧ μ (f ⁻¹' K \ K) = 0 := by
  classical
  let B : Set S := K \ A
  let D : Set S := K \ C
  have hBm : MeasurableSet B := hKm.diff hAm
  have hDm : MeasurableSet D := hKm.diff hCm
  have hBsub : B ⊆ K := Set.sdiff_subset
  have hDsub : D ⊆ K := Set.sdiff_subset
  have hAfin : μ A < ∞ := lt_of_le_of_lt (measure_mono hAK) hKfin
  have hCfin : μ C < ∞ := lt_of_le_of_lt (measure_mono hCK) hKfin
  have hBfin : μ B < ∞ := lt_of_le_of_lt (measure_mono hBsub) hKfin
  have hDfin : μ D < ∞ := lt_of_le_of_lt (measure_mono hDsub) hKfin
  have hBD : μ B = μ D := by
    have hA_ne : μ A ≠ ∞ := hAfin.ne
    have hC_ne : μ C ≠ ∞ := hCfin.ne
    rw [show B = K \ A from rfl, show D = K \ C from rfl,
      measure_sdiff hAK hAm.nullMeasurableSet hA_ne,
      measure_sdiff hCK hCm.nullMeasurableSet hC_ne, hμAC]
  obtain ⟨F0, hF0m, hF0mp⟩ :=
    exists_measurePreserving_normalized_restrict (μ := μ) a hAm hCm hAfin hCfin hμAC
  obtain ⟨F1, hF1m, hF1mp⟩ :=
    exists_measurePreserving_normalized_restrict (μ := μ) a hBm hDm hBfin hDfin hBD
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by
    intro i
    by_cases h : i = 0
    · exact Or.inl h
    · right
      apply Fin.ext
      have hi := i.isLt
      have hv : i.val ≠ 0 := fun hv => h (Fin.ext (by simpa using hv))
      omega
  let cells : Fin 2 → Set S := fun i => if i = 0 then A else B
  let targets : Fin 2 → Set S := fun i => if i = 0 then C else D
  have hCm2 : ∀ i, MeasurableSet (cells i) := by
    intro i
    rcases hfin2 i with h | h <;> simp [cells, h, hAm, hBm]
  have hDm2 : ∀ i, MeasurableSet (targets i) := by
    intro i
    rcases hfin2 i with h | h <;> simp [targets, h, hCm, hDm]
  have hCdisj2 : Pairwise fun i j : Fin 2 => Disjoint (cells i) (cells j) := by
    intro i j hij
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · exact absurd rfl hij
    · rw [show cells 0 = A by simp [cells], show cells 1 = B by simp [cells]]
      rw [Set.disjoint_left]
      intro x hxA hxB
      exact hxB.2 hxA
    · rw [show cells 1 = B by simp [cells], show cells 0 = A by simp [cells]]
      rw [Set.disjoint_left]
      intro x hxB hxA
      exact hxB.2 hxA
    · exact absurd rfl hij
  have hDdisj2 : Pairwise fun i j : Fin 2 => Disjoint (targets i) (targets j) := by
    intro i j hij
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · exact absurd rfl hij
    · rw [show targets 0 = C by simp [targets], show targets 1 = D by simp [targets]]
      rw [Set.disjoint_left]
      intro x hxC hxD
      exact hxD.2 hxC
    · rw [show targets 1 = D by simp [targets], show targets 0 = C by simp [targets]]
      rw [Set.disjoint_left]
      intro x hxD hxC
      exact hxD.2 hxC
    · exact absurd rfl hij
  have hCDμ2 : ∀ i, μ (cells i) = μ (targets i) := by
    intro i
    rcases hfin2 i with h | h <;> simp [cells, targets, h, hμAC, hBD]
  have hCfin2 : ∀ i, μ (cells i) < ∞ := by
    intro i
    rcases hfin2 i with h | h <;> simp [cells, h, hAfin, hBfin]
  have hCunionK : (⋃ i : Fin 2, cells i) = K := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.1 hx with ⟨i, hi⟩
      rcases hfin2 i with rfl | rfl
      · simpa [cells] using hAK hi
      · exact hBsub hi
    · intro hxK
      by_cases hxA : x ∈ A
      · exact Set.mem_iUnion.2 ⟨0, by simpa [cells] using hxA⟩
      · exact Set.mem_iUnion.2 ⟨1, by simp [cells, B, hxK, hxA]⟩
  have hDunionK : (⋃ i : Fin 2, targets i) = K := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.1 hx with ⟨i, hi⟩
      rcases hfin2 i with rfl | rfl
      · simpa [targets] using hCK hi
      · exact hDsub hi
    · intro hxK
      by_cases hxC : x ∈ C
      · exact Set.mem_iUnion.2 ⟨0, by simpa [targets] using hxC⟩
      · exact Set.mem_iUnion.2 ⟨1, by simp [targets, D, hxK, hxC]⟩
  let F : Fin 2 → S → S := fun i => if i = 0 then F0 else F1
  have hFm2 : ∀ i, Measurable (F i) := by
    intro i
    rcases hfin2 i with h | h <;> simp [F, h, hF0m, hF1m]
  have hFmp2 : ∀ i, MeasurePreserving (F i) ((μ (cells i))⁻¹ • μ.restrict (cells i))
      ((μ (targets i))⁻¹ • μ.restrict (targets i)) := by
    intro i
    rcases hfin2 i with h | h
    · rw [h]
      simpa [F, cells, targets] using hF0mp
    · rw [h]
      simpa [F, cells, targets] using hF1mp
  have hpiece := measurePreserving_cellPiecewise_of_targets hCm2 hDm2 hCdisj2 hDdisj2 hCDμ2 hCfin2
    (by rw [hCunionK, hDunionK]) hFm2 hFmp2
  let f : S → S := cellPiecewise cells F
  have hfm : Measurable f := hpiece.measurable
  have hF0mem : ∀ᵐ x ∂(μ.restrict A), F0 x ∈ C :=
    ae_mem_of_measurePreserving_normalized_restrict hAm hCm hAfin hμAC hF0m hF0mp
  have hF1mem : ∀ᵐ x ∂(μ.restrict B), F1 x ∈ D :=
    ae_mem_of_measurePreserving_normalized_restrict hBm hDm hBfin hBD hF1m hF1mp
  have hA_ae : ∀ᵐ x ∂(μ.restrict A), f x ∈ C := by
    filter_upwards [ae_restrict_mem hAm, hF0mem] with x hxA hx
    have h0 : x ∈ cells 0 := by simpa [cells] using hxA
    have hfx : f x = F0 x := by
      simpa [f, F] using cellPiecewise_apply_of_mem (C := cells) (F := F) hCdisj2 h0
    rwa [hfx]
  have hB_ae : ∀ᵐ x ∂(μ.restrict B), f x ∈ D := by
    filter_upwards [ae_restrict_mem hBm, hF1mem] with x hxB hx
    have h1 : x ∈ cells 1 := by simpa [cells] using hxB
    have hfx : f x = F1 x := by
      simpa [f, F] using cellPiecewise_apply_of_mem (C := cells) (F := F) hCdisj2 h1
    rwa [hfx]
  have hA_sdiff_C0 : μ (A \ f ⁻¹' C) = 0 :=
    measure_sdiff_preimage_eq_zero_of_ae_mem hfm hCm hA_ae
  have hA_K_ae : ∀ᵐ x ∂(μ.restrict A), f x ∈ K := hA_ae.mono fun x hx => hCK hx
  have hB_K_ae : ∀ᵐ x ∂(μ.restrict B), f x ∈ K := hB_ae.mono fun x hx => hDsub hx
  have hA_sdiff_K0 : μ (A \ f ⁻¹' K) = 0 :=
    measure_sdiff_preimage_eq_zero_of_ae_mem hfm hKm hA_K_ae
  have hB_sdiff_K0 : μ (B \ f ⁻¹' K) = 0 :=
    measure_sdiff_preimage_eq_zero_of_ae_mem hfm hKm hB_K_ae
  have hB_ae_Cc : ∀ᵐ x ∂(μ.restrict B), f x ∈ Cᶜ := hB_ae.mono fun x hx => hx.2
  have hB_inter_ferC0 : μ (B ∩ f ⁻¹' C) = 0 := by
    have h := measure_sdiff_preimage_eq_zero_of_ae_mem hfm hCm.compl hB_ae_Cc
    have hset : B \ f ⁻¹' Cᶜ = B ∩ f ⁻¹' C := by
      ext x; simp [Set.preimage_compl]
    rwa [hset] at h
  have hferC_subset_K : f ⁻¹' C ⊆ K := by
    intro x hx
    by_contra hxK
    have hfx : f x = x := by
      apply cellPiecewise_apply_of_notMem
      intro i hi
      have hxU : x ∈ ⋃ i : Fin 2, cells i := Set.mem_iUnion.2 ⟨i, hi⟩
      rw [hCunionK] at hxU
      exact hxK hxU
    change f x ∈ C at hx
    rw [hfx] at hx
    exact hxK (hCK hx)
  have hferC_sdiff_A0 : μ (f ⁻¹' C \ A) = 0 := by
    have hsub : f ⁻¹' C \ A ⊆ B ∩ f ⁻¹' C := by
      intro x hx
      exact ⟨⟨hferC_subset_K hx.1, hx.2⟩, hx.1⟩
    exact measure_mono_null hsub hB_inter_ferC0
  have hK_sdiff_K0 : μ (K \ f ⁻¹' K) = 0 := by
    have hsub : K \ f ⁻¹' K ⊆ (A \ f ⁻¹' K) ∪ (B \ f ⁻¹' K) := by
      intro x hx
      by_cases hxA : x ∈ A
      · exact Or.inl ⟨hxA, hx.2⟩
      · exact Or.inr ⟨⟨hx.1, hxA⟩, hx.2⟩
    exact measure_mono_null hsub (measure_union_null hA_sdiff_K0 hB_sdiff_K0)
  have hferK_subset_K : f ⁻¹' K ⊆ K := by
    intro x hx
    by_contra hxK
    have hfx : f x = x := by
      apply cellPiecewise_apply_of_notMem
      intro i hi
      have hxU : x ∈ ⋃ i : Fin 2, cells i := Set.mem_iUnion.2 ⟨i, hi⟩
      rw [hCunionK] at hxU
      exact hxK hxU
    change f x ∈ K at hx
    rw [hfx] at hx
    exact hxK hx
  have hferK_sdiff_K0 : μ (f ⁻¹' K \ K) = 0 := by
    rw [Set.sdiff_eq_empty.mpr hferK_subset_K, measure_empty]
  exact ⟨f, hfm, hpiece, hA_sdiff_C0, hferC_sdiff_A0, hK_sdiff_K0, hferK_sdiff_K0⟩

end Kallenberg.Internal.PointProcesses
