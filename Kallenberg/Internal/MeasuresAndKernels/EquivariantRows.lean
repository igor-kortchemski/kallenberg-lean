/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Kernel.DefinitionsSectionProduct
import Kallenberg.Internal.MeasuresAndKernels.InvariantExample

/-! # Auxiliary results: Equivariant rows of an invariant σ-finite product

Lemmas for the proofs of the statements of `Kallenberg.Invariance.InvariantKernelProducts`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MeasureTheory.Measure ProbabilityTheory.Kernel
open scoped ENNReal

namespace Kallenberg.Internal.MeasuresAndKernels

namespace EquivariantRows

private theorem exists_countable_piSystem {T : Type*} [MeasurableSpace T]
    [MeasurableSpace.CountablyGenerated T] :
    ∃ C : Set (Set T), C.Countable ∧ IsPiSystem C ∧
      MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace T) ∧
      (univ : Set T) ∈ C := by
  let f : ℕ → Set T := MeasurableSpace.natGeneratingSequence T
  let C : Set (Set T) := range (fun s : Finset ℕ => ⋂ i ∈ s, f i)
  refine ⟨C, Set.countable_range _, ?_, ?_, ?_⟩
  · rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ _
    refine ⟨s₁ ∪ s₂, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
    constructor
    · intro h
      exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
    · rintro ⟨h₁, h₂⟩ i (hi | hi)
      · exact h₁ i hi
      · exact h₂ i hi
  · apply le_antisymm
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨s, rfl⟩
      exact s.measurableSet_biInter fun i _ =>
        MeasurableSpace.measurableSet_natGeneratingSequence i
    · rw [← MeasurableSpace.generateFrom_natGeneratingSequence T]
      refine MeasurableSpace.generateFrom_mono ?_
      intro x hx
      rcases hx with ⟨i, rfl⟩
      exact ⟨{i}, by simp [f]⟩
  · exact ⟨∅, by simp⟩

variable {G S T : Type*} [Group G] [MulAction G S] [MulAction G T]
  [MeasurableSpace S] [MeasurableSpace T]
  [MeasurableConstSMul G S] [MeasurableConstSMul G T]
  {ν : Measure S} [SMulInvariantMeasure G S ν]
  {κ : Kernel S T} {P : Measure (S × T)}

omit [MulAction G T] [MeasurableConstSMul G T] in
private theorem lintegral_row_eq (hP : IsSectionProduct ν κ P) (r : G) {C : Set (S × T)}
    (hC : MeasurableSet C) :
    (∫⁻ s, κ (r • s) (Prod.mk (r • s) ⁻¹' C) ∂ν) = P C := by
  have hmp : MeasurePreserving (fun s : S => r • s) ν ν := measurePreserving_smul r ν
  have ha : AEMeasurable (fun u : S => κ u (Prod.mk u ⁻¹' C)) ν := hP.aemeasurable hC
  calc (∫⁻ s, κ (r • s) (Prod.mk (r • s) ⁻¹' C) ∂ν)
      = ∫⁻ s, (fun u : S => κ u (Prod.mk u ⁻¹' C)) (r • s) ∂ν := rfl
    _ = ∫⁻ u, (fun u : S => κ u (Prod.mk u ⁻¹' C)) u ∂ν := by
        have h := lintegral_map' (μ := ν) (f := fun u : S => κ u (Prod.mk u ⁻¹' C))
          (g := fun s : S => r • s) (by rwa [hmp.map_eq])
          (measurable_const_smul r).aemeasurable
        rw [hmp.map_eq] at h
        exact h.symm
    _ = P C := (hP.apply_eq_lintegral hC).symm

omit [SMulInvariantMeasure G S ν] in
private theorem lintegral_map_row_eq (hP : IsSectionProduct ν κ P)
    (hInv : SMulInvariantMeasure G (S × T) P) (r : G) {C : Set (S × T)}
    (hC : MeasurableSet C) :
    (∫⁻ s, ((κ s).map (r • ·)) (Prod.mk (r • s) ⁻¹' C) ∂ν) = P C := by
  let d : S × T → S × T := fun p => r • p
  have hd : Measurable d := by
    change Measurable fun p : S × T => (r • p.1, r • p.2)
    exact ((measurable_const_smul r).comp measurable_fst).prodMk
      ((measurable_const_smul r).comp measurable_snd)
  have hH : ∀ s : S, ((κ s).map (r • ·)) (Prod.mk (r • s) ⁻¹' C) =
      κ s (Prod.mk s ⁻¹' (d ⁻¹' C)) := by
    intro s
    rw [Measure.map_apply (measurable_const_smul r) (measurable_prodMk_left hC)]
    rfl
  calc (∫⁻ s, ((κ s).map (r • ·)) (Prod.mk (r • s) ⁻¹' C) ∂ν)
      = ∫⁻ s, κ s (Prod.mk s ⁻¹' (d ⁻¹' C)) ∂ν := lintegral_congr hH
    _ = P (d ⁻¹' C) := (hP.apply_eq_lintegral (hd hC)).symm
    _ = P C := hInv.measure_preimage_smul r hC

private theorem ae_eq_row_of_isSectionProduct (hP : IsSectionProduct ν κ P)
    (hInv : SMulInvariantMeasure G (S × T) P) (r : G) {C : Set (S × T)}
    (hC : MeasurableSet C) (hCfin : P C ≠ ∞) :
    (fun s : S => κ (r • s) (Prod.mk (r • s) ⁻¹' C)) =ᵐ[ν]
      (fun s : S => ((κ s).map (r • ·)) (Prod.mk (r • s) ⁻¹' C)) := by
  classical
  let F : S → ℝ≥0∞ := fun s => κ (r • s) (Prod.mk (r • s) ⁻¹' C)
  let H : S → ℝ≥0∞ := fun s => ((κ s).map (r • ·)) (Prod.mk (r • s) ⁻¹' C)
  have hF_aemeas : AEMeasurable F ν := by
    have hmp : MeasurePreserving (fun s : S => r • s) ν ν := measurePreserving_smul r ν
    exact (hP.aemeasurable hC).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  have hH_aemeas : AEMeasurable H ν := by
    let d : S × T → S × T := fun p => r • p
    have hd : Measurable d := by
      change Measurable fun p : S × T => (r • p.1, r • p.2)
      exact ((measurable_const_smul r).comp measurable_fst).prodMk
        ((measurable_const_smul r).comp measurable_snd)
    refine (hP.aemeasurable (hd hC)).congr (Filter.Eventually.of_forall fun s => ?_)
    dsimp [H, d]
    rw [Measure.map_apply (measurable_const_smul r) (measurable_prodMk_left hC)]
    rfl
  have hFint : (∫⁻ s, F s ∂ν) = P C := lintegral_row_eq hP r hC
  have hHint : (∫⁻ s, H s ∂ν) = P C := lintegral_map_row_eq hP hInv r hC
  have hAgree : ∀ A : Set S, MeasurableSet A → (∫⁻ s in A, F s ∂ν) = ∫⁻ s in A, H s ∂ν := by
    intro A hA
    let a : S → S := fun s => r • s
    let b : T → T := fun t => r • t
    let d : S × T → S × T := fun p => r • p
    have ha : Measurable a := measurable_const_smul r
    have hb : Measurable b := measurable_const_smul r
    have hd : Measurable d := by
      change Measurable fun p : S × T => (r • p.1, r • p.2)
      exact (ha.comp measurable_fst).prodMk (hb.comp measurable_snd)
    have hmp : MeasurePreserving a ν ν := measurePreserving_smul r ν
    have hAimg : MeasurableSet (a '' A) := by
      dsimp [a]
      rw [Set.image_smul, ← Set.preimage_smul_inv]
      exact hA.preimage (measurable_const_smul r⁻¹)
    have hmem_iff : ∀ s : S, r • s ∈ a '' A ↔ s ∈ A := by
      intro s
      constructor
      · rintro ⟨u, hu, hru⟩
        have hus : u = s := MulAction.injective r hru
        simpa [hus] using hu
      · intro hs
        exact ⟨s, hs, rfl⟩
    let D : Set (S × T) := C ∩ ((a '' A) ×ˢ (univ : Set T))
    have hD : MeasurableSet D := hC.inter (hAimg.prod MeasurableSet.univ)
    have hPD : P D = ∫⁻ s in A, F s ∂ν := by
      rw [hP.apply_eq_lintegral hD]
      have hsec : ∀ s : S, Prod.mk s ⁻¹' D =
          if s ∈ a '' A then Prod.mk s ⁻¹' C else ∅ := by
        intro s
        ext t
        by_cases hs : s ∈ a '' A <;> simp [D, hs]
      calc (∫⁻ s, κ s (Prod.mk s ⁻¹' D) ∂ν)
          = ∫⁻ s, (a '' A).indicator (fun s => κ s (Prod.mk s ⁻¹' C)) s ∂ν := by
              refine lintegral_congr fun s => ?_
              rw [hsec s]
              by_cases hs : s ∈ a '' A <;> simp [hs]
        _ = ∫⁻ s in (a '' A), κ s (Prod.mk s ⁻¹' C) ∂ν :=
              lintegral_indicator hAimg _
        _ = ∫⁻ u in A, κ (a u) (Prod.mk (a u) ⁻¹' C) ∂ν :=
              (hmp.setLIntegral_comp_emb (measurableEmbedding_const_smul r)
                (fun s => κ s (Prod.mk s ⁻¹' C)) A).symm
        _ = ∫⁻ s in A, F s ∂ν := rfl
    have hPDinv : P (d ⁻¹' D) = ∫⁻ s in A, H s ∂ν := by
      rw [hP.apply_eq_lintegral (hd hD)]
      have hsec : ∀ s : S, Prod.mk s ⁻¹' (d ⁻¹' D) =
          if s ∈ A then b ⁻¹' (Prod.mk (r • s) ⁻¹' C) else ∅ := by
        intro s
        ext t
        by_cases hs : s ∈ A
        · have hmem : r • s ∈ a '' A := (hmem_iff s).2 hs
          simp [D, d, b, hs, hmem]
        · have hmem : r • s ∉ a '' A := fun h => hs ((hmem_iff s).1 h)
          simp [D, d, hs, hmem]
      calc (∫⁻ s, κ s (Prod.mk s ⁻¹' (d ⁻¹' D)) ∂ν)
          = ∫⁻ s, A.indicator H s ∂ν := by
              refine lintegral_congr fun s => ?_
              rw [hsec s]
              by_cases hs : s ∈ A
              · simp only [hs, ↓reduceIte]
                rw [Set.indicator_of_mem hs]
                dsimp [H]
                rw [Measure.map_apply hb (measurable_prodMk_left hC)]
              · simp only [hs, ↓reduceIte, Set.indicator_of_notMem hs]
                simp
        _ = ∫⁻ s in A, H s ∂ν := lintegral_indicator hA H
    calc (∫⁻ s in A, F s ∂ν) = P D := hPD.symm
      _ = P (d ⁻¹' D) := (hInv.measure_preimage_smul r hD).symm
      _ = ∫⁻ s in A, H s ∂ν := hPDinv
  have hae : F =ᵐ[ν] H :=
    hF_aemeas.ae_eq_of_forall_setLIntegral_eq hH_aemeas
      (by rw [hFint]; exact hCfin) (by rw [hHint]; exact hCfin)
      (fun A hA _ => hAgree A hA)
  simpa [F, H] using hae

end EquivariantRows

/-- For [kallenberg2021], Lemma 3.13, let `G` act on `S` and `T` by measurable maps for each group
element, let the σ-field on `T` be countably generated, and let `ν` be invariant. For a kernel `κ`
and a σ-finite section product `P` of `ν` and `κ` in the sense of `IsSectionProduct`, `P` is jointly
invariant if and only if for every `r ∈ G`, `κ_{rs} = κ_s ∘ θ_r⁻¹` for `ν`-almost every `s`, where
`θ_r` is the action of `r` on `T`. This is the case used for invariant disintegration of a σ-finite
measure. It is not needed that `κ` be s-finite or that `ν` be σ-finite. For a counterexample without
σ-finiteness of `P`, see `exists_isSectionProduct_smulInvariantMeasure_not_ae_equivariant`. -/
theorem smulInvariantMeasure_iff_ae_equivariant_of_isSectionProduct {G S T : Type*} [Group G] [MulAction G S] [MulAction G T]
    [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace.CountablyGenerated T] [MeasurableConstSMul G S] [MeasurableConstSMul G T]
    {ν : Measure S} [SMulInvariantMeasure G S ν] {κ : Kernel S T} {P : Measure (S × T)} [SigmaFinite P]
    (hP : IsSectionProduct ν κ P) :
    SMulInvariantMeasure G (S × T) P ↔ ∀ r : G, ∀ᵐ s ∂ν, κ (r • s) = (κ s).map (r • ·) := by
  constructor
  · intro hInv r
    classical
    obtain ⟨Cπ, hCπcount, hCπpi, hCπgen, hCπuniv⟩ :=
      EquivariantRows.exists_countable_piSystem (T := T)
    have : Countable Cπ := hCπcount.to_subtype
    have hBmeas : ∀ B : Cπ, MeasurableSet (B : Set T) := by
      intro B
      have hB : MeasurableSet[MeasurableSpace.generateFrom Cπ] (B : Set T) :=
        MeasurableSpace.measurableSet_generateFrom B.property
      rwa [hCπgen] at hB
    let Cset : ℕ → Cπ → Set (S × T) := fun n B =>
      spanningSets P n ∩ ((univ : Set S) ×ˢ (B : Set T))
    have hCset_meas : ∀ n B, MeasurableSet (Cset n B) := by
      intro n B
      exact (measurableSet_spanningSets P n).inter (MeasurableSet.univ.prod (hBmeas B))
    have hCset_fin : ∀ n B, P (Cset n B) ≠ ∞ := by
      intro n B
      exact (lt_of_le_of_lt (measure_mono Set.inter_subset_left)
        (measure_spanningSets_lt_top P n)).ne
    have heq : ∀ᵐ s ∂ν, ∀ n : ℕ, ∀ B : Cπ,
        κ (r • s) (Prod.mk (r • s) ⁻¹' Cset n B) =
          ((κ s).map (r • ·)) (Prod.mk (r • s) ⁻¹' Cset n B) := by
      refine ae_all_iff.2 fun n => ae_all_iff.2 fun B => ?_
      exact EquivariantRows.ae_eq_row_of_isSectionProduct hP hInv r
        (hCset_meas n B) (hCset_fin n B)
    have hfin : ∀ᵐ s ∂ν, ∀ n : ℕ,
        κ (r • s) (Prod.mk (r • s) ⁻¹' spanningSets P n) < ∞ := by
      refine ae_all_iff.2 fun n => ?_
      have hFaemeas : AEMeasurable
          (fun s : S => κ (r • s) (Prod.mk (r • s) ⁻¹' spanningSets P n)) ν :=
        (hP.aemeasurable (measurableSet_spanningSets P n)).comp_quasiMeasurePreserving
          (measurePreserving_smul r ν).quasiMeasurePreserving
      have hint : (∫⁻ s, κ (r • s) (Prod.mk (r • s) ⁻¹' spanningSets P n) ∂ν) ≠ ∞ := by
        rw [EquivariantRows.lintegral_row_eq hP r (measurableSet_spanningSets P n)]
        exact (measure_spanningSets_lt_top P n).ne
      exact ae_lt_top' hFaemeas hint
    filter_upwards [heq, hfin] with s hs hrowfin
    let α : ℕ → Set T := fun n => Prod.mk (r • s) ⁻¹' spanningSets P n
    have hα_univ : ⋃ n, α n = univ := by
      apply Set.eq_univ_of_forall
      intro t
      have ht : (r • s, t) ∈ (univ : Set (S × T)) := trivial
      rw [← iUnion_spanningSets P] at ht
      rcases Set.mem_iUnion.1 ht with ⟨n, hn⟩
      exact Set.mem_iUnion.2 ⟨n, hn⟩
    have hrest : ∀ n : ℕ, (κ (r • s)).restrict (α n) =
        ((κ s).map (r • ·)).restrict (α n) := by
      intro n
      have : IsFiniteMeasure ((κ (r • s)).restrict (α n)) :=
        isFiniteMeasure_restrict.2 (hrowfin n).ne
      refine ext_of_generate_finite Cπ hCπgen.symm hCπpi ?_ ?_
      · intro B hB
        have hsec : Prod.mk (r • s) ⁻¹' Cset n ⟨B, hB⟩ = α n ∩ B := by
          ext t
          simp [Cset, α]
        have hEq := hs n ⟨B, hB⟩
        rw [hsec] at hEq
        rw [Measure.restrict_apply (hBmeas ⟨B, hB⟩),
          Measure.restrict_apply (hBmeas ⟨B, hB⟩), Set.inter_comm B (α n)]
        exact hEq
      · have hsec : Prod.mk (r • s) ⁻¹' Cset n ⟨univ, hCπuniv⟩ = α n := by
          ext t
          simp [Cset, α]
        have hEq := hs n ⟨univ, hCπuniv⟩
        rw [hsec] at hEq
        rw [Measure.restrict_apply MeasurableSet.univ,
          Measure.restrict_apply MeasurableSet.univ]
        simpa using hEq
    exact (Measure.ext_iff_of_iUnion_eq_univ
      (μ := κ (r • s)) (ν := (κ s).map (r • ·)) hα_univ).2 hrest
  · intro h
    exact smulInvariantMeasure_of_isSectionProduct_of_ae_equivariant hP h

end Kallenberg.Internal.MeasuresAndKernels
