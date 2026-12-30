/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Measure.DefinitionsRegularOuterMeasure

/-! # Auxiliary results: Borel sets are Carathéodory measurable for a regular outer measure

Lemmas for the proofs of the statements of `Kallenberg.Measure.RegularOuterMeasures`. -/

@[expose] public section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace Kallenberg.Internal.MeasuresAndKernels

variable {S : Type*} [TopologicalSpace S]

/-- For a regular outer measure, the Carathéodory inequality for two open sets follows by compact
inner approximation and separation of disjoint compact sets. -/
theorem add_inter_add_sdiff_le_of_isOpen [R1Space S] {μ : OuterMeasure S} (hμ : μ.IsRegular)
    {G B : Set S} (hG : IsOpen G) (hB : IsOpen B) :
    μ (G ∩ B) + μ (G \ B) ≤ μ G := by
  rw [hμ.eq_iSup_isCompact (G ∩ B) (hG.inter hB)]
  simp_rw [iSup_and']
  rw [ENNReal.biSup_add' ⟨∅, isCompact_empty, Set.empty_subset _⟩]
  refine iSup_le fun K ↦ iSup_le fun hK ↦ ?_
  have hCcompact : IsCompact (closure K) := hK.1.closure
  have hCsub : closure K ⊆ G ∩ B :=
    hK.1.closure_subset_of_isOpen (hG.inter hB) hK.2
  have hGBsub : G \ B ⊆ G \ closure K := by
    intro x hx
    exact ⟨hx.1, fun hxC ↦ hx.2 (hCsub hxC).2⟩
  calc
    μ K + μ (G \ B) ≤ μ K + μ (G \ closure K) :=
      add_le_add le_rfl (μ.mono hGBsub)
    _ ≤ μ G := by
      rw [hμ.eq_iSup_isCompact (G \ closure K) (hG.sdiff isClosed_closure)]
      simp_rw [iSup_and']
      rw [ENNReal.add_biSup' ⟨∅, isCompact_empty, Set.empty_subset _⟩]
      refine iSup_le fun L ↦ iSup_le fun hL ↦ ?_
      have hdisj : Disjoint L (closure K) := by
        rw [Set.disjoint_left]
        intro x hxL hxC
        exact (hL.2 hxL).2 hxC
      obtain ⟨V, U, hV, hU, hLV, hCU, hVU⟩ :=
        SeparatedNhds.of_isCompact_isCompact_isClosed hL.1 hCcompact isClosed_closure hdisj
      calc
        μ K + μ L ≤ μ (U ∩ G) + μ (V ∩ G) := by
          apply add_le_add
          · exact μ.mono (Set.subset_inter (subset_closure.trans hCU) (hK.2.trans Set.inter_subset_left))
          · exact μ.mono (Set.subset_inter hLV (hL.2.trans Set.sdiff_subset))
        _ = μ ((U ∩ G) ∪ (V ∩ G)) :=
          (hμ.union_eq_add_of_disjoint (U ∩ G) (V ∩ G) (hU.inter hG) (hV.inter hG)
            (hVU.symm.mono Set.inter_subset_left Set.inter_subset_left)).symm
        _ ≤ μ G := μ.mono (Set.union_subset Set.inter_subset_right Set.inter_subset_right)

/-- [kallenberg2021], Lemma 2.29: every Borel set is Carathéodory measurable for a regular outer
measure. -/
theorem borel_le_caratheodory_of_isRegular [R1Space S] {μ : OuterMeasure S} (hμ : μ.IsRegular) :
    borel S ≤ μ.caratheodory := by
  refine MeasurableSpace.generateFrom_le fun B hB ↦ μ.isCaratheodory_iff_le.2 fun A ↦ ?_
  rw [hμ.eq_iInf_isOpen A]
  refine le_iInf fun G ↦ le_iInf fun hG ↦ le_iInf fun hAG ↦ ?_
  calc
    μ (A ∩ B) + μ (A \ B) ≤ μ (G ∩ B) + μ (G \ B) :=
      add_le_add (μ.mono (Set.inter_subset_inter_left B hAG))
        (μ.mono (Set.sdiff_subset_sdiff_left hAG))
    _ ≤ μ G := add_inter_add_sdiff_le_of_isOpen hμ hG hB

end Kallenberg.Internal.MeasuresAndKernels
