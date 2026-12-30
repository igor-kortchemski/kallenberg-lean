/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Measure.LocallyFinite
public import Kallenberg.Internal.Measure.Topology

/-! # The dissecting semiring of the bounded measurable sets

The bounded measurable sets of a localized space form a dissecting semiring. A set of a generated
σ-algebra depends on countably many generators only. -/

@[expose] public section

open MeasureTheory

namespace Kallenberg.Internal.PointProcesses

/-- The bounded measurable sets of a localized space form a dissecting semiring. -/
lemma isDissectingSemiring_boundedMeasurable {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] :
    IsDissectingSemiring {B : Set S | MeasurableSet B ∧ Bornology.IsBounded B} := by
  have hRing : IsSetRing {B : Set S | MeasurableSet B ∧ Bornology.IsBounded B} :=
    ⟨⟨MeasurableSet.empty, Bornology.isBounded_empty⟩,
      fun _ _ hs ht ↦ ⟨hs.1.union ht.1, hs.2.union ht.2⟩,
      fun _ _ hs ht ↦ ⟨hs.1.diff ht.1, hs.2.subset Set.sdiff_subset⟩⟩
  refine ⟨hRing.isSetSemiring, fun B hB ↦ hB, ?_, ?_⟩
  · apply le_antisymm
    · exact MeasurableSpace.generateFrom_le (fun B hB ↦ hB.1)
    · intro A hA
      have hUnion : A = ⋃ n, A ∩ LocalizedSpace.seq S n := by
        rw [← Set.inter_iUnion, LocalizedSpace.iUnion_seq, Set.inter_univ]
      rw [hUnion]
      exact MeasurableSet.iUnion fun n ↦
        MeasurableSpace.measurableSet_generateFrom
          ⟨hA.inter (LocalizedSpace.measurableSet_seq n),
            (LocalizedSpace.isBounded_seq n).subset Set.inter_subset_right⟩
  · intro B hBm hBb
    refine ⟨{B}, ?_, ?_⟩
    · rw [Finset.coe_singleton, Set.singleton_subset_iff]
      exact ⟨hBm, hBb⟩
    · rw [show (⋃₀ (↑({B} : Finset (Set S)) : Set (Set S))) = B by simp]

end Kallenberg.Internal.PointProcesses
