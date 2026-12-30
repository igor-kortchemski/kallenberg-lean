/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.DissectingSemiring

/-! # Dissecting rings

A dissecting ring of a localized Borel space contains a sequence of sets that generates the
σ-algebra. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Kallenberg.Internal.PointProcesses

/-- A dissecting ring of a Borel space contains a sequence of sets that generates the σ-algebra. -/
lemma exists_seq_generateFrom_of_isDissectingRing {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S]
    {C : Set (Set S)} (hC : IsDissectingRing C) :
    ∃ T : ℕ → Set S, (∀ n, T n ∈ C) ∧
      MeasurableSpace.generateFrom (Set.range T) = ‹MeasurableSpace S› := by
  obtain ⟨e, he⟩ := (MeasurableSpace.countable_countableGeneratingSet (α := S)).exists_eq_range
    ⟨∅, MeasurableSpace.empty_mem_countableGeneratingSet⟩
  have hCgen : MeasurableSpace.generateFrom C = ‹MeasurableSpace S› := hC.isDissectingSemiring.generate
  have hmemC : ∀ n, MeasurableSet[MeasurableSpace.generateFrom C] (e n) := by
    intro n
    rw [hCgen]
    exact MeasurableSpace.measurableSet_countableGeneratingSet (he ▸ Set.mem_range_self n)
  choose D hDC hDc hmem using fun n ↦
    Kallenberg.Internal.Measure.exists_countable_subset_measurableSet_generateFrom (hmemC n)
  have hEsub : insert ∅ (⋃ n, D n) ⊆ C :=
    Set.insert_subset hC.isSetRing.empty_mem (Set.iUnion_subset hDC)
  have hEgen : MeasurableSpace.generateFrom (insert ∅ (⋃ n, D n)) = ‹MeasurableSpace S› := by
    apply le_antisymm
    · rw [← hCgen]
      exact MeasurableSpace.generateFrom_mono hEsub
    · rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := S), he]
      apply MeasurableSpace.generateFrom_le
      rintro _ ⟨n, rfl⟩
      exact MeasurableSpace.generateFrom_mono
        ((Set.subset_iUnion D n).trans (Set.subset_insert _ _)) _ (hmem n)
  obtain ⟨T, hT⟩ := ((Set.countable_iUnion hDc).insert ∅).exists_eq_range ⟨∅, Set.mem_insert _ _⟩
  exact ⟨T, fun n ↦ hEsub (hT ▸ Set.mem_range_self n), hT ▸ hEgen⟩

end Kallenberg.Internal.PointProcesses
