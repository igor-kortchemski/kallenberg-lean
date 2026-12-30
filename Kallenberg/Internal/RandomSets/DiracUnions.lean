/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.Definitions
public import Kallenberg.Internal.RandomSets.FellMetric
public import Kallenberg.Internal.RandomSets.HitSubbasis

/-! # Auxiliary results: Atoms of a finite configuration

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.FellTopology`. -/

@[expose] public section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace Kallenberg.Internal.RandomSets

/-- A finite sum of Dirac masses is positive on a singleton iff one of the points equals it. -/
private lemma sum_dirac_singleton_pos {α : Type*} {ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset ι) (F : ι → α) (G : α) :
    0 < (∑ i ∈ s, Measure.dirac (F i)) {G} ↔ ∃ i ∈ s, F i = G := by
  classical
  rw [Measure.finsetSum_apply]
  simp only [Measure.dirac_apply, Set.indicator, Set.mem_singleton_iff, Pi.one_apply]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      by_cases h : F a = G
      · simp [h]
      · rw [ite_eq_right h, zero_add, ih]
        simp [h]

/-- Check of `FellCloseds.atomUnion`: for a finite sum of Dirac masses it is the union of the sets.
-/
theorem coe_atomUnion_sum_dirac {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [T2Space S] {ι : Type*} (s : Finset ι) (F : ι → FellCloseds S) :
    (FellCloseds.atomUnion (∑ i ∈ s, Measure.dirac (F i)) : Set S) = ⋃ i ∈ s, (F i : Set S) := by
  have : PolishSpace (FellCloseds S) := polishSpace_fellCloseds S
  have : MeasurableSingletonClass (FellCloseds S) := inferInstance
  rw [FellCloseds.atomUnion]
  change (Closeds.closure
    (⋃ G ∈ {G : FellCloseds S | 0 < (∑ i ∈ s, Measure.dirac (F i)) {G}}, (G : Set S)) : Set S) = _
  rw [Closeds.coe_closure]
  have hset : (⋃ G ∈ {G : FellCloseds S | 0 < (∑ i ∈ s, Measure.dirac (F i)) {G}}, (G : Set S)) =
      ⋃ i ∈ s, (F i : Set S) := by
    ext x
    simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨G, hG, hxG⟩
      rw [sum_dirac_singleton_pos] at hG
      rcases hG with ⟨i, hi, rfl⟩
      exact ⟨i, hi, hxG⟩
    · rintro ⟨i, hi, hxi⟩
      exact ⟨F i, by rw [sum_dirac_singleton_pos]; exact ⟨i, hi, rfl⟩, hxi⟩
  rw [hset]
  exact (isClosed_biUnion_finset fun i _ => (show IsClosed ((F i : FellCloseds S) : Set S) from TopologicalSpace.Closeds.isClosed (F i))).closure_eq

end Kallenberg.Internal.RandomSets
