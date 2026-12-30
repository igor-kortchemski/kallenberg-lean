/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.Definitions

/-! # Auxiliary results: Compactness by subbasic covers

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.FellTopology`. -/

@[expose] public section

open TopologicalSpace

namespace Kallenberg.Internal.RandomSets.FellCompact

/-- The Fell topology on the space of closed subsets of an arbitrary topological space is compact.
-/
theorem compact (S : Type*) [TopologicalSpace S] : CompactSpace (FellCloseds S) := by
  let 𝓑 : Set (Set (FellCloseds S)) :=
    {A | ∃ G : Set S, IsOpen G ∧ A = FellCloseds.hit G} ∪
      {A | ∃ K : Set S, IsCompact K ∧ A = (FellCloseds.hit K)ᶜ}
  refine compactSpace_generateFrom (S := 𝓑) rfl ?_
  intro P hP hcover
  let I := {G : Set S // IsOpen G ∧ FellCloseds.hit G ∈ P}
  let W : Set S := ⋃ i : I, (i : Set S)
  have hWo : IsOpen W := isOpen_iUnion fun i => i.2.1
  let F : FellCloseds S := Closeds.mk Wᶜ hWo.isClosed_compl
  have hFmem : F ∈ ⋃₀ P := by
    rw [hcover]
    trivial
  rcases Set.mem_sUnion.mp hFmem with ⟨A, hAP, hFA⟩
  have hKexists : ∃ K : Set S, IsCompact K ∧ (FellCloseds.hit K)ᶜ ∈ P ∧ K ⊆ W := by
    rcases hP hAP with ⟨G, hGo, rfl⟩ | ⟨K, hKc, rfl⟩
    · exfalso
      rcases hFA with ⟨x, hxF, hxG⟩
      have hGW : G ⊆ W := Set.subset_iUnion (fun i : I => (i : Set S)) ⟨G, hGo, hAP⟩
      exact hxF (hGW hxG)
    · refine ⟨K, hKc, hAP, ?_⟩
      intro x hxK
      by_contra hxW
      exact hFA ⟨x, hxW, hxK⟩
  obtain ⟨K, hKc, hKmissP, hKW⟩ := hKexists
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun i : I => (i : Set S)) (fun i => i.2.1) hKW
  let Q : Set (Set (FellCloseds S)) :=
    insert (FellCloseds.hit K)ᶜ ((fun i : I => FellCloseds.hit (i : Set S)) '' (t : Set I))
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro A hAQ
    rcases Set.mem_insert_iff.mp hAQ with rfl | hAimage
    · exact hKmissP
    · rcases hAimage with ⟨i, hi, rfl⟩
      exact i.2.2
  · exact Set.Finite.insert _ (t.finite_toSet.image _)
  · apply Set.eq_univ_of_forall
    intro F'
    rw [Set.mem_sUnion]
    by_cases hFK : (F' : Set S) ∩ K = ∅
    · refine ⟨(FellCloseds.hit K)ᶜ, Set.mem_insert _ _, ?_⟩
      simp only [Set.mem_compl_iff, FellCloseds.hit, Set.mem_ofPred_eq, Set.not_nonempty_iff_eq_empty]
      exact hFK
    · obtain ⟨x, hxF', hxK⟩ := Set.nonempty_iff_ne_empty.mpr hFK
      rcases Set.mem_iUnion₂.mp (ht hxK) with ⟨i, hit_mem, hxi⟩
      refine ⟨FellCloseds.hit (i : Set S), Set.mem_insert_of_mem _ ⟨i, hit_mem, rfl⟩, ?_⟩
      exact ⟨x, hxF', hxi⟩

end Kallenberg.Internal.RandomSets.FellCompact
