/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.Definitions
public import Kallenberg.Internal.RandomSets.ClassRefinement
public import Kallenberg.Internal.RandomSets.FellMetric
import Kallenberg.Internal.RandomSets.HitSubbasis
import Mathlib.Topology.Bases
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Closure
import Mathlib.Data.Set.Countable

/-! # Auxiliary results: A countable separating subclass

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.SeparatingClasses`. -/

@[expose] public section

open TopologicalSpace

namespace Kallenberg.Internal.RandomSets

/-- [kallenberg2021], Lemma A6.3: every separating class contains a countable separating class. -/
theorem exists_countable_isSeparatingClass {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] {𝒰 : Set (Set S)}
    (h𝒰 : IsSeparatingClass 𝒰) : ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ IsSeparatingClass 𝒱 := by
  classical
  have : PolishSpace (FellCloseds S) := polishSpace_fellCloseds S
  let rect : 𝒰 → Set (Compacts S × FellCloseds S) := fun U ↦
    {K : Compacts S | (K : Set S) ⊆ interior (U : Set S)} ×ˢ
      (FellCloseds.hit (closure (U : Set S)))ᶜ
  have hrect_open : ∀ U : 𝒰, IsOpen (rect U) := by
    intro U
    have h1 : IsOpen {K : Compacts S | (K : Set S) ⊆ interior (U : Set S)} :=
      Compacts.isOpen_subsets_of_isOpen isOpen_interior
    have h2 : IsOpen (FellCloseds.hit (closure (U : Set S)))ᶜ := by
      rw [isOpen_compl_iff]
      exact HitSubbasis.closed_hit (h𝒰.isCompact_closure (U : Set S) U.property)
    exact h1.prod h2
  obtain ⟨T, hTc, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable rect hrect_open
  let 𝒱 : Set (Set S) := Subtype.val '' T
  have h𝒱_sub : 𝒱 ⊆ 𝒰 := by
    rintro V ⟨U, -, rfl⟩
    exact U.property
  have h𝒱_count : 𝒱.Countable := hTc.image Subtype.val
  refine ⟨𝒱, h𝒱_sub, h𝒱_count, ?_⟩
  refine ⟨?_, ?_⟩
  · intro V hV
    rcases hV with ⟨U, -, rfl⟩
    exact h𝒰.isCompact_closure (U : Set S) U.property
  · intro K G hK hG hKG
    obtain ⟨U, hU, hKU_int, hclU_G⟩ :=
      exists_subset_interior_and_closure_subset_of_isSeparatingClass h𝒰 hK hG hKG
    let F : FellCloseds S := Closeds.mk Gᶜ hG.isClosed_compl
    let p : Compacts S × FellCloseds S := (⟨K, hK⟩, F)
    have hp_in : p ∈ ⋃ U : 𝒰, rect U := by
      refine Set.mem_iUnion.mpr ⟨⟨U, hU⟩, ?_, ?_⟩
      · exact hKU_int
      · have hF_coe : (F : Set S) = Gᶜ := rfl
        change ¬ ((F : Set S) ∩ closure U).Nonempty
        rintro ⟨x, hxGc, hxcl⟩
        rw [hF_coe] at hxGc
        exact hxGc (hclU_G hxcl)
    have hp_mem_T : p ∈ ⋃ U ∈ T, rect U := by
      rw [hT_eq]
      exact hp_in
    rcases Set.mem_iUnion₂.mp hp_mem_T with ⟨V, hVT, hpV⟩
    rw [Set.mem_prod] at hpV
    obtain ⟨hKV_int, hF_miss⟩ := hpV
    have hF_coe : (F : Set S) = Gᶜ := rfl
    have hclV_G : closure (V : Set S) ⊆ G := by
      intro x hxcl
      by_contra hxG
      apply hF_miss
      refine ⟨x, ?_, hxcl⟩
      rw [hF_coe]
      exact hxG
    refine ⟨(V : Set S), ⟨V, hVT, rfl⟩, ?_, ?_⟩
    · exact hKV_int.trans interior_subset
    · exact subset_closure.trans hclV_G

end Kallenberg.Internal.RandomSets
