/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.Definitions

/-! # Auxiliary results: Strong interpolation and cofinal capacity values

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.SeparatingClasses`. -/

@[expose] public section

open TopologicalSpace

namespace Kallenberg.Internal.RandomSets.ClassRefinement

/-- A separating class contains the empty set. -/
theorem empty_mem {S : Type*} [TopologicalSpace S] {𝒰 : Set (Set S)} (h : IsSeparatingClass 𝒰) :
    ∅ ∈ 𝒰 := by
  obtain ⟨U, hU, -, hU'⟩ := h.exists_between ∅ ∅ isCompact_empty isOpen_empty (Set.empty_subset ∅)
  rw [Set.subset_empty_iff] at hU'
  rwa [hU'] at hU

end Kallenberg.Internal.RandomSets.ClassRefinement

namespace Kallenberg.Internal.RandomSets

/-- [kallenberg2021], in the proof of Theorem 34.22: a separating class satisfies the stronger
property `K ⊆ interior U`, `closure U ⊆ G`. -/
theorem exists_subset_interior_and_closure_subset_of_isSeparatingClass {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [T2Space S] {𝒰 : Set (Set S)}
    (h𝒰 : IsSeparatingClass 𝒰) {K G : Set S} (hK : IsCompact K) (hG : IsOpen G) (hKG : K ⊆ G) :
    ∃ U ∈ 𝒰, K ⊆ interior U ∧ closure U ⊆ G := by
  obtain ⟨L, hL, hKL, hLG⟩ := exists_compact_between hK hG hKG
  obtain ⟨M, hM, hLM, hMG⟩ := exists_compact_between hL hG hLG
  obtain ⟨U, hU, hLU, hUM⟩ := h𝒰.exists_between L (interior M) hL isOpen_interior hLM
  refine ⟨U, hU, hKL.trans (interior_mono hLU), ?_⟩
  exact (closure_mono hUM).trans ((closure_minimal interior_subset hM.isClosed).trans hMG)

/-- Project generalization of [kallenberg2021], Theorem 34.22: the inner and outer capacities of a
non-decreasing function do not change if the class `𝒰` is replaced by a separating subclass. -/
theorem innerCapacity_eq_and_outerCapacity_eq_of_subset {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [T2Space S] {α : Type*} [ConditionallyCompleteLinearOrder α]
    {𝒰 𝒱 : Set (Set S)} (h𝒰 : IsSeparatingClass 𝒰) (h𝒱 : IsSeparatingClass 𝒱) (hsub : 𝒱 ⊆ 𝒰) {h : Set S → α} (hh : MonotoneOn h 𝒰) :
    (∀ G, IsOpen G → innerCapacity 𝒱 h G = innerCapacity 𝒰 h G) ∧ ∀ K, IsCompact K → outerCapacity 𝒱 h K = outerCapacity 𝒰 h K := by
  have hinner : ∀ G, IsOpen G → innerCapacity 𝒱 h G = innerCapacity 𝒰 h G := by
    intro G hG
    unfold innerCapacity
    refine csSup_eq_csSup_of_forall_exists_le ?_ ?_
    · rintro x ⟨U, ⟨hU, hclU⟩, rfl⟩
      exact ⟨h U, ⟨U, ⟨hsub hU, hclU⟩, rfl⟩, le_rfl⟩
    · rintro y ⟨U, ⟨hU, hclU⟩, rfl⟩
      obtain ⟨V, hV, hclUV, hclVG⟩ :=
        exists_subset_interior_and_closure_subset_of_isSeparatingClass h𝒱 (h𝒰.isCompact_closure U hU) hG hclU
      refine ⟨h V, ⟨V, ⟨hV, hclVG⟩, rfl⟩, ?_⟩
      exact hh hU (hsub hV) ((subset_closure.trans hclUV).trans interior_subset)
  have houter : ∀ K, IsCompact K → outerCapacity 𝒱 h K = outerCapacity 𝒰 h K := by
    intro K hK
    unfold outerCapacity
    refine csInf_eq_csInf_of_forall_exists_le ?_ ?_
    · rintro x ⟨U, ⟨hU, hKU⟩, rfl⟩
      exact ⟨h U, ⟨U, ⟨hsub hU, hKU⟩, rfl⟩, le_rfl⟩
    · rintro y ⟨U, ⟨hU, hKU⟩, rfl⟩
      obtain ⟨V, hV, hKV, hclVU⟩ :=
        exists_subset_interior_and_closure_subset_of_isSeparatingClass h𝒱 hK isOpen_interior hKU
      refine ⟨h V, ⟨V, ⟨hV, hKV⟩, rfl⟩, ?_⟩
      exact hh (hsub hV) hU ((subset_closure.trans hclVU).trans interior_subset)
  exact ⟨hinner, houter⟩

end Kallenberg.Internal.RandomSets
