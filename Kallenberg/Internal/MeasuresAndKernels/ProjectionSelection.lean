/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Measure.Supplements

/-! # Auxiliary results: Selections on the projection, and maximal elements

Lemmas for the proofs of the statements of `Kallenberg.Appendix.MeasurableSelections`. -/

@[expose] public section

open MeasureTheory

namespace Kallenberg.Internal.MeasuresAndKernels

/-- A measurable subset of the projection, of full measure in it, with a measurable selection. -/
theorem exists_measurableSet_subset_fst_image_and_measurable_selection {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [StandardBorelSpace S] {A : Set (Ω × S)} (hA : MeasurableSet A) (P : Measure Ω) [IsProbabilityMeasure P] :
    ∃ B : Set Ω, MeasurableSet B ∧ B ⊆ Prod.fst '' A ∧ P (Prod.fst '' A \ B) = 0 ∧
      ∃ ξ : B → S, Measurable ξ ∧ ∀ ω : B, ((ω : Ω), ξ ω) ∈ A := by
  rcases isEmpty_or_nonempty S with hS | hS
  · have hA0 : A = ∅ := Set.eq_empty_of_forall_notMem fun p _ ↦ hS.false p.2
    subst hA0
    exact ⟨∅, MeasurableSet.empty, by simp, by simp, fun ω ↦ absurd ω.2 (Set.notMem_empty _), measurable_of_subsingleton_codomain _,
      fun ω ↦ absurd ω.2 (Set.notMem_empty _)⟩
  · obtain ⟨ξ, hξ, h⟩ := MeasureTheory.exists_measurable_selection_ae_of_standardBorelSpace hA P
    have hB : MeasurableSet {ω | (ω, ξ ω) ∈ A} := hA.preimage (measurable_id.prodMk hξ)
    refine ⟨{ω | (ω, ξ ω) ∈ A}, hB, fun ω hω ↦ ⟨_, hω, rfl⟩, ?_, fun ω ↦ ξ ω, hξ.comp measurable_subtype_coe, fun ω ↦ ω.2⟩
    refine measure_mono_null ?_ (ae_iff.1 h)
    rintro ω ⟨h1, h2⟩ h3
    exact h2 (h3 h1)

/-- A selection that is defined everywhere exists iff the target space is nonempty. -/
theorem exists_measurable_selection_ae_iff_nonempty {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [StandardBorelSpace S]
    {A : Set (Ω × S)} (hA : MeasurableSet A) (P : Measure Ω) [IsProbabilityMeasure P] :
    (∃ ξ : Ω → S, Measurable ξ ∧ ∀ᵐ ω ∂P, ω ∈ Prod.fst '' A → (ω, ξ ω) ∈ A) ↔ Nonempty S := by
  constructor
  · rintro ⟨ξ, -⟩
    exact P.nonempty_of_neZero.map ξ
  · intro _
    exact MeasureTheory.exists_measurable_selection_ae_of_standardBorelSpace hA P

/-- Zorn's lemma, with upper bounds for chains. -/
theorem exists_maximal_of_forall_isChain_exists_upper_bound {S : Type*} [PartialOrder S]
    (h : ∀ A : Set S, IsChain (· ≤ ·) A → ∃ b : S, ∀ s ∈ A, s ≤ b) : ∃ m : S, ∀ s : S, m ≤ s → s = m := by
  obtain ⟨m, hm⟩ := zorn_le h
  exact ⟨m, fun s hs ↦ (hm.eq_of_le hs).symm⟩

end Kallenberg.Internal.MeasuresAndKernels
