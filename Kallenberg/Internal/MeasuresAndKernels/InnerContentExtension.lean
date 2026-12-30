/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Measure.DefinitionsRegularOuterMeasure
public import Mathlib.MeasureTheory.OuterMeasure.Induced

/-! # Auxiliary results: Extension of an inner content to a unique regular outer measure

Lemmas for the proofs of the statements of `Kallenberg.Measure.RegularOuterMeasures`. -/

@[expose] public section

open MeasureTheory TopologicalSpace Set
open scoped ENNReal

namespace Kallenberg.Internal.MeasuresAndKernels

variable {S : Type*} [TopologicalSpace S]
/-- An inner content on the open sets extends to a regular outer measure ([kallenberg2021], Lemma
2.28), and this extension is unique. -/
theorem existsUnique_isRegular_outerMeasure_eq {μ : Opens S → ℝ≥0∞} (hμ : IsInnerContent μ) :
    ∃! ν : OuterMeasure S, ν.IsRegular ∧ ∀ G : Opens S, ν G = μ G := by
  classical
  let m : ∀ s : Set S, IsOpen s → ℝ≥0∞ := fun s hs ↦ μ ⟨s, hs⟩
  have h0 : m ∅ isOpen_empty = 0 := by
    change μ ⟨∅, isOpen_empty⟩ = 0
    exact hμ.empty
  have PU : ∀ ⦃f : ℕ → Set S⦄, (∀ i, IsOpen (f i)) → IsOpen (⋃ i, f i) :=
    fun _ hf ↦ isOpen_iUnion hf
  have msU : ∀ ⦃f : ℕ → Set S⦄ (hf : ∀ i, IsOpen (f i)),
      m (⋃ i, f i) (PU hf) ≤ ∑' i, m (f i) (hf i) := by
    intro f hf
    change μ ⟨⋃ i, f i, PU hf⟩ ≤ ∑' i, μ ⟨f i, hf i⟩
    have h := hμ.iSup_le_tsum (fun i ↦ (⟨f i, hf i⟩ : Opens S))
    rw [Opens.iSup_def] at h
    change μ ⟨⋃ i, f i, isOpen_iUnion hf⟩ ≤ ∑' i, μ ⟨f i, hf i⟩ at h
    exact h
  have m_mono : ∀ ⦃s₁ s₂ : Set S⦄ (hs₁ : IsOpen s₁) (hs₂ : IsOpen s₂),
      s₁ ⊆ s₂ → m s₁ hs₁ ≤ m s₂ hs₂ := by
    intro s₁ s₂ hs₁ hs₂ hst
    exact hμ.mono hst
  let ν : OuterMeasure S := inducedOuterMeasure m isOpen_empty h0
  have hν (G : Opens S) : ν G = μ G := by
    dsimp only [ν]
    exact inducedOuterMeasure_eq' PU msU m_mono G.isOpen
  have hν_iInf (A : Set S) :
      ν A = ⨅ (G : Set S) (_ : IsOpen G) (_ : A ⊆ G), ν G := by
    calc
      ν A = ⨅ (G : Set S) (hG : IsOpen G) (_ : A ⊆ G), m G hG := by
        dsimp only [ν]
        exact inducedOuterMeasure_eq_iInf PU msU m_mono A
      _ = ⨅ (G : Set S) (_ : IsOpen G) (_ : A ⊆ G), ν G := by
        refine iInf_congr fun G ↦ iInf_congr fun hG ↦ iInf_congr fun _ ↦ ?_
        exact (hν ⟨G, hG⟩).symm
  refine ⟨ν, ⟨?_, hν⟩, ?_⟩
  · refine ⟨?_, hν_iInf, ?_⟩
    · intro G H hG hH hd
      calc
        ν (G ∪ H) = ν (((⟨G, hG⟩ ⊔ ⟨H, hH⟩ : Opens S) : Set S)) := by simp only [Opens.coe_sup, Opens.coe_mk]
        _ = μ (⟨G, hG⟩ ⊔ ⟨H, hH⟩) := hν _
        _ = μ ⟨G, hG⟩ + μ ⟨H, hH⟩ := hμ.sup_eq_add_of_disjoint _ _ hd
        _ = ν G + ν H := by
          rw [← hν ⟨G, hG⟩, ← hν ⟨H, hH⟩]
          simp only [Opens.coe_mk]
    · intro G hG
      have hGν : ν G = μ ⟨G, hG⟩ := by simpa only [Opens.coe_mk] using hν ⟨G, hG⟩
      refine le_antisymm ?_ ?_
      · rw [hGν, hμ.eq_iSup_of_closure_subset]
        refine iSup_le fun U ↦ iSup_le fun hUc ↦ iSup_le fun hUG ↦ ?_
        calc
          μ U = ν U := (hν U).symm
          _ ≤ ν (closure (U : Set S)) := measure_mono subset_closure
          _ ≤ ⨆ (K : Set S) (_ : IsCompact K) (_ : K ⊆ G), ν K :=
            le_iSup₂_of_le (closure (U : Set S)) hUc (le_iSup_of_le hUG le_rfl)
      · exact iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun hKG ↦ measure_mono hKG
  · intro ν' hν'
    apply OuterMeasure.ext
    intro A
    calc
      ν' A = ⨅ (G : Set S) (_ : IsOpen G) (_ : A ⊆ G), ν' G := hν'.1.eq_iInf_isOpen A
      _ = ⨅ (G : Set S) (hG : IsOpen G) (_ : A ⊆ G), μ ⟨G, hG⟩ := by
        refine iInf_congr fun G ↦ iInf_congr fun hG ↦ iInf_congr fun _ ↦ ?_
        exact hν'.2 ⟨G, hG⟩
      _ = ⨅ (G : Set S) (_ : IsOpen G) (_ : A ⊆ G), ν G := by
        refine iInf_congr fun G ↦ iInf_congr fun hG ↦ iInf_congr fun _ ↦ ?_
        exact (hν ⟨G, hG⟩).symm
      _ = ν A := (hν_iInf A).symm

end Kallenberg.Internal.MeasuresAndKernels
