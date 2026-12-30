/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Measure.DefinitionsRegularOuterMeasure

/-! # Auxiliary results: Checks of the definition of a regular outer measure

Lemmas for the proofs of the statements of `Kallenberg.Measure.RegularOuterMeasures`. -/

@[expose] public section

open MeasureTheory TopologicalSpace Set
open scoped ENNReal

namespace Kallenberg.Internal.MeasuresAndKernels

variable {S : Type*} [TopologicalSpace S]

/-- Check of the definition of regularity: the outer measure of a measure is regular exactly when
the measure is outer regular, and inner regular on open sets by compact sets. -/
theorem isRegular_toOuterMeasure_iff [MeasurableSpace S] [OpensMeasurableSpace S] (μ : Measure S) :
    μ.toOuterMeasure.IsRegular ↔ μ.OuterRegular ∧ μ.InnerRegularWRT IsCompact IsOpen := by
  constructor
  · intro hμ
    constructor
    · refine ⟨?_⟩
      intro A _ r hr
      change μ.toOuterMeasure A < r at hr
      rw [hμ.eq_iInf_isOpen A] at hr
      simp only [iInf_lt_iff] at hr
      obtain ⟨G, hG, hAG, hGr⟩ := hr
      exact ⟨G, hAG, hG, hGr⟩
    · intro G hG r hr
      change r < μ.toOuterMeasure G at hr
      rw [hμ.eq_iSup_isCompact G hG] at hr
      simp only [lt_iSup_iff] at hr
      obtain ⟨K, hK, hKG, hrK⟩ := hr
      exact ⟨K, hKG, hK, hrK⟩
  · rintro ⟨houter, hinner⟩
    let _ : μ.OuterRegular := houter
    refine ⟨?_, ?_, ?_⟩
    · intro G H _ hH hdisj
      exact measure_union hdisj hH.measurableSet
    · intro A
      change μ A = ⨅ (G : Set S) (_ : IsOpen G) (_ : A ⊆ G), μ G
      rw [Set.measure_eq_iInf_isOpen A μ]
      exact iInf_congr fun G ↦ iInf_comm
    · intro G hG
      change μ G = ⨆ (K : Set S) (_ : IsCompact K) (_ : K ⊆ G), μ K
      refine le_antisymm (le_of_forall_lt fun r hr ↦ ?_)
        (iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun hKG ↦ measure_mono hKG)
      obtain ⟨K, hKG, hK, hrK⟩ := hinner hG r hr
      exact hrK.trans_le (le_iSup_of_le K (le_iSup_of_le hK (le_iSup_of_le hKG le_rfl)))

/-- The outer measure that is infinite on every nonempty set is regular: regularity alone does not
give finiteness on compact sets. -/
theorem isRegular_outerMeasure_top : (⊤ : OuterMeasure S).IsRegular := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ _
    by_cases hG : G = ∅
    · subst G
      simp
    by_cases hH : H = ∅
    · subst H
      simp
    have hGne : G.Nonempty := nonempty_iff_ne_empty.mpr hG
    have hHne : H.Nonempty := nonempty_iff_ne_empty.mpr hH
    rw [OuterMeasure.top_apply (hGne.mono subset_union_left), OuterMeasure.top_apply hGne,
      OuterMeasure.top_apply hHne]
    simp
  · intro A
    by_cases hA : A = ∅
    · subst A
      simp only [measure_empty]
      refine le_antisymm zero_le ?_
      exact iInf_le_of_le (∅ : Set S)
        (iInf_le_of_le isOpen_empty (iInf_le_of_le Subset.rfl (by simp)))
    · have hAne : A.Nonempty := nonempty_iff_ne_empty.mpr hA
      rw [OuterMeasure.top_apply hAne]
      refine le_antisymm ?_ le_top
      exact le_iInf fun G ↦ le_iInf fun _ ↦ le_iInf fun hAG ↦
        (OuterMeasure.top_apply (hAne.mono hAG)).ge
  · intro G _
    by_cases hG : G = ∅
    · subst G
      simp only [measure_empty]
      refine le_antisymm zero_le ?_
      exact iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun hK ↦ by
        have hK0 : K = ∅ := subset_empty_iff.mp hK
        subst K
        simp
    · have hGne : G.Nonempty := nonempty_iff_ne_empty.mpr hG
      rw [OuterMeasure.top_apply hGne]
      refine le_antisymm ?_ le_top
      obtain ⟨x, hx⟩ := hGne
      calc
        ∞ = (⊤ : OuterMeasure S) {x} := (OuterMeasure.top_apply (singleton_nonempty x)).symm
        _ ≤ ⨆ (K : Set S) (_ : IsCompact K) (_ : K ⊆ G), (⊤ : OuterMeasure S) K :=
          le_iSup_of_le {x} (le_iSup_of_le isCompact_singleton
            (le_iSup_of_le (singleton_subset_iff.mpr hx) le_rfl))

/-- Check of the two definitions: a regular outer measure restricts to an inner content on the open
sets exactly when it is finite on compact sets. -/
theorem isInnerContent_outerMeasure_iff [R1Space S] [WeaklyLocallyCompactSpace S] {μ : OuterMeasure S}
    (hμ : μ.IsRegular) :
    IsInnerContent (fun G : Opens S ↦ μ G) ↔ ∀ K : Set S, IsCompact K → μ K < ∞ := by
  constructor
  · intro h K hK
    obtain ⟨V, hVo, hKV, hVc⟩ := exists_isOpen_superset_and_isCompact_closure hK
    exact (measure_mono hKV).trans_lt (h.lt_top_of_isCompact_closure ⟨V, hVo⟩ hVc)
  · intro hfin
    refine ⟨fun _ _ h ↦ measure_mono h,
      fun G hG ↦ (measure_mono subset_closure).trans_lt (hfin _ hG), ?_, ?_, ?_⟩
    · intro G H hdisj
      change μ ((G : Set S) ∪ H) = μ G + μ H
      exact hμ.union_eq_add_of_disjoint G H G.isOpen H.isOpen hdisj
    · intro G
      simpa only [Opens.coe_iSup] using measure_iUnion_le (μ := μ) fun n ↦ (G n : Set S)
    · intro G
      refine le_antisymm ?_ (iSup_le fun U ↦ iSup_le fun _ ↦ iSup_le fun hUG ↦
        measure_mono (subset_closure.trans hUG))
      rw [hμ.eq_iSup_isCompact G G.isOpen]
      refine iSup_le fun K ↦ iSup_le fun hK ↦ iSup_le fun hKG ↦ ?_
      obtain ⟨V, hVo, hKV, hVG, hVc⟩ := exists_open_between_and_isCompact_closure hK G.isOpen hKG
      exact (measure_mono hKV).trans
        (le_iSup_of_le ⟨V, hVo⟩ (le_iSup_of_le hVc (le_iSup_of_le hVG le_rfl)))

end Kallenberg.Internal.MeasuresAndKernels
