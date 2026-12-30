/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base

/-! # Auxiliary results

Ergodic families: one map, iterates, triviality of the invariant σ-field of a random element.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.InvariantSets`. -/

@[expose] public section

open Filter MeasureTheory

namespace Kallenberg.Internal.ErgodicTheory

/-- For a measure-preserving map, ergodicity is equivalent to every exactly invariant measurable set
having measure zero or having null complement. -/
private theorem ergodic_iff_measure_invariant_eq_zero_or_compl_eq_zero {α : Type*} [MeasurableSpace α]
    {f : α → α} {μ : Measure α} (hf : MeasurePreserving f μ μ) :
    Ergodic f μ ↔ ∀ ⦃I : Set α⦄, MeasurableSet I → f ⁻¹' I = I → μ I = 0 ∨ μ Iᶜ = 0 := by
  constructor
  · intro hE I hI hInv
    exact hE.toPreErgodic.measure_self_or_compl_eq_zero hI.nullMeasurableSet
      (Filter.EventuallyEqSet.of_eq hInv)
  · intro h
    refine Ergodic.of_preimage_eq hf ?_
    intro I hI hInv
    rw [eventuallyEmptyOrUniv_iff']
    rcases h hI hInv with hzero | hcompl
    · left
      exact ae_eq_empty.mpr hzero
    · right
      exact ae_eq_univ.mpr hcompl

variable {S : Type*} [MeasurableSpace S]

/-- Check of `ErgodicFamily`: for one map, it is Mathlib's `Ergodic`, which uses the almost
invariant sets. -/
theorem ergodicFamily_unit_iff {T : S → S} {μ : Measure S} : ErgodicFamily (fun _ : Unit ↦ T) μ ↔ Ergodic T μ := by
  constructor
  · intro h
    exact (ergodic_iff_measure_invariant_eq_zero_or_compl_eq_zero (h.measurePreserving ())).mpr
      (fun _ hI hInv ↦ h.measure_eq_zero_or hI fun _ ↦ hInv)
  · intro h
    refine ⟨fun _ ↦ h.toMeasurePreserving, ?_⟩
    intro I hI hInv
    exact (ergodic_iff_measure_invariant_eq_zero_or_compl_eq_zero h.toMeasurePreserving).mp h hI (hInv ())

/-- Check of `ErgodicFamily`: the iterates of a map form an ergodic family iff the map is ergodic.
-/
theorem ergodicFamily_iterate_iff {T : S → S} {μ : Measure S} : ErgodicFamily (fun n : ℕ ↦ T^[n]) μ ↔ Ergodic T μ := by
  constructor
  · intro h
    have hT : MeasurePreserving T μ μ := by simpa using h.measurePreserving 1
    refine (ergodic_iff_measure_invariant_eq_zero_or_compl_eq_zero hT).mpr ?_
    intro I hI hInv
    refine h.measure_eq_zero_or hI ?_
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ, Set.preimage_comp, ih, hInv]
  · intro h
    refine ⟨fun n ↦ h.toMeasurePreserving.iterate n, ?_⟩
    intro I hI hInv
    have hInv_one : T ⁻¹' I = I := by simpa using hInv 1
    exact (ergodic_iff_measure_invariant_eq_zero_or_compl_eq_zero h.toMeasurePreserving).mp h hI hInv_one

/-- [kallenberg2021], before Lemma 25.5: for a map that preserves the law of `ξ`, ergodicity means
that the σ-field `𝓘_ξ = ξ⁻¹ 𝓘` is `P`-trivial. -/
theorem ergodic_map_iff_measure_comap_invariants_eq_zero_or_one {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → S}
    (hξ : Measurable ξ) {T : S → S} (hT : MeasurePreserving T (P.map ξ) (P.map ξ)) :
    Ergodic T (P.map ξ) ↔ ∀ A, MeasurableSet[(MeasurableSpace.invariants T).comap ξ] A → P A = 0 ∨ P A = 1 := by
  constructor
  · intro hE A hA
    rcases MeasurableSpace.measurableSet_comap.mp hA with ⟨I, hI, rfl⟩
    have hI0 : MeasurableSet I := hI.1
    have hInv : T ⁻¹' I = I := hI.2
    have h01 : (P.map ξ) I = 0 ∨ (P.map ξ) I = 1 :=
      hE.toPreErgodic.prob_eq_zero_or_one hI0.nullMeasurableSet
        (Filter.EventuallyEqSet.of_eq hInv)
    simpa only [Measure.map_apply hξ hI0] using h01
  · intro h
    refine (ergodic_iff_measure_invariant_eq_zero_or_compl_eq_zero hT).mpr ?_
    intro I hI hInv
    have hA : MeasurableSet[(MeasurableSpace.invariants T).comap ξ] (ξ ⁻¹' I) :=
      MeasurableSpace.measurableSet_comap.mpr ⟨I, ⟨hI, hInv⟩, rfl⟩
    have h01map : (P.map ξ) I = 0 ∨ (P.map ξ) I = 1 := by
      simpa only [Measure.map_apply hξ hI] using h (ξ ⁻¹' I) hA
    rcases h01map with hzero | hone
    · exact Or.inl hzero
    · exact Or.inr ((prob_compl_eq_zero_iff hI).mpr hone)

end Kallenberg.Internal.ErgodicTheory
