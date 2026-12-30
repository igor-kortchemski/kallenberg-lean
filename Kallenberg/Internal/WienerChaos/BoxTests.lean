/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.TensorPowers
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! # Auxiliary results: Local uniqueness on finite rectangles

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.TensorKernels`. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Kallenberg.Internal.WienerChaos.BoxTests

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [hμ : SigmaFinite μ] {n : ℕ}
  {f : (Fin n → S) → ℝ}

omit hμ in
/-- A function integrable on a measurable rectangle in a finite product is zero almost everywhere
there if its
integral vanishes on every measurable subrectangle. -/
theorem local_zero (B : Fin n → Set S) (hB : ∀ i, MeasurableSet (B i))
    (hi : IntegrableOn f (Set.univ.pi B) (Measure.pi (fun _ : Fin n ↦ μ)))
    (hz : ∀ A : Fin n → Set S, (∀ i, MeasurableSet (A i)) → (∀ i, A i ⊆ B i) →
      (∫ x in Set.univ.pi A, f x ∂Measure.pi (fun _ : Fin n ↦ μ)) = 0) :
    f =ᵐ[(Measure.pi (fun _ : Fin n ↦ μ)).restrict (Set.univ.pi B)] 0 := by
  apply hi.ae_eq_zero_of_forall_setIntegral_eq_zero
  have hwhole :
      ∫ x, f x ∂(Measure.pi (fun _ : Fin n ↦ μ)).restrict (Set.univ.pi B) = 0 := by
    exact hz B hB (fun _ ↦ Set.Subset.rfl)
  have hzero : ∀ s : Set (Fin n → S), MeasurableSet s →
      (∫ x in s, f x ∂(Measure.pi (fun _ : Fin n ↦ μ)).restrict (Set.univ.pi B)) = 0 := by
    intro s hs
    refine MeasurableSpace.induction_on_inter
      (C := fun s _ ↦
        (∫ x in s, f x ∂(Measure.pi (fun _ : Fin n ↦ μ)).restrict (Set.univ.pi B)) = 0)
      generateFrom_pi.symm isPiSystem_pi ?_ ?_ ?_ ?_ s hs
    · simp
    · intro t ht
      obtain ⟨A, hA, rfl⟩ := ht
      have hAm : ∀ i, MeasurableSet (A i) := fun i ↦ hA i (Set.mem_univ i)
      rw [Measure.restrict_restrict (MeasurableSet.univ_pi hAm), ← Set.pi_inter_distrib]
      exact hz (fun i ↦ A i ∩ B i) (fun i ↦ (hAm i).inter (hB i))
        (fun _ ↦ Set.inter_subset_right)
    · intro t ht iht
      rw [setIntegral_compl ht hi, hwhole, iht, sub_zero]
    · intro g hgd hgm ihg
      rw [integral_iUnion hgm hgd hi.integrableOn]
      simp only [ihg, tsum_zero]
  intro s hs _
  exact hzero s hs

/-- A function is zero almost everywhere for a product of sigma-finite measures if it is integrable
and has zero integral on every measurable rectangle with finite-measure factors. -/
theorem global_zero
    (hi : ∀ B : Fin n → Set S, (∀ i, MeasurableSet (B i)) → (∀ i, μ (B i) ≠ ∞) →
      IntegrableOn f (Set.univ.pi B) (Measure.pi (fun _ : Fin n ↦ μ)))
    (hz : ∀ A : Fin n → Set S, (∀ i, MeasurableSet (A i)) → (∀ i, μ (A i) ≠ ∞) →
      (∫ x in Set.univ.pi A, f x ∂Measure.pi (fun _ : Fin n ↦ μ)) = 0) :
    f =ᵐ[Measure.pi (fun _ : Fin n ↦ μ)] 0 := by
  have hUnion :
      (⋃ k : ℕ, Set.univ.pi (fun _ : Fin n ↦ spanningSets μ k)) = Set.univ := by
    rw [Set.iUnion_univ_pi_of_monotone (fun _ : Fin n ↦ monotone_spanningSets μ)]
    simp only [iUnion_spanningSets, Set.pi_univ]
  rw [← Measure.restrict_univ (μ := Measure.pi (fun _ : Fin n ↦ μ)), ← hUnion,
    ae_eq_restrict_iUnion_iff]
  intro k
  refine local_zero (fun _ : Fin n ↦ spanningSets μ k)
    (fun _ ↦ measurableSet_spanningSets μ k)
    (hi _ (fun _ ↦ measurableSet_spanningSets μ k)
      (fun _ ↦ ne_of_lt (measure_spanningSets_lt_top μ k))) ?_
  intro A hA hsub
  exact hz A hA fun i ↦ ne_of_lt <|
    (measure_mono (hsub i)).trans_lt (measure_spanningSets_lt_top μ k)

end Kallenberg.Internal.WienerChaos.BoxTests
