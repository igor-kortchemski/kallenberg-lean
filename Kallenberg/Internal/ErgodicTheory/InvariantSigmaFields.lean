/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base

/-! # Auxiliary results: checks of the invariant σ-fields and of measurable flows

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.InvariantSets`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} [MeasurableSpace S]

/-- The σ-field of the jointly invariant sets is contained in the σ-field of the space. -/
theorem jointInvariants_le {A : Type*} (T : A → S → S) : MeasurableSpace.jointInvariants T ≤ ‹MeasurableSpace S› :=
  inf_le_left

/-- Check of `MeasurableSpace.jointInvariants`: its sets are the measurable sets that are invariant
under every map of the family. -/
theorem measurableSet_jointInvariants_iff {A : Type*} {T : A → S → S} {I : Set S} :
    MeasurableSet[MeasurableSpace.jointInvariants T] I ↔ MeasurableSet I ∧ ∀ t, T t ⁻¹' I = I := by
  constructor
  · intro h
    rw [MeasurableSpace.jointInvariants, MeasurableSpace.measurableSet_inf,
      MeasurableSpace.measurableSet_iInf] at h
    exact ⟨h.1, fun t ↦ (MeasurableSpace.measurableSet_invariants.mp (h.2 t)).2⟩
  · rintro ⟨hI, h⟩
    rw [MeasurableSpace.jointInvariants, MeasurableSpace.measurableSet_inf,
      MeasurableSpace.measurableSet_iInf]
    exact ⟨hI, fun t ↦ MeasurableSpace.measurableSet_invariants.mpr ⟨hI, h t⟩⟩

/-- Check of `MeasurableSpace.jointInvariants`: for the iterates of one map `T`, it is the invariant
σ-field of `T`. -/
theorem jointInvariants_iterate {T : S → S} :
    MeasurableSpace.jointInvariants (fun n : ℕ ↦ T^[n]) = MeasurableSpace.invariants T := by
  ext I
  rw [measurableSet_jointInvariants_iff, MeasurableSpace.measurableSet_invariants]
  constructor
  · rintro ⟨hI, h⟩
    exact ⟨hI, by simpa using h 1⟩
  · rintro ⟨hI, h⟩
    exact ⟨hI, fun n ↦ (show Function.IsFixedPt (Set.preimage T) I from h).preimage_iterate n⟩

/-- Check of `MeasurableSpace.jointInvariants`: for a measurable group action, it is the σ-field
`invariantsSMul` of Chapter 3. -/
theorem jointInvariants_smul {G : Type*} [Group G] [MulAction G S] :
    MeasurableSpace.jointInvariants (fun (g : G) (x : S) ↦ g • x) = MeasurableSpace.invariantsSMul G S := by
  ext I
  rw [measurableSet_jointInvariants_iff, MeasurableSpace.invariantsSMul,
    MeasurableSpace.measurableSet_iInf]
  constructor
  · rintro ⟨hI, h⟩
    intro g
    exact MeasurableSpace.measurableSet_invariants.mpr ⟨hI, h g⟩
  · intro h
    exact ⟨(MeasurableSpace.measurableSet_invariants.mp (h 1)).1, fun g ↦
      (MeasurableSpace.measurableSet_invariants.mp (h g)).2⟩

/-- Check of `MeasurableSpace.jointAEInvariants`: for the iterates of one map `T` that preserves the
`μ`-null sets, it is the almost invariant σ-field of `T`. -/
theorem jointAEInvariants_iterate {T : S → S} {μ : Measure S} (hT : QuasiMeasurePreserving T μ μ) :
    MeasurableSpace.jointAEInvariants (fun n : ℕ ↦ T^[n]) μ = MeasurableSpace.aeInvariants T μ := by
  ext s
  constructor
  · rintro ⟨hs, h⟩
    exact ⟨hs, by simpa using h 1⟩
  · rintro ⟨hs, h⟩
    exact ⟨hs, fun n ↦ hT.preimage_iterate_ae_eq n h⟩

/-- Check of `IsMeasurableFlow`: a jointly measurable additive action, in Mathlib's sense, is a
measurable flow. -/
theorem isMeasurableFlow_vadd {A : Type*} [AddMonoid A] [MeasurableSpace A] [AddAction A S] [MeasurableVAdd₂ A S] :
    IsMeasurableFlow (fun (a : A) (x : S) ↦ a +ᵥ x) := by
  refine ⟨?_, ?_⟩
  · intro s t
    exact funext fun x ↦ add_vadd s t x
  · have h : (fun p : S × A ↦ p.2 +ᵥ p.1) = Function.uncurry (· +ᵥ ·) ∘ Prod.swap := rfl
    rw [h]
    exact measurable_vadd.comp measurable_swap

/-- Check of `IsMeasurableFlow`: the iterates of a measurable map form a measurable flow in discrete
time. -/
theorem isMeasurableFlow_iterate {T : S → S} (hT : Measurable T) : IsMeasurableFlow (fun n : ℕ ↦ T^[n]) := by
  refine ⟨?_, ?_⟩
  · intro s t
    exact Function.iterate_add T s t
  · exact measurable_from_prod_countable_left fun n ↦ hT.iterate n

end Kallenberg.Internal.ErgodicTheory
