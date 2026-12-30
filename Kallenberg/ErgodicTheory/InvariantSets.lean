/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.Definitions
public import Kallenberg.Internal.ErgodicTheory.InvariantSigmaFields
public import Kallenberg.Internal.ErgodicTheory.ErgodicityChecks
public import Kallenberg.Internal.ErgodicTheory.FlowInvariantSigmaFields

/-! # Invariant σ-fields and ergodic families

[kallenberg2021], 25.4, 25.5. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-! ### Checks of the definitions -/

section ChecksInvariants

variable {S : Type*} [MeasurableSpace S]

/-- Check of `MeasurableSpace.jointInvariants`: its sets are the measurable sets that are invariant
under every map of the family. -/
theorem measurableSet_jointInvariants_iff {A : Type*} {T : A → S → S} {I : Set S} :
    MeasurableSet[MeasurableSpace.jointInvariants T] I ↔ MeasurableSet I ∧ ∀ t, T t ⁻¹' I = I := by
  exact Kallenberg.Internal.ErgodicTheory.measurableSet_jointInvariants_iff

/-- Check of `MeasurableSpace.jointInvariants`: for the iterates of one map `T`, it is the invariant
σ-field of `T`. -/
theorem jointInvariants_iterate {T : S → S} :
    MeasurableSpace.jointInvariants (fun n : ℕ ↦ T^[n]) = MeasurableSpace.invariants T := by
  exact Kallenberg.Internal.ErgodicTheory.jointInvariants_iterate

/-- Check of `MeasurableSpace.jointInvariants`: for a measurable group action, it is the σ-field
`invariantsSMul` of Chapter 3. -/
theorem jointInvariants_smul {G : Type*} [Group G] [MulAction G S] :
    MeasurableSpace.jointInvariants (fun (g : G) (x : S) ↦ g • x) = MeasurableSpace.invariantsSMul G S := by
  exact Kallenberg.Internal.ErgodicTheory.jointInvariants_smul

/-- Check of `MeasurableSpace.jointAEInvariants`: for the iterates of one map `T` that preserves the
`μ`-null sets, it is the almost invariant σ-field of `T`. -/
theorem jointAEInvariants_iterate {T : S → S} {μ : Measure S} (hT : QuasiMeasurePreserving T μ μ) :
    MeasurableSpace.jointAEInvariants (fun n : ℕ ↦ T^[n]) μ = MeasurableSpace.aeInvariants T μ := by
  exact Kallenberg.Internal.ErgodicTheory.jointAEInvariants_iterate hT

/-- Check of `MeasurableSpace.jointAEInvariants`, and Lemma 25.4 for flows: for a measurable flow on
`ℝ₊` that preserves `μ`, every almost invariant set is almost everywhere equal to an exactly
invariant one, although the flow has uncountably many maps. -/
theorem jointAEInvariants_eq_completionWithin_of_isMeasurableFlow {T : ℝ≥0 → S → S} (hT : IsMeasurableFlow T) {μ : Measure S} [SFinite μ]
    (hμ : ∀ t, MeasurePreserving (T t) μ μ) :
    MeasurableSpace.jointAEInvariants T μ = μ.completionWithin (MeasurableSpace.jointInvariants T) inf_le_left := by
  exact Kallenberg.Internal.ErgodicTheory.jointAEInvariants_eq_completionWithin_of_isMeasurableFlow hT hμ

/-- Check of `IsMeasurableFlow`: a jointly measurable additive action, in Mathlib's sense, is a
measurable flow. -/
theorem isMeasurableFlow_vadd {A : Type*} [AddMonoid A] [MeasurableSpace A] [AddAction A S] [MeasurableVAdd₂ A S] :
    IsMeasurableFlow (fun (a : A) (x : S) ↦ a +ᵥ x) := by
  exact Kallenberg.Internal.ErgodicTheory.isMeasurableFlow_vadd

/-- Check of `IsMeasurableFlow`: the iterates of a measurable map form a measurable flow in discrete
time. -/
theorem isMeasurableFlow_iterate {T : S → S} (hT : Measurable T) : IsMeasurableFlow (fun n : ℕ ↦ T^[n]) := by
  exact Kallenberg.Internal.ErgodicTheory.isMeasurableFlow_iterate hT

/-- Check of `ErgodicFamily`: for one map, it is Mathlib's `Ergodic`, which uses the almost
invariant sets. -/
theorem ergodicFamily_unit_iff {T : S → S} {μ : Measure S} : ErgodicFamily (fun _ : Unit ↦ T) μ ↔ Ergodic T μ := by
  exact Kallenberg.Internal.ErgodicTheory.ergodicFamily_unit_iff

/-- Check of `ErgodicFamily`: the iterates of a map form an ergodic family iff the map is ergodic.
-/
theorem ergodicFamily_iterate_iff {T : S → S} {μ : Measure S} : ErgodicFamily (fun n : ℕ ↦ T^[n]) μ ↔ Ergodic T μ := by
  exact Kallenberg.Internal.ErgodicTheory.ergodicFamily_iterate_iff

/-- Check of `ErgodicFamily`: for a jointly measurable action of a second countable, locally compact
group, such as `ℝ^d`, it is Mathlib's `ErgodicVAdd`, which uses the sets that are almost invariant
under each element of the group. -/
theorem ergodicFamily_vadd_iff {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [AddAction G S] [MeasurableVAdd₂ G S] {μ : Measure S} [SFinite μ] :
    ErgodicFamily (fun (g : G) (x : S) ↦ g +ᵥ x) μ ↔ ErgodicVAdd G S μ := by
  exact Kallenberg.Internal.ErgodicTheory.ergodicFamily_vadd_iff

/-- [kallenberg2021], before Lemma 25.5: for a map that preserves the law of `ξ`, ergodicity means
that the σ-field `𝓘_ξ = ξ⁻¹ 𝓘` is `P`-trivial. -/
theorem ergodic_map_iff_measure_comap_invariants_eq_zero_or_one {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → S}
    (hξ : Measurable ξ) {T : S → S} (hT : MeasurePreserving T (P.map ξ) (P.map ξ)) :
    Ergodic T (P.map ξ) ↔ ∀ A, MeasurableSet[(MeasurableSpace.invariants T).comap ξ] A → P A = 0 ∨ P A = 1 := by
  exact Kallenberg.Internal.ErgodicTheory.ergodic_map_iff_measure_comap_invariants_eq_zero_or_one hξ hT

end ChecksInvariants

end Kallenberg

