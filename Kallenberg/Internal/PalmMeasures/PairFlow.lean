/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.ErgodicTheory.InvariantSets
public import Kallenberg.Internal.PalmMeasures.StationaryShifts
public import Kallenberg.Internal.PalmMeasures.StationaryTranslations

/-! # Auxiliary results: Measurable pair action and invariant traces

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.ModifiedPalmLaws`.

The joint shift `θ_x (μ, t) = (θ_x μ, x + t)` is not known to be jointly measurable on the pairs of
an arbitrary measure and a mark. It is a measurable flow on the pairs with a boundedly finite
measure. This file defines

* `PairFlow.incl`, the inclusion of these pairs in all the pairs;
* `PairFlow.retract`, a measurable retraction, which replaces a measure that is not boundedly finite
  by `0`;
* `PairFlow.act`, the joint shift on the pairs with a boundedly finite measure.

The maps `incl` and `retract` commute with the shifts, see `PairFlow.incl_act` and
`PairFlow.retract_vaddPair`. So the invariant σ-field of the flow `act` is the trace of the
invariant σ-field of all the pairs, see `PairFlow.trace`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Kallenberg.Internal.PalmMeasures

/-- Check of `Measure.vaddPairInvariants`: its sets are the measurable sets of pairs that are
exactly invariant under all the shifts. -/
theorem measurableSet_vaddPairInvariants_iff {T : Type*} [MeasurableSpace T] {d : ℕ} [AddAction (EuclideanSpace ℝ (Fin d)) T]
    {I : Set (Measure (EuclideanSpace ℝ (Fin d)) × T)} :
    MeasurableSet[Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] I ↔
      MeasurableSet I ∧ ∀ x : EuclideanSpace ℝ (Fin d), Measure.vaddPair x ⁻¹' I = I :=
  Kallenberg.measurableSet_jointInvariants_iff

namespace PairFlow

variable {T : Type*} {d : ℕ}

/-! ### The inclusion and the retraction -/

section Retraction

/-- The inclusion of the pairs of a boundedly finite measure and a mark in the pairs of a measure
and a mark. -/
def incl (y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) :
    Measure (EuclideanSpace ℝ (Fin d)) × T :=
  ((y.1 : Measure (EuclideanSpace ℝ (Fin d))), y.2)

/-- The retraction of the pairs of a measure and a mark on the pairs with a boundedly finite
measure: the measure is replaced by its boundedly finite version, which is `0` if the measure is not
boundedly finite. -/
noncomputable def retract (z : Measure (EuclideanSpace ℝ (Fin d)) × T) :
    BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T :=
  (z.1.boundedlyFiniteVersion, z.2)

/-- The inclusion `incl` is a section of `retract` over the pairs with a boundedly finite measure.
-/
theorem incl_retract {z : Measure (EuclideanSpace ℝ (Fin d)) × T} (hz : z.1.IsBoundedlyFinite) :
    incl (retract z) = z :=
  Prod.ext (Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hz) rfl

/-- The map `retract` is a retraction: `retract (incl y) = y`. -/
theorem retract_incl (y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) :
    retract (incl y) = y :=
  Prod.ext (Kallenberg.Internal.VagueConvergence.boundedlyFiniteVersion_eq_mk y.1.2) rfl

variable [MeasurableSpace T]

/-- The inclusion `incl` is measurable. -/
theorem measurable_incl :
    Measurable (incl : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T →
      Measure (EuclideanSpace ℝ (Fin d)) × T) :=
  (BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp measurable_fst).prodMk measurable_snd

/-- The retraction `retract` is measurable. -/
theorem measurable_retract :
    Measurable (retract : Measure (EuclideanSpace ℝ (Fin d)) × T →
      BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) :=
  (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp measurable_fst).prodMk measurable_snd

end Retraction

/-! ### The shifts of the pairs with a boundedly finite measure -/

section Action

variable [AddAction (EuclideanSpace ℝ (Fin d)) T]

/-- The joint shift `θ_x` on the pairs of a boundedly finite measure and a mark. -/
noncomputable def act (x : EuclideanSpace ℝ (Fin d)) (y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) :
    BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T :=
  retract (Measure.vaddPair x (incl y))

/-- The measure of the pair `θ_x z` is boundedly finite if and only if the measure of `z` is. -/
theorem isBoundedlyFinite_vaddPair (x : EuclideanSpace ℝ (Fin d)) (z : Measure (EuclideanSpace ℝ (Fin d)) × T) :
    (Measure.vaddPair x z).1.IsBoundedlyFinite ↔ z.1.IsBoundedlyFinite := by
  refine ⟨fun h ↦ ?_, fun h ↦ isBoundedlyFinite_map_add_left h x⟩
  have h' : (Measure.vaddPair (-x) (Measure.vaddPair x z)).1.IsBoundedlyFinite := isBoundedlyFinite_map_add_left h (-x)
  rwa [vaddPair_neg] at h'

/-- The inclusion `incl` commutes with the shifts. -/
theorem incl_act (x : EuclideanSpace ℝ (Fin d)) (y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) :
    incl (act x y) = Measure.vaddPair x (incl y) :=
  incl_retract ((isBoundedlyFinite_vaddPair x (incl y)).2 y.1.2)

/-- The retraction `retract` commutes with the shifts, also at the pairs whose measure is not
boundedly finite. -/
theorem retract_vaddPair (x : EuclideanSpace ℝ (Fin d)) (z : Measure (EuclideanSpace ℝ (Fin d)) × T) :
    retract (Measure.vaddPair x z) = act x (retract z) := by
  by_cases hz : z.1.IsBoundedlyFinite
  · rw [act, incl_retract hz]
  · have hx : ¬ (Measure.vaddPair x z).1.IsBoundedlyFinite := fun h ↦ hz ((isBoundedlyFinite_vaddPair x z).1 h)
    have h₀ : (z.1.boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))) = 0 :=
      congrArg BoundedlyFiniteMeasure.toMeasure (dite_eq_right hz)
    have h₁ : ((Measure.vaddPair x z).1.boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))) = 0 :=
      congrArg BoundedlyFiniteMeasure.toMeasure (dite_eq_right hx)
    have h : incl (retract (Measure.vaddPair x z)) = incl (act x (retract z)) := by
      rw [incl_act]
      refine Prod.ext ?_ rfl
      change ((Measure.vaddPair x z).1.boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))) =
        (z.1.boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))).map (x + ·)
      rw [h₀, h₁, Measure.map_zero]
    rw [← retract_incl (retract (Measure.vaddPair x z)), h, retract_incl]

variable [MeasurableSpace T]

/-- If a set of pairs with a boundedly finite measure is invariant under the shifts, then its
inverse image under the retraction `retract` is in the invariant σ-field of all the pairs. -/
theorem pull {A : Set (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T)}
    (hA : MeasurableSet[MeasurableSpace.jointInvariants act] A) :
    MeasurableSet[Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (retract ⁻¹' A) := by
  obtain ⟨hm, hinv⟩ := Kallenberg.measurableSet_jointInvariants_iff.1 hA
  refine measurableSet_vaddPairInvariants_iff.2 ⟨measurable_retract hm, fun x ↦ ?_⟩
  ext z
  rw [Set.mem_preimage, Set.mem_preimage, retract_vaddPair, Set.mem_preimage, ← Set.mem_preimage, hinv x]

/-- The invariant σ-field of the shifts of the pairs with a boundedly finite measure is the trace of
the invariant σ-field of all the pairs. -/
theorem trace : MeasurableSpace.jointInvariants (act (d := d) (T := T)) =
    (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap incl := by
  ext A
  rw [MeasurableSpace.measurableSet_comap]
  constructor
  · intro hA
    refine ⟨retract ⁻¹' A, pull hA, ?_⟩
    ext y
    rw [Set.mem_preimage, Set.mem_preimage, retract_incl]
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨hm, hinv⟩ := measurableSet_vaddPairInvariants_iff.1 hB
    refine Kallenberg.measurableSet_jointInvariants_iff.2 ⟨measurable_incl hm, fun x ↦ ?_⟩
    ext y
    rw [Set.mem_preimage, Set.mem_preimage, incl_act, ← Set.mem_preimage, hinv x, Set.mem_preimage]

/-- The shifts of the pairs of a boundedly finite measure and a mark form a measurable flow. -/
theorem flow [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] : IsMeasurableFlow (act (d := d) (T := T)) where
  add s t := by
    funext y
    have h : incl (act (s + t) y) = incl (act s (act t y)) := by rw [incl_act, incl_act, incl_act, vaddPair_add]
    rw [Function.comp_apply, ← retract_incl (act (s + t) y), h, retract_incl]
  measurable_uncurry := measurable_retract.comp (measurable_vaddPair_boundedlyFinite.comp measurable_swap)

end Action

end PairFlow

end Kallenberg.Internal.PalmMeasures
