/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.Internal.PalmMeasures.StationaryLatticeCycles
-- `import all` for the private declarations of this module that are used here
import all Kallenberg.Internal.PalmMeasures.StationaryLatticeCycles
public import Mathlib.MeasureTheory.Group.AddCircle

/-! # Auxiliary results: Periodic lattice on the Euclidean line

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmShiftCouplings`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-- The point of the Euclidean line with coordinate `u`. -/
private noncomputable def linePoint (u : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ u)

private lemma linePoint_apply (u : ℝ) : linePoint u 0 = u := rfl

private lemma measurable_linePoint : Measurable linePoint :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun _ ↦ continuous_id)).measurable

private lemma linePoint_add (x : EuclideanSpace ℝ (Fin 1)) (u : ℝ) :
    x + linePoint u = linePoint (x 0 + u) := by
  ext i
  rw [Subsingleton.elim i 0]
  rfl

/-- The unit lattice of the Euclidean line shifted by `u`. -/
private noncomputable def lineLattice (u : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (latticeMeasure u).map linePoint

private lemma measurable_lineLattice : Measurable lineLattice :=
  (Measure.measurable_map _ measurable_linePoint).comp measurable_latticeMeasure

private lemma lineLattice_isBoundedlyFinite (u : ℝ) : (lineLattice u).IsBoundedlyFinite := by
  rw [Measure.isBoundedlyFinite_iff_measurable]
  intro B hB hBd
  rw [lineLattice, Measure.map_apply measurable_linePoint hB]
  refine (latticeMeasure_isBoundedlyFinite u).measure_lt_top_of_isBounded ?_
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hBd
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨R, fun r hr ↦ ?_⟩
  have h := hR hr
  rw [mem_closedBall_zero_iff] at h ⊢
  exact (PiLp.norm_apply_le (linePoint r) 0).trans h

private lemma lineLattice_restrict_unitCube {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    (lineLattice u).restrict (Kallenberg.euclideanCube 1) = Measure.dirac (linePoint u) := by
  have hcube : MeasurableSet (Kallenberg.euclideanCube (d := 1) (1 : ℝ)) :=
    Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
  have hpre : linePoint ⁻¹' Kallenberg.euclideanCube 1 = Ico (0 : ℝ) 1 := by
    ext r
    exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩
  rw [lineLattice, Measure.restrict_map measurable_linePoint hcube, hpre,
    latticeMeasure_restrict_Ico_eq_dirac u hu.1 hu.2, Measure.map_dirac' measurable_linePoint]

private lemma lineLattice_map_add (x : EuclideanSpace ℝ (Fin 1)) (u : ℝ) :
    (lineLattice u).map (fun y ↦ x + y) = lineLattice (u + x 0) := by
  have hcomp : (fun y ↦ x + y) ∘ linePoint = linePoint ∘ fun r : ℝ ↦ x 0 + r :=
    funext fun r ↦ linePoint_add x r
  rw [lineLattice, Measure.map_map (measurable_const_add x) measurable_linePoint, hcomp,
    ← Measure.map_map measurable_linePoint (measurable_const_add (x 0)), latticeMeasure_map_add,
    lineLattice]

/-- The Euclidean line acts on the circle by translations. -/
@[instance_reducible]
private noncomputable def circleAction : AddAction (EuclideanSpace ℝ (Fin 1)) UnitAddCircle where
  vadd x t := ((x 0 : ℝ) : UnitAddCircle) + t
  zero_vadd t := by
    change (((0 : EuclideanSpace ℝ (Fin 1)) 0 : ℝ) : UnitAddCircle) + t = t
    simp
  add_vadd x y t := by
    change (((x + y) 0 : ℝ) : UnitAddCircle) + t = (x 0 : UnitAddCircle) + ((y 0 : UnitAddCircle) + t)
    rw [PiLp.add_apply, AddCircle.coe_add, add_assoc]

private lemma measurableVAdd₂_circleAction :
    @MeasurableVAdd₂ (EuclideanSpace ℝ (Fin 1)) UnitAddCircle circleAction.toVAdd _ _ := by
  let := circleAction
  refine ⟨?_⟩
  change Measurable fun p : EuclideanSpace ℝ (Fin 1) × UnitAddCircle ↦
    ((p.1 0 : ℝ) : UnitAddCircle) + p.2
  exact ((AddCircle.measurable_mk' (a := 1)).comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable.comp measurable_fst)).add
    measurable_snd

/-- Every class of the circle has at most one representative in `[0, 1)`, so its fiber is null. -/
private lemma measure_circle_fiber (t : UnitAddCircle) :
    (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1) {u : ℝ | (u : UnitAddCircle) = t} = 0 := by
  have hm : MeasurableSet {u : ℝ | (u : UnitAddCircle) = t} :=
    (AddCircle.measurable_mk' (a := 1)) (measurableSet_singleton t)
  rw [Measure.restrict_apply hm]
  refine Set.Subsingleton.measure_zero ?_ _
  rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
  refine (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) ?_ ?_).1
    (Eq.trans ha (Eq.symm hb))
  · rwa [zero_add]
  · rwa [zero_add]

/-- Unless `2u` is an integer, no point of the lattice through `u` moves the class of `u` to `0`. -/
private lemma ae_lineLattice_add_ne {u : ℝ} (hu : u ∉ range fun k : ℤ ↦ (k : ℝ) / 2) :
    ∀ᵐ x ∂lineLattice u, ((x 0 : ℝ) : UnitAddCircle) + (u : UnitAddCircle) ≠ ((0 : ℝ) : UnitAddCircle) := by
  have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) |
      ((x 0 : ℝ) : UnitAddCircle) + (u : UnitAddCircle) ≠ ((0 : ℝ) : UnitAddCircle)} := by
    have hf : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦
        ((x 0 : ℝ) : UnitAddCircle) + (u : UnitAddCircle) :=
      ((AddCircle.measurable_mk' (a := 1)).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable).add_const _
    exact (hf (measurableSet_singleton _)).compl
  rw [lineLattice, ae_map_iff measurable_linePoint.aemeasurable hset, latticeMeasure,
    Measure.ae_sum_iff]
  intro j
  rw [ae_dirac_eq]
  change ((((j : ℝ) + u : ℝ) : UnitAddCircle)) + (u : UnitAddCircle) ≠ ((0 : ℝ) : UnitAddCircle)
  intro h
  rw [← AddCircle.coe_add, AddCircle.coe_zero, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  refine hu ⟨n - j, ?_⟩
  rw [zsmul_eq_mul, mul_one] at hn
  push_cast
  linarith

/-- The unit lattice of the Euclidean line through `u`, together with the class of `u` in a standard
Borel space on which the line acts: here the circle `ℝ/ℤ`, with the action by translations. The pair
`(ξ u, η u)` has period `1` in `u`, and the shift by `x` replaces `u` by `u + x`. For `u` in
`[0, 1)` the only point of `ξ u` in the unit cube is `e u`, the point with coordinate `u`. Under the
uniform distribution on `[0, 1)`, the mark `η` has no atom, and almost surely no point `x` of `ξ u`
satisfies `x + η u = η 0`. -/
theorem CircleOrbit.orbit :
    ∃ (T : Type) (_ : MeasurableSpace T) (_ : StandardBorelSpace T) (_ : AddAction (EuclideanSpace ℝ (Fin 1)) T)
      (_ : MeasurableVAdd₂ (EuclideanSpace ℝ (Fin 1)) T) (ξ : ℝ → Measure (EuclideanSpace ℝ (Fin 1))) (η : ℝ → T)
      (e : ℝ → EuclideanSpace ℝ (Fin 1)),
      Measurable ξ ∧ Measurable η ∧ (∀ u, (ξ u).IsBoundedlyFinite) ∧
      (∀ u ∈ Set.Ico (0 : ℝ) 1, (ξ u).restrict (Kallenberg.euclideanCube 1) = Measure.dirac (e u)) ∧
      (∀ u, (ξ (u + 1), η (u + 1)) = (ξ u, η u)) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 1)) (u : ℝ), Measure.vaddPair x (ξ u, η u) = (ξ (u + x 0), η (u + x 0))) ∧
      (∀ u, e u 0 = u) ∧ (∀ t, (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1) {u | η u = t} = 0) ∧
      ∀ᵐ u ∂(volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1), ∀ᵐ x ∂ξ u, x +ᵥ η u ≠ η 0 := by
  refine ⟨UnitAddCircle, inferInstance, inferInstance, circleAction, measurableVAdd₂_circleAction, lineLattice,
    fun u ↦ (u : UnitAddCircle), linePoint, measurable_lineLattice, AddCircle.measurable_mk' (a := 1), lineLattice_isBoundedlyFinite,
    fun u hu ↦ lineLattice_restrict_unitCube hu, fun u ↦ ?_, fun x u ↦ ?_, linePoint_apply, measure_circle_fiber, ?_⟩
  · refine Prod.ext ?_ (AddCircle.coe_add_period 1 u)
    change (latticeMeasure (u + 1)).map linePoint = (latticeMeasure u).map linePoint
    rw [latticeMeasure_add_one]
  · refine Prod.ext (lineLattice_map_add x u) ?_
    change ((x 0 : ℝ) : UnitAddCircle) + (u : UnitAddCircle) = ((u + x 0 : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_add, add_comm]
  · filter_upwards [(countable_range fun k : ℤ ↦ (k : ℝ) / 2).ae_notMem
      ((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1))] with u hu
    exact ae_lineLattice_add_ne hu

end Kallenberg.Internal.PalmMeasures
