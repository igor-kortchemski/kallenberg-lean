/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsScattering

/-! # Auxiliary results: Incidence, zero section and translation

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.FlatGeometry`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology Pointwise

namespace Kallenberg.Internal.ParticleSystems

open AffineSubspace Submodule

section FlatChecks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}

/-- The orthogonal projection onto the direction of a flat kills the point of the flat nearest to
`0`. -/
private theorem projection_nearestPoint {a : Flat E k} :
    a.direction.projection a.nearestPoint = 0 := by
  have : Nonempty a.1 := a.2.1.to_subtype
  have hmem : a.nearestPoint ∈ a.1.directionᗮ := by
    have h := EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal a.1 (0 : E)
    have h' : -(0 - a.nearestPoint) ∈ a.1.directionᗮ := a.1.directionᗮ.neg_mem h
    simpa [Flat.nearestPoint] using h'
  change a.1.direction.starProjection a.nearestPoint = 0
  have h2 := hmem
  rw [← Submodule.ker_starProjection a.1.direction] at h2
  exact h2

/-- The point of a flat nearest to `0` lies on the flat. -/
private theorem nearestPoint_mem {a : Flat E k} : a.nearestPoint ∈ a.1 := by
  have : Nonempty a.1 := a.2.1.to_subtype
  exact EuclideanGeometry.orthogonalProjection_mem (s := a.1) (p := (0 : E))

/-- The point `y` is on the flat `a` iff its component orthogonal to the direction is the point of
`a` nearest to `0`. -/
theorem mem_flat_iff_sub_projection_eq_nearestPoint {a : Flat E k} {y : E} :
    y ∈ a.toAffineSubspace ↔ y - a.direction.projection y = a.nearestPoint := by
  constructor
  · intro hy
    have hmem_diff : y - a.nearestPoint ∈ a.1.direction := by
      have h := (AffineSubspace.vsub_right_mem_direction_iff_mem (nearestPoint_mem (a := a)) y).mpr hy
      simpa [Flat.toAffineSubspace] using h
    have hP_diff : a.direction.projection (y - a.nearestPoint) = y - a.nearestPoint := by
      change a.1.direction.starProjection (y - a.nearestPoint) = y - a.nearestPoint
      exact Submodule.starProjection_eq_self_iff.mpr hmem_diff
    have hP0 := projection_nearestPoint (a := a)
    have hy_eq : a.nearestPoint + (y - a.nearestPoint) = y := by abel
    calc y - a.direction.projection y
        = y - a.direction.projection (a.nearestPoint + (y - a.nearestPoint)) := by rw [hy_eq]
      _ = y - (a.direction.projection a.nearestPoint + a.direction.projection (y - a.nearestPoint)) := by rw [map_add]
      _ = y - (0 + (y - a.nearestPoint)) := by rw [hP0, hP_diff]
      _ = a.nearestPoint := by abel
  · intro h
    set P := a.direction.projection with hP
    have hy : P y + a.nearestPoint = y := by
      rw [← h]
      abel
    rw [← hy]
    have hmem : P y ∈ a.1.direction := by
      change a.1.direction.starProjection y ∈ a.1.direction
      exact Submodule.starProjection_apply_mem _ y
    exact AffineSubspace.vadd_mem_of_mem_direction hmem (nearestPoint_mem (a := a))

/-- Shifting a flat preserves its direction. -/
private theorem direction_vadd (x : E) (a : Flat E k) :
    (x +ᵥ a).direction = a.direction :=
  Subtype.ext (AffineSubspace.pointwise_vadd_direction x a.1)

/-- The point nearest to `0` on a translate of a flat is obtained by adding to the point nearest
to `0` on the flat the component of the shift orthogonal to the direction. -/
private theorem nearestPoint_vadd (x : E) (a : Flat E k) :
    (x +ᵥ a).nearestPoint = a.nearestPoint + (x - a.direction.projection x) := by
  have : Nonempty a.1 := a.2.1.to_subtype
  set r := a.nearestPoint with hrdef
  have hr : r ∈ a.1 := EuclideanGeometry.orthogonalProjection_mem (s := a.1) (p := (0 : E))
  have hxr : x + r ∈ (x +ᵥ a).1 := by
    change x + r ∈ x +ᵥ a.1
    exact AffineSubspace.vadd_mem_pointwise_vadd_iff.mpr hr
  have hdir : (x +ᵥ a).direction = a.direction := direction_vadd x a
  have hmem : x + r - (x +ᵥ a).direction.projection (x + r) = (x +ᵥ a).nearestPoint := by
    apply (mem_flat_iff_sub_projection_eq_nearestPoint (a := x +ᵥ a) (y := x + r)).mp
    simpa [Flat.toAffineSubspace] using hxr
  rw [hdir] at hmem
  rw [← hmem]
  have hP0 : a.direction.projection r = 0 := projection_nearestPoint (a := a)
  have hlin : a.direction.projection (x + r) = a.direction.projection x + a.direction.projection r :=
    map_add _ x r
  rw [hlin, hP0, add_zero]
  abel

/-- The projection map on the Grassmannian is an isometry for its induced metric. -/
private theorem isometry_projection :
    Isometry (Grassmannian.projection (E := E) (k := k)) :=
  MetricSpace.isometry_induced
    (Grassmannian.projection (E := E) (k := k))
    (Grassmannian.projection_injective (E := E) (k := k))

/-- The coordinates map on the space of flats is an isometry for its induced metric. -/
private theorem isometry_coordinates :
    Isometry (Flat.coordinates (E := E) (k := k)) :=
  MetricSpace.isometry_induced
    (Flat.coordinates (E := E) (k := k))
    (Flat.coordinates_injective (E := E) (k := k))

/-- The projection map on the Grassmannian is continuous. -/
private theorem continuous_projection :
    Continuous (Grassmannian.projection (E := E) (k := k)) :=
  (isometry_projection (E := E) (k := k)).continuous

namespace FlatShifts

/-- The flat through the origin with direction `V`. -/
def origin (V : Grassmannian E k) : Flat E k :=
  ⟨AffineSubspace.mk' (0 : E) V.1,
    ⟨AffineSubspace.mk'_nonempty (0 : E) V.1,
      by rw [AffineSubspace.direction_mk']; exact V.2⟩⟩

/-- The direction of `origin V` is `V`, and its point nearest to `0` is `0`. -/
theorem origin_spec (V : Grassmannian E k) :
    (origin V).direction = V ∧ (origin V).nearestPoint = 0 := by
  constructor
  · apply Subtype.ext
    exact AffineSubspace.direction_mk' 0 V.1
  · have : Nonempty (origin V).1 := (origin V).2.1.to_subtype
    have hmem : (0 : E) ∈ (origin V).1 := AffineSubspace.self_mem_mk' 0 V.1
    exact (EuclideanGeometry.orthogonalProjection_eq_self_iff (s := (origin V).1) (p := (0 : E))).mpr hmem

/-- The direction map on the space of flats is continuous. -/
theorem continuous_direction : Continuous (Flat.direction (E := E) (k := k)) := by
  rw [← (isometry_projection (E := E) (k := k)).comp_continuous_iff]
  have h : (Grassmannian.projection ∘ Flat.direction) =
      fun a : Flat E k => (Flat.coordinates a).1 := rfl
  rw [h]
  exact continuous_fst.comp (isometry_coordinates (E := E) (k := k)).continuous

/-- The map sending a flat to its point nearest to `0` is continuous. -/
theorem continuous_nearestPoint : Continuous (Flat.nearestPoint (E := E) (k := k)) := by
  have h : Flat.nearestPoint (E := E) (k := k) =
      Prod.snd ∘ Flat.coordinates := rfl
  rw [h]
  exact continuous_snd.comp (isometry_coordinates (E := E) (k := k)).continuous

/-- The map sending a linear subspace to the flat through the origin with that direction is
continuous. -/
theorem continuous_origin : Continuous (origin (E := E) (k := k)) := by
  rw [← (isometry_coordinates (E := E) (k := k)).comp_continuous_iff]
  have hfun : (Flat.coordinates ∘ origin (E := E) (k := k)) =
      fun V : Grassmannian E k => (Grassmannian.projection V, (0 : E)) := by
    funext V
    simp only [Function.comp_apply, Flat.coordinates]
    rw [(origin_spec (E := E) (k := k) V).1, (origin_spec (E := E) (k := k) V).2]
  rw [hfun]
  exact (isometry_projection (E := E) (k := k)).continuous.prodMk continuous_const

/-- A shift fixes a flat iff the shift lies in its direction. -/
theorem fix_iff (x : E) (a : Flat E k) :
    x +ᵥ a = a ↔ x ∈ a.direction.toSubmodule := by
  constructor
  · intro h
    have hnp : (x +ᵥ a).nearestPoint = a.nearestPoint := by rw [h]
    rw [nearestPoint_vadd] at hnp
    have hzero : x - a.direction.projection x = 0 := by
      have h' : a.nearestPoint + (x - a.direction.projection x) = a.nearestPoint + 0 := by
        simpa using hnp
      exact add_left_cancel h'
    have hPx : a.direction.projection x = x := (sub_eq_zero.mp hzero).symm
    change x ∈ a.1.direction
    rw [← Submodule.starProjection_eq_self_iff]
    exact hPx
  · intro hx
    apply Flat.coordinates_injective
    have hx' : x ∈ a.1.direction := hx
    have hPx : a.direction.projection x = x := by
      change a.1.direction.starProjection x = x
      exact Submodule.starProjection_eq_self_iff.mpr hx'
    simp only [Flat.coordinates]
    rw [direction_vadd, nearestPoint_vadd, hPx, sub_self, add_zero]

end FlatShifts

/-- The shift by `x` does not change the direction of a flat, and it adds to the nearest point the
component of `x` orthogonal to the direction. It is continuous in the pair of the shift and the
flat. -/
theorem vadd_flat_spec :
    (∀ (x : E) (a : Flat E k), (x +ᵥ a).direction = a.direction ∧
      (x +ᵥ a).nearestPoint = a.nearestPoint + (x - a.direction.projection x)) ∧
      Continuous fun p : E × Flat E k ↦ p.1 +ᵥ p.2 := by
  constructor
  · intro x a
    exact ⟨direction_vadd x a, nearestPoint_vadd x a⟩
  · rw [← (isometry_coordinates (E := E) (k := k)).comp_continuous_iff]
    have hfun : (Flat.coordinates ∘ fun p : E × Flat E k ↦ p.1 +ᵥ p.2) =
        fun p : E × Flat E k =>
          ((Flat.direction p.2).projection,
            Flat.nearestPoint p.2 + (p.1 - (Flat.direction p.2).projection p.1)) := by
      funext p
      simp only [Function.comp_apply, Flat.coordinates]
      rw [direction_vadd, nearestPoint_vadd]
    rw [hfun]
    apply Continuous.prodMk
    · have h : Continuous fun p : E × Flat E k => (Flat.coordinates p.2).1 :=
        continuous_fst.comp
          ((isometry_coordinates (E := E) (k := k)).continuous.comp continuous_snd)
      simpa [Flat.coordinates] using h
    · have h1 : Continuous fun p : E × Flat E k => Flat.nearestPoint p.2 :=
        (FlatShifts.continuous_nearestPoint (E := E) (k := k)).comp continuous_snd
      have hproj : Continuous fun p : E × Flat E k => (Flat.direction p.2).projection := by
        have h : Continuous fun p : E × Flat E k => (Flat.coordinates p.2).1 :=
          continuous_fst.comp
            ((isometry_coordinates (E := E) (k := k)).continuous.comp continuous_snd)
        simpa [Flat.coordinates] using h
      exact h1.add (continuous_fst.sub (hproj.clm_apply continuous_fst))

/-- The translation action on flats is measurable in the flat variable. -/
private lemma measurable_vadd_flat (x : E) : Measurable fun a : Flat E k => x +ᵥ a :=
  ((vadd_flat_spec (E := E) (k := k)).2.comp
    (continuous_const.prodMk continuous_id)).measurable

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Check of `IsStationaryAlong`: on `ℝ^d` itself, stationarity along the whole space is the
stationarity of `IsStationaryRandomMeasure`. -/
theorem isStationaryAlong_top_iff_isStationaryRandomMeasure {d : ℕ}
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} :
    IsStationaryAlong (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) ξ P ↔
      IsStationaryRandomMeasure ξ P := by
  constructor
  · intro hξ
    exact ⟨hξ.toIsRandomMeasure, fun s =>
      by simpa [MeasureTheory.Measure.translate, add_comm] using
        hξ.identDistrib_vadd s Submodule.mem_top⟩
  · intro hξ
    exact ⟨hξ.toIsRandomMeasure, fun h _ =>
      by simpa [MeasureTheory.Measure.translate, add_comm] using
        hξ.identDistrib_translate h⟩

end FlatChecks

end Kallenberg.Internal.ParticleSystems
