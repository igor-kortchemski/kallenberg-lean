/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsScattering
public import Kallenberg.Internal.ParticleSystems.FlatCoordinates
public import Kallenberg.Internal.ParticleSystems.FlatShifts
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Separation.Hausdorff

/-! # Auxiliary results: Pointwise distances determine convergence

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.FlatGeometry`. -/

@[expose] public section

open AffineSubspace Submodule Filter
open scoped Topology

namespace Kallenberg.Internal.ParticleSystems

section DistanceTests

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}

/-- The distance from a point to a flat is the norm of the difference between the point and its
orthogonal projection onto the flat. -/
private theorem infDist_eq_norm_sub_projection_sub_nearestPoint (a : Flat E k) (y : E) :
    Metric.infDist y (a.toAffineSubspace : Set E) =
      ‖y - a.direction.projection y - a.nearestPoint‖ := by
  have : Nonempty a.1 := a.2.1.to_subtype
  have hnp_mem : a.nearestPoint ∈ a.toAffineSubspace := by
    exact EuclideanGeometry.orthogonalProjection_mem (s := a.1) (p := (0 : E))
  have hP0 : a.direction.projection a.nearestPoint = 0 := by
    have h := (mem_flat_iff_sub_projection_eq_nearestPoint (a := a) (y := a.nearestPoint)).mp hnp_mem
    exact sub_eq_self.mp h
  have hproj : (EuclideanGeometry.orthogonalProjection a.1 y : E) =
      a.direction.projection y + a.nearestPoint := by
    have h := EuclideanGeometry.orthogonalProjection_apply_mem (s := a.1) (p := y)
      (x := a.nearestPoint) hnp_mem
    rw [h]
    simp only [vadd_eq_add]
    congr 1
    change a.1.direction.starProjection (y - a.nearestPoint) = a.direction.projection y
    rw [map_sub, show a.1.direction.starProjection a.nearestPoint = 0 from hP0, sub_zero]
    rfl
  change Metric.infDist y (a.1 : Set E) = _
  rw [← EuclideanGeometry.dist_orthogonalProjection_eq_infDist (s := a.1) (p := y)]
  change dist y (EuclideanGeometry.orthogonalProjection a.1 y : E) = _
  rw [dist_eq_norm, hproj]
  congr 1
  abel

/-- For fixed `y`, the distance from `y` to a flat is continuous in the flat. -/
private theorem continuous_infDist (y : E) :
    Continuous fun a : Flat E k => Metric.infDist y (a.toAffineSubspace : Set E) := by
  have hcoord : Continuous (Flat.coordinates (E := E) (k := k)) :=
    (MetricSpace.isometry_induced (Flat.coordinates (E := E) (k := k))
      (Flat.coordinates_injective (E := E) (k := k))).continuous
  have hP : Continuous fun a : Flat E k => a.direction.projection :=
    continuous_fst.comp hcoord
  have hr : Continuous fun a : Flat E k => a.nearestPoint :=
    continuous_snd.comp hcoord
  have hPy : Continuous fun a : Flat E k => a.direction.projection y :=
    hP.clm_apply continuous_const
  have h : Continuous fun a : Flat E k => ‖y - a.direction.projection y - a.nearestPoint‖ :=
    ((continuous_const.sub hPy).sub hr).norm
  simpa only [infDist_eq_norm_sub_projection_sub_nearestPoint] using h

/-- The distance from the origin to a flat is the norm of the point of the flat nearest to the
origin. -/
private theorem infDist_zero_eq_norm_nearestPoint (a : Flat E k) :
    Metric.infDist (0 : E) (a.toAffineSubspace : Set E) = ‖a.nearestPoint‖ := by
  rw [infDist_eq_norm_sub_projection_sub_nearestPoint]
  simp

/-- The topology on the flats does not depend on the parametrization: flats converge iff their
distances to each point `y` of the space converge. -/
theorem tendsto_flat_iff_forall_tendsto_infDist {ι : Type*} {l : Filter ι} {a : ι → Flat E k} {b : Flat E k} :
    Tendsto a l (𝓝 b) ↔
      ∀ y : E, Tendsto (fun i ↦ Metric.infDist y ((a i).toAffineSubspace : Set E)) l (𝓝 (Metric.infDist y (b.toAffineSubspace : Set E))) := by
  constructor
  · intro hab y
    exact (continuous_infDist (E := E) (k := k) y).continuousAt.tendsto.comp hab
  · intro h
    set R := ‖b.nearestPoint‖ + 1
    set A : Set (Flat E k) := {a : Flat E k | ‖a.nearestPoint‖ ≤ R}
    have hbounded : Bornology.IsBounded A := by
      rw [FlatCoordinates.bounded_iff]
      exact ⟨R, fun a ha => ha⟩
    have hproper : ProperSpace (Flat E k) :=
      (properSpace_and_standardBorelSpace_flat (E := E) (k := k)).1
    have hKcompact : IsCompact (closure A) :=
      @Bornology.IsBounded.isCompact_closure (Flat E k) A _ hproper hbounded
    have hev : ∀ᶠ i in l, a i ∈ closure A := by
      have h0 : Tendsto (fun i => Metric.infDist (0 : E) ((a i).toAffineSubspace : Set E)) l
          (𝓝 (Metric.infDist (0 : E) (b.toAffineSubspace : Set E))) := h 0
      have h0' : Tendsto (fun i => ‖(a i).nearestPoint‖) l (𝓝 ‖b.nearestPoint‖) := by
        simpa only [infDist_zero_eq_norm_nearestPoint] using h0
      have hmem : ∀ᶠ i in l, ‖(a i).nearestPoint‖ < R := by
        have hball : Set.Iio R ∈ 𝓝 (‖b.nearestPoint‖) :=
          isOpen_Iio.mem_nhds (by simp [R])
        filter_upwards [h0' hball] with i hi
        exact hi
      filter_upwards [hmem] with i hi
      exact subset_closure (le_of_lt hi)
    apply hKcompact.tendsto_nhds_of_unique_mapClusterPt hev
    intro c _hc hcl
    have hdist_eq : ∀ y : E, Metric.infDist y (c.toAffineSubspace : Set E) =
        Metric.infDist y (b.toAffineSubspace : Set E) := by
      intro y
      have hfcont : ContinuousAt (fun a : Flat E k => Metric.infDist y (a.toAffineSubspace : Set E)) c :=
        (continuous_infDist (E := E) (k := k) y).continuousAt
      have hccl : MapClusterPt (Metric.infDist y (c.toAffineSubspace : Set E)) l
          (fun i => Metric.infDist y ((a i).toAffineSubspace : Set E)) :=
        MapClusterPt.continuousAt_comp
          (f := fun a : Flat E k => Metric.infDist y (a.toAffineSubspace : Set E)) hfcont hcl
      have ht : map (fun i => Metric.infDist y ((a i).toAffineSubspace : Set E)) l ≤
          𝓝 (Metric.infDist y (b.toAffineSubspace : Set E)) := h y
      have hcl' : ClusterPt (Metric.infDist y (c.toAffineSubspace : Set E))
          (𝓝 (Metric.infDist y (b.toAffineSubspace : Set E))) :=
        ClusterPt.mono hccl.clusterPt ht
      exact eq_of_nhds_neBot hcl'
    have hcb : c = b := by
      apply Subtype.ext
      apply SetLike.ext
      intro x
      constructor
      · intro hx
        have hx0 : Metric.infDist x (c.toAffineSubspace : Set E) = 0 :=
          Metric.infDist_zero_of_mem hx
        have hxb : Metric.infDist x (b.toAffineSubspace : Set E) = 0 := by
          rw [← hdist_eq x, hx0]
        rw [infDist_eq_norm_sub_projection_sub_nearestPoint] at hxb
        have hnorm : x - b.direction.projection x - b.nearestPoint = 0 := norm_eq_zero.mp hxb
        have hsub : x - b.direction.projection x = b.nearestPoint := sub_eq_zero.mp hnorm
        exact (mem_flat_iff_sub_projection_eq_nearestPoint (a := b) (y := x)).mpr hsub
      · intro hx
        have hx0 : Metric.infDist x (b.toAffineSubspace : Set E) = 0 :=
          Metric.infDist_zero_of_mem hx
        have hxc : Metric.infDist x (c.toAffineSubspace : Set E) = 0 := by
          rw [hdist_eq x, hx0]
        rw [infDist_eq_norm_sub_projection_sub_nearestPoint] at hxc
        have hnorm : x - c.direction.projection x - c.nearestPoint = 0 := norm_eq_zero.mp hxc
        have hsub : x - c.direction.projection x = c.nearestPoint := sub_eq_zero.mp hnorm
        exact (mem_flat_iff_sub_projection_eq_nearestPoint (a := c) (y := x)).mpr hsub
    exact hcb

end DistanceTests

end Kallenberg.Internal.ParticleSystems
