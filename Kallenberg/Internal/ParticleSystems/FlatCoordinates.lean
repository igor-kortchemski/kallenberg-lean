/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsScattering
public import Kallenberg.Internal.ParticleSystems.ProjectionSpace
public import Kallenberg.Internal.ParticleSystems.FlatShifts
-- `import all` for the private `isometry_coordinates`, `isometry_projection`, `projection_nearestPoint`
import all Kallenberg.Internal.ParticleSystems.FlatShifts
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry

/-! # Auxiliary results: Closed image, boundedness and properness

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.FlatGeometry`. -/

@[expose] public section

open AffineSubspace Submodule

namespace Kallenberg.Internal.ParticleSystems

section FlatCoordinatesHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}

/-- The range of the coordinates map is the set of pairs of a symmetric idempotent of trace `k`
and a vector killed by it. -/
private theorem range_coordinates_eq :
    Set.range (Flat.coordinates (E := E) (k := k)) =
      {q : (E →L[ℝ] E) × E | q.1 ∘L q.1 = q.1 ∧ (q.1 : E →ₗ[ℝ] E).IsSymmetric ∧
        LinearMap.trace ℝ E (q.1 : E →ₗ[ℝ] E) = k ∧ q.1 q.2 = 0} := by
  ext q
  constructor
  · rintro ⟨a, rfl⟩
    have hmem : (Flat.coordinates a).1 ∈
        Set.range (Submodule.Grassmannian.projection (E := E) (k := k)) :=
      ⟨a.direction, rfl⟩
    rw [ProjectionSpace.range_projection] at hmem
    exact ⟨hmem.1, hmem.2.1, hmem.2.2, projection_nearestPoint (a := a)⟩
  · rintro ⟨hcomp, hsym, htrace, hzero⟩
    have hq : q.1 ∈ Set.range (Submodule.Grassmannian.projection (E := E) (k := k)) := by
      rw [ProjectionSpace.range_projection]
      exact ⟨hcomp, hsym, htrace⟩
    obtain ⟨V, hV⟩ := hq
    refine ⟨q.2 +ᵥ FlatShifts.origin V, ?_⟩
    apply Prod.ext
    · have hdir : (q.2 +ᵥ FlatShifts.origin V).direction = V := by
        rw [((vadd_flat_spec (E := E) (k := k)).1 q.2 (FlatShifts.origin V)).1]
        exact (FlatShifts.origin_spec V).1
      simp only [Flat.coordinates, hdir]
      exact hV
    · have hnp : (q.2 +ᵥ FlatShifts.origin V).nearestPoint = q.2 := by
        rw [((vadd_flat_spec (E := E) (k := k)).1 q.2 (FlatShifts.origin V)).2]
        rw [(FlatShifts.origin_spec V).1, (FlatShifts.origin_spec V).2]
        have hz : V.projection q.2 = 0 := by
          rw [hV]
          exact hzero
        simp [hz]
      exact hnp

end FlatCoordinatesHelpers

namespace FlatCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}

/-- A set of flats is bounded if and only if the points nearest to `0` on its flats are bounded. -/
theorem bounded_iff {A : Set (Flat E k)} :
    Bornology.IsBounded A ↔ ∃ R : ℝ, ∀ a ∈ A, ‖a.nearestPoint‖ ≤ R := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · simp [Bornology.isBounded_empty]
  · constructor
    · intro hA
      obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall c).mp hA
      refine ⟨r + ‖c.nearestPoint‖, fun a ha => ?_⟩
      have hdist : dist a c ≤ r := by
        have := hr ha
        rwa [Metric.mem_closedBall] at this
      have hcoord : dist (Flat.coordinates a) (Flat.coordinates c) ≤ r := by
        rw [isometry_coordinates.dist_eq]
        exact hdist
      rw [Prod.dist_eq] at hcoord
      have hmax : dist a.nearestPoint c.nearestPoint ≤ r :=
        (le_max_right _ _).trans hcoord
      calc ‖a.nearestPoint‖ = dist a.nearestPoint 0 := by rw [dist_zero_right]
        _ ≤ dist a.nearestPoint c.nearestPoint + dist c.nearestPoint 0 := dist_triangle _ _ _
        _ ≤ r + ‖c.nearestPoint‖ := by
          rw [dist_zero_right]
          exact add_le_add_left hmax _
    · rintro ⟨R, hR⟩
      refine (Metric.isBounded_iff_subset_closedBall c).mpr
        ⟨max 2 (R + ‖c.nearestPoint‖), fun a ha => ?_⟩
      rw [Metric.mem_closedBall]
      change dist (Flat.coordinates a) (Flat.coordinates c) ≤ max 2 (R + ‖c.nearestPoint‖)
      rw [Prod.dist_eq]
      apply max_le
      · have hnorm : ‖a.direction.projection - c.direction.projection‖ ≤ 2 := by
          calc ‖a.direction.projection - c.direction.projection‖
              ≤ ‖a.direction.projection‖ + ‖c.direction.projection‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add
                (Submodule.starProjection_norm_le a.1.direction)
                (Submodule.starProjection_norm_le c.1.direction)
            _ = 2 := by norm_num
        rw [dist_eq_norm]
        exact hnorm.trans (le_max_left _ _)
      · have hnorm : dist a.nearestPoint c.nearestPoint ≤ R + ‖c.nearestPoint‖ := by
          calc dist a.nearestPoint c.nearestPoint
              = ‖a.nearestPoint - c.nearestPoint‖ := dist_eq_norm _ _
            _ ≤ ‖a.nearestPoint‖ + ‖c.nearestPoint‖ := norm_sub_le _ _
            _ ≤ R + ‖c.nearestPoint‖ := add_le_add_left (hR a ha) _
        exact hnorm.trans (le_max_right _ _)

/-- Preimages of bounded sets of flats under a shift `x ↦ x +ᵥ a` are bounded. -/
theorem bounded_preimage (x : E) {A : Set (Flat E k)}
    (hA : Bornology.IsBounded A) :
    Bornology.IsBounded ((x +ᵥ ·) ⁻¹' A) := by
  rw [bounded_iff] at hA ⊢
  obtain ⟨R, hR⟩ := hA
  refine ⟨R + 2 * ‖x‖, fun a ha => ?_⟩
  have hxa : x +ᵥ a ∈ A := ha
  have hP : ‖(x +ᵥ a).nearestPoint‖ ≤ R := hR (x +ᵥ a) hxa
  have hnp : (x +ᵥ a).nearestPoint = a.nearestPoint + (x - a.direction.projection x) :=
    ((vadd_flat_spec (E := E) (k := k)).1 x a).2
  have hPx_norm : ‖a.direction.projection x‖ ≤ ‖x‖ := by
    calc ‖a.direction.projection x‖
        ≤ ‖a.direction.projection‖ * ‖x‖ := (a.direction.projection).le_opNorm x
      _ ≤ 1 * ‖x‖ := by
        gcongr
        exact Submodule.starProjection_norm_le a.1.direction
      _ = ‖x‖ := one_mul _
  have hdiff_norm : ‖x - a.direction.projection x‖ ≤ 2 * ‖x‖ := by
    calc ‖x - a.direction.projection x‖
        ≤ ‖x‖ + ‖a.direction.projection x‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + ‖x‖ := add_le_add_right hPx_norm _
      _ = 2 * ‖x‖ := by ring
  have h_eq : a.nearestPoint = (x +ᵥ a).nearestPoint - (x - a.direction.projection x) := by
    rw [hnp]
    abel
  calc ‖a.nearestPoint‖
      = ‖(x +ᵥ a).nearestPoint - (x - a.direction.projection x)‖ := by rw [h_eq]
    _ ≤ ‖(x +ᵥ a).nearestPoint‖ + ‖x - a.direction.projection x‖ := norm_sub_le _ _
    _ ≤ R + 2 * ‖x‖ := add_le_add hP hdiff_norm

end FlatCoordinates

section FlatTargets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}

/-- The coordinates of the `k`-flats are the pairs `(p, r)` of an orthogonal projection `p` of rank
`k` and of a vector `r` with `p r = 0`. They form a closed set. So the space of flats could also
have been defined as this set of pairs. -/
theorem range_coordinates_eq_and_isClosed :
    Set.range (Flat.coordinates (E := E) (k := k)) =
        {q | q.1 ∘L q.1 = q.1 ∧ (q.1 : E →ₗ[ℝ] E).IsSymmetric ∧ LinearMap.trace ℝ E (q.1 : E →ₗ[ℝ] E) = k ∧ q.1 q.2 = 0} ∧
      IsClosed (Set.range (Flat.coordinates (E := E) (k := k))) := by
  refine ⟨range_coordinates_eq (E := E) (k := k), ?_⟩
  rw [range_coordinates_eq (E := E) (k := k)]
  have : CompactSpace (Submodule.Grassmannian E k) := compactSpace_grassmannian
  have hS : IsClosed (Set.range (Submodule.Grassmannian.projection (E := E) (k := k))) :=
    (isCompact_range isometry_projection.continuous).isClosed
  have h1 : IsClosed {q : (E →L[ℝ] E) × E |
      q.1 ∈ Set.range (Submodule.Grassmannian.projection (E := E) (k := k))} :=
    hS.preimage continuous_fst
  have h2 : IsClosed {q : (E →L[ℝ] E) × E | q.1 q.2 = 0} :=
    isClosed_eq (Continuous.clm_apply continuous_fst continuous_snd) continuous_const
  have hset : {q : (E →L[ℝ] E) × E | q.1 ∘L q.1 = q.1 ∧ (q.1 : E →ₗ[ℝ] E).IsSymmetric ∧
        LinearMap.trace ℝ E (q.1 : E →ₗ[ℝ] E) = k ∧ q.1 q.2 = 0} =
      {q : (E →L[ℝ] E) × E |
        q.1 ∈ Set.range (Submodule.Grassmannian.projection (E := E) (k := k))} ∩
      {q : (E →L[ℝ] E) × E | q.1 q.2 = 0} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [ProjectionSpace.range_projection]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩,
      fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
  rw [hset]
  exact h1.inter h2

/-- In the setting before Theorem 30.17 of [kallenberg2021], a set of flats is bounded if and only
if all its flats meet a common closed ball centered at `0`. Consequently, a random measure on `F_k`
that is almost surely finite on bounded sets gives almost surely finite mass to the flats meeting
any given bounded set. -/
theorem isBounded_flat_iff {A : Set (Flat E k)} :
    Bornology.IsBounded A ↔ ∃ r : ℝ, ∀ a ∈ A, ((a.toAffineSubspace : Set E) ∩ Metric.closedBall 0 r).Nonempty := by
  rw [FlatCoordinates.bounded_iff]
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨R, fun a ha => ?_⟩
    have : Nonempty a.1 := a.2.1.to_subtype
    have hmem : a.nearestPoint ∈ a.toAffineSubspace :=
      EuclideanGeometry.orthogonalProjection_mem (s := a.1) (p := (0 : E))
    refine ⟨a.nearestPoint, hmem, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hR a ha
  · rintro ⟨r, hr⟩
    refine ⟨r, fun a ha => ?_⟩
    obtain ⟨y, hy_aff, hy_ball⟩ := hr a ha
    have : Nonempty a.1 := a.2.1.to_subtype
    have hy_norm : ‖y‖ ≤ r := by
      have := hy_ball
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    have hdist : dist (0 : E) a.nearestPoint = Metric.infDist (0 : E) (a.1 : Set E) := by
      have := EuclideanGeometry.dist_orthogonalProjection_eq_infDist (s := a.1) (p := (0 : E))
      simpa [Flat.nearestPoint] using this
    calc ‖a.nearestPoint‖ = dist (0 : E) a.nearestPoint := by rw [dist_zero_left]
      _ = Metric.infDist (0 : E) (a.1 : Set E) := hdist
      _ ≤ dist (0 : E) y := Metric.infDist_le_dist_of_mem hy_aff
      _ = ‖y‖ := by rw [dist_zero_left]
      _ ≤ r := hy_norm

/-- The closed bounded sets of flats are compact, and the space of flats is a standard Borel space.
-/
theorem properSpace_and_standardBorelSpace_flat : ProperSpace (Flat E k) ∧ StandardBorelSpace (Flat E k) := by
  have hrange : IsClosed (Set.range (Flat.coordinates (E := E) (k := k))) :=
    (range_coordinates_eq_and_isClosed (E := E) (k := k)).2
  have hclosed : Topology.IsClosedEmbedding (Flat.coordinates (E := E) (k := k)) :=
    ⟨isometry_coordinates.isEmbedding, hrange⟩
  have hproper : ProperSpace (Flat E k) := by
    refine ⟨fun a r => ?_⟩
    have hK : IsCompact (Metric.closedBall (Flat.coordinates a) r) := isCompact_closedBall _ _
    have hpre := hclosed.isCompact_preimage hK
    rwa [isometry_coordinates.preimage_closedBall a r] at hpre
  have : ProperSpace (Flat E k) := hproper
  have : PolishSpace (Flat E k) := inferInstance
  exact ⟨hproper, inferInstance⟩

end FlatTargets

end Kallenberg.Internal.ParticleSystems
