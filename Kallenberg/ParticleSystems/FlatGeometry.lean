/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsScattering
public import Kallenberg.Internal.ParticleSystems.CommonShifts
public import Kallenberg.Internal.ParticleSystems.DistanceTests
public import Kallenberg.Internal.ParticleSystems.FlatCoordinates
public import Kallenberg.Internal.ParticleSystems.FlatShifts
public import Kallenberg.Internal.ParticleSystems.GaussianFrames
public import Kallenberg.Internal.ParticleSystems.NormalLines
public import Kallenberg.Internal.ParticleSystems.ProjectionSpace
public import Kallenberg.Internal.ParticleSystems.UniformDirections

/-! # Topology and invariant measures on the spaces of subspaces and of flats

[kallenberg2021], 30.17, 30.18. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

/-! ### Definitions: stationarity under the shifts of a linear subspace -/

namespace Kallenberg

open AffineSubspace Submodule

/-! ### Checks of the definitions: linear subspaces and flats -/

section FlatChecks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}

/-- The space `Φ_k` of the linear subspaces of dimension `k` is compact. -/
theorem compactSpace_grassmannian : CompactSpace (Grassmannian E k) := by
  exact Kallenberg.Internal.ParticleSystems.compactSpace_grassmannian

/-- [kallenberg2021], before Theorem 30.18: for `k ≤ dim E`, there is exactly one probability
measure on `Φ_k` that is invariant under the linear isometries, and it is `uniformMeasure E k`. -/
theorem isProbabilityMeasure_and_forall_map_eq_iff_eq_uniformMeasure [MeasurableSpace E] [BorelSpace E] (hk : k ≤ Module.finrank ℝ E)
    {ν : Measure (Grassmannian E k)} :
    (IsProbabilityMeasure ν ∧ ∀ g : E ≃ₗᵢ[ℝ] E, ν.map (Grassmannian.map g) = ν) ↔ ν = Grassmannian.uniformMeasure E k := by
  exact Kallenberg.Internal.ParticleSystems.isProbabilityMeasure_and_forall_map_eq_iff_eq_uniformMeasure hk

/-- The point `y` is on the flat `a` iff its component orthogonal to the direction is the point of
`a` nearest to `0`. -/
theorem mem_flat_iff_sub_projection_eq_nearestPoint {a : Flat E k} {y : E} :
    y ∈ a.toAffineSubspace ↔ y - a.direction.projection y = a.nearestPoint := by
  exact Kallenberg.Internal.ParticleSystems.mem_flat_iff_sub_projection_eq_nearestPoint

/-- The coordinates of the `k`-flats are the pairs `(p, r)` of an orthogonal projection `p` of rank
`k` and of a vector `r` with `p r = 0`. They form a closed set. So the space of flats could also
have been defined as this set of pairs. -/
theorem range_coordinates_eq_and_isClosed :
    Set.range (Flat.coordinates (E := E) (k := k)) =
        {q | q.1 ∘L q.1 = q.1 ∧ (q.1 : E →ₗ[ℝ] E).IsSymmetric ∧ LinearMap.trace ℝ E (q.1 : E →ₗ[ℝ] E) = k ∧ q.1 q.2 = 0} ∧
      IsClosed (Set.range (Flat.coordinates (E := E) (k := k))) := by
  exact Kallenberg.Internal.ParticleSystems.range_coordinates_eq_and_isClosed

/-- The topology on the flats does not depend on the parametrization: flats converge iff their
distances to each point `y` of the space converge. -/
theorem tendsto_flat_iff_forall_tendsto_infDist {ι : Type*} {l : Filter ι} {a : ι → Flat E k} {b : Flat E k} :
    Tendsto a l (𝓝 b) ↔
      ∀ y : E, Tendsto (fun i ↦ Metric.infDist y ((a i).toAffineSubspace : Set E)) l (𝓝 (Metric.infDist y (b.toAffineSubspace : Set E))) := by
  exact Kallenberg.Internal.ParticleSystems.tendsto_flat_iff_forall_tendsto_infDist

/-- In the setting before Theorem 30.17 of [kallenberg2021], a set of flats is bounded if and only
if all its flats meet a common closed ball centered at `0`. Consequently, a random measure on `F_k`
that is almost surely finite on bounded sets gives almost surely finite mass to the flats meeting
any given bounded set. -/
theorem isBounded_flat_iff {A : Set (Flat E k)} :
    Bornology.IsBounded A ↔ ∃ r : ℝ, ∀ a ∈ A, ((a.toAffineSubspace : Set E) ∩ Metric.closedBall 0 r).Nonempty := by
  exact Kallenberg.Internal.ParticleSystems.isBounded_flat_iff

/-- The closed bounded sets of flats are compact, and the space of flats is a standard Borel space.
-/
theorem properSpace_and_standardBorelSpace_flat : ProperSpace (Flat E k) ∧ StandardBorelSpace (Flat E k) := by
  exact Kallenberg.Internal.ParticleSystems.properSpace_and_standardBorelSpace_flat

/-- The shift by `x` does not change the direction of a flat, and it adds to the nearest point the
component of `x` orthogonal to the direction. It is continuous in the pair of the shift and the
flat. -/
theorem vadd_flat_spec :
    (∀ (x : E) (a : Flat E k), (x +ᵥ a).direction = a.direction ∧
      (x +ᵥ a).nearestPoint = a.nearestPoint + (x - a.direction.projection x)) ∧ Continuous fun p : E × Flat E k ↦ p.1 +ᵥ p.2 := by
  exact Kallenberg.Internal.ParticleSystems.vadd_flat_spec

/-- The `1`-flats of the plane are the lines `{y | ⟨n, y⟩ = c}`, for the unit vectors `n` and the
real numbers `c`. -/
theorem exists_flat_one_eq_iff {L : Set (EuclideanSpace ℝ (Fin 2))} :
    (∃ a : Flat (EuclideanSpace ℝ (Fin 2)) 1, (a.toAffineSubspace : Set (EuclideanSpace ℝ (Fin 2))) = L) ↔
      ∃ (n : EuclideanSpace ℝ (Fin 2)) (c : ℝ), ‖n‖ = 1 ∧ L = {y | inner ℝ n y = c} := by
  exact Kallenberg.Internal.ParticleSystems.exists_flat_one_eq_iff

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Check of `IsStationaryAlong`: on `ℝ^d` itself, stationarity along the whole space is the
stationarity of `IsStationaryRandomMeasure`. -/
theorem isStationaryAlong_top_iff_isStationaryRandomMeasure {d : ℕ} {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} :
    IsStationaryAlong (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) ξ P ↔ IsStationaryRandomMeasure ξ P := by
  exact Kallenberg.Internal.ParticleSystems.isStationaryAlong_top_iff_isStationaryRandomMeasure

/-- [kallenberg2021], before Theorem 30.17: for a random measure on the space of flats, invariance
under each shift outside a null event that depends on the shift is the same as invariance under all
shifts outside one null event. Theorems 30.17 and 30.18 are stated in the second form. -/
theorem forall_ae_map_vadd_eq_iff_ae_forall {η : Ω → Measure (Flat E k)} (hη : IsRandomMeasure η P) :
    (∀ x : E, ∀ᵐ ω ∂P, (η ω).map (x +ᵥ ·) = η ω) ↔ ∀ᵐ ω ∂P, ∀ x : E, (η ω).map (x +ᵥ ·) = η ω := by
  exact Kallenberg.Internal.ParticleSystems.forall_ae_map_vadd_eq_iff_ae_forall hη

end FlatChecks

end Kallenberg
