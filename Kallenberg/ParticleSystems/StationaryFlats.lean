/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.FlatGeometry
public import Kallenberg.Internal.ParticleSystems.DensityFlats
public import Kallenberg.Internal.ParticleSystems.DirectionRatios
public import Kallenberg.Internal.ParticleSystems.ParallelValues
public import Kallenberg.Internal.ParticleSystems.SectionRecurrence
public import Kallenberg.Internal.ParticleSystems.SeparateShifts
public import Kallenberg.Internal.ParticleSystems.SpanningFlats
public import Kallenberg.ParticleSystems.MotionLaws

/-! # Random measures on flats that are stationary along flats

[kallenberg2021], 30.17 to 30.19. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

/-! ### Definitions: stationarity under the shifts of a linear subspace -/

namespace Kallenberg

open AffineSubspace Submodule

/-! ### Random measures on the space of flats, 30.17 to 30.19 -/

section FlatProcesses

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d k : ℕ}

/-- [kallenberg2021], Theorem 30.17 (Davidson, Krickeberg, Kallenberg). Let `η` be a stationary
random measure on the space of the `k`-flats of `ℝ^d` whose second moment measure `E η²` is finite
on bounded sets. If the directions of `a` and `b` span `ℝ^d` for `E η²`-almost every pair `(a, b)`
of flats, then outside one null event `θ_x η = η` for every `x ∈ ℝ^d`. It is not needed that
`k < d`, since there is at most one `k`-flat when `k ≥ d`. -/
theorem ae_forall_map_vadd_eq_of_ae_direction_sup_direction_eq_top {η : Ω → Measure (Flat (EuclideanSpace ℝ (Fin d)) k)}
    (hη : IsStationaryAlong (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) η P)
    (hspan : ∀ᵐ p ∂(secondMomentMeasure η P), p.1.direction.toSubmodule ⊔ p.2.direction.toSubmodule = ⊤)
    (hfin : (secondMomentMeasure η P).IsBoundedlyFinite) :
    ∀ᵐ ω ∂P, ∀ x : EuclideanSpace ℝ (Fin d), (η ω).map (x +ᵥ ·) = η ω := by
  exact Kallenberg.Internal.ParticleSystems.ae_forall_map_vadd_eq_of_ae_direction_sup_direction_eq_top hη hspan hfin

variable {u : Submodule ℝ (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Theorem 30.18 (Papangelou, Kallenberg). Let `u` be a linear subspace of `ℝ^d`
with `dim u + k = d + 1`, and let `η` be a `u`-stationary random measure on the space of the
`k`-flats of `ℝ^d`. If almost surely the image of `η` under the map from a flat to its direction is
absolutely continuous with respect to the invariant direction measure `λ_k`, then outside one null
event `θ_x η = η` for every `x ∈ ℝ^d`. The dimension hypothesis forces `k ≥ 1`. It is not needed
that `k < d`, since there is at most one `k`-flat when `k ≥ d`. -/
theorem ae_forall_map_vadd_eq_of_map_direction_absolutelyContinuous (hu : Module.finrank ℝ u + k = d + 1)
    {η : Ω → Measure (Flat (EuclideanSpace ℝ (Fin d)) k)} (hη : IsStationaryAlong u η P)
    (hac : ∀ᵐ ω ∂P, (η ω).map Flat.direction ≪ Grassmannian.uniformMeasure (EuclideanSpace ℝ (Fin d)) k) :
    ∀ᵐ ω ∂P, ∀ x : EuclideanSpace ℝ (Fin d), (η ω).map (x +ᵥ ·) = η ω := by
  exact Kallenberg.Internal.ParticleSystems.ae_forall_map_vadd_eq_of_map_direction_absolutelyContinuous hu hη hac

/-- [kallenberg2021], Lemma 30.19. Let `u` be a linear subspace of `ℝ^d` with `dim u + k = d + 1`,
and let `X` be a `u`-stationary process on the space of the `k`-flats of `ℝ^d`, jointly measurable
in the flat and `ω`. For `λ_k`-almost every direction `t` and every pair of flats `a`, `b` of
direction `t`, one has `X_a = X_b` almost surely. The null event may depend on `a` and `b`. The
values lie in a measurable space where countably many measurable sets separate points, such as `ℝ`
or `[0, ∞]`. It is not needed that `k < d`, since there is at most one `k`-flat when `k ≥ d`. -/
theorem ae_forall_ae_eq_of_isStationaryProcessAlong (hu : Module.finrank ℝ u + k = d + 1) {T : Type*} [MeasurableSpace T]
    [MeasurableSpace.CountablySeparated T] {X : Flat (EuclideanSpace ℝ (Fin d)) k → Ω → T}
    (hX : Measurable fun p : Flat (EuclideanSpace ℝ (Fin d)) k × Ω ↦ X p.1 p.2) (hstat : IsStationaryProcessAlong u X P) :
    ∀ᵐ t ∂(Grassmannian.uniformMeasure (EuclideanSpace ℝ (Fin d)) k), ∀ a b : Flat (EuclideanSpace ℝ (Fin d)) k,
      a.direction = t → b.direction = t → X a =ᵐ[P] X b := by
  exact Kallenberg.Internal.ParticleSystems.ae_forall_ae_eq_of_isStationaryProcessAlong hu hX hstat

end FlatProcesses

end Kallenberg
