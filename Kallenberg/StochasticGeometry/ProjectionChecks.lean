/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.CircleBrownian
public import Kallenberg.Internal.StochasticGeometry.ExplosionBounds
public import Kallenberg.Internal.StochasticGeometry.FlatBrownian
public import Kallenberg.Internal.StochasticGeometry.FlatIsotropy
public import Kallenberg.Internal.StochasticGeometry.FullProjection
public import Kallenberg.Internal.StochasticGeometry.GlobalIsotropy
public import Kallenberg.Internal.StochasticGeometry.OpenProjection
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Checks on projected processes, lifetimes and isotropic martingales

[kallenberg2021], 35.3. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg

/-! ### Checks: the projection equation, isotropic martingales, Brownian motion -/

section ChecksProjection

/-- Check of `IsManifoldExplosionTime`: in a Euclidean space it is `IsExplosionTime`, the notion
used for stochastic equations. -/
theorem isManifoldExplosionTime_iff_isExplosionTime {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {F : Type*} [NormedAddCommGroup F] [ProperSpace F]
    {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → F} : IsManifoldExplosionTime P ζ X ↔ IsExplosionTime P ζ X := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldExplosionTime_iff_isExplosionTime

/-- Check of `IsManifoldExplosionTime`: there is no explosion in a compact manifold. -/
theorem IsManifoldExplosionTime.eq_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → S} (h : IsManifoldExplosionTime P ζ X) : ∀ᵐ ω ∂P, ζ ω = ⊤ := by
  exact Kallenberg.Internal.StochasticGeometry.IsManifoldExplosionTime_eq_top h

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Check of `IsStratonovichProjectionBefore` in the flat case: the projections of `X` onto the
whole space are the processes `Y = Y_0 + X - X_0`. -/
theorem isStratonovichProjectionBefore_id_iff (h𝓕 : 𝓕.IsCompleteFor P) {n : ℕ} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ i, IsContinuousSemimartingale 𝓕 P fun t ω ↦ X t ω i) :
    IsStratonovichProjectionBefore 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) id 𝓕 P (fun _ ↦ ⊤) X Y ↔
      Measurable[𝓕 0] (Y 0) ∧ Indistinguishable P Y fun t ω ↦ Y 0 ω + (X t ω - X 0 ω) := by
  exact Kallenberg.Internal.StochasticGeometry.isStratonovichProjectionBefore_id_iff h𝓕 hX

/-- Check of `IsMaximalProjection` for an open subset `U` of `ℝ^n`: the process `ξ + X - X_0`, until
it leaves `U`, is a maximal projection of `X` onto `U`. So the lifetime of a projection can be
finite. -/
theorem isMaximalProjection_opens (h𝓕 : 𝓕.IsCompleteFor P) {n : ℕ} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hX : ∀ i, IsContinuousSemimartingale 𝓕 P fun t ω ↦ X t ω i) {ξ : Ω → EuclideanSpace ℝ (Fin n)}
    (hξ : Measurable[𝓕 0] ξ) (hξU : ∀ ω, ξ ω ∈ U) {Y : ℝ≥0 → Ω → U} (hY0 : ∀ ω, (Y 0 ω : EuclideanSpace ℝ (Fin n)) = ξ ω)
    (hY : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < firstExitTime (fun t ω ↦ ξ ω + (X t ω - X 0 ω)) U ω →
      (Y t ω : EuclideanSpace ℝ (Fin n)) = ξ ω + (X t ω - X 0 ω)) :
    IsMaximalProjection 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun y : U ↦ (y : EuclideanSpace ℝ (Fin n))) 𝓕 P
      (firstExitTime (fun t ω ↦ ξ ω + (X t ω - X 0 ω)) U) X Y := by
  exact Kallenberg.Internal.StochasticGeometry.isMaximalProjection_opens h𝓕 hX hξ hξU hY0 hY

/-- Check of `IsIsotropicMartingale` in the flat case: in `ℝ^d` these are the isotropic continuous
local martingales of Chapter 19. -/
theorem isIsotropicMartingale_euclideanMetric_iff (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsIsotropicMartingale (euclideanMetric (EuclideanSpace ℝ (Fin d))) (flatConnection (EuclideanSpace ℝ (Fin d))) 𝓕 P M ↔
      ∃ C, IsIsotropicWithRate 𝓕 P M C := by
  exact Kallenberg.Internal.StochasticGeometry.isIsotropicMartingale_euclideanMetric_iff h𝓕

/-- Check of `IsManifoldBrownianMotion` in the flat case: in `ℝ^d` these are the Brownian motions of
Chapter 19, with any initial value measurable for `𝓕 0`. -/
theorem isManifoldBrownianMotion_euclideanMetric_iff (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsManifoldBrownianMotion (euclideanMetric (EuclideanSpace ℝ (Fin d))) (flatConnection (EuclideanSpace ℝ (Fin d))) 𝓕 P B ↔
      Measurable[𝓕 0] (B 0) ∧ IsFiltrationBrownianVec 𝓕 P fun t ω ↦ B t ω - B 0 ω := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldBrownianMotion_euclideanMetric_iff h𝓕

omit [IsProbabilityMeasure P] in
/-- Check of `IsManifoldBrownianMotion` on the circle, with the metric induced by `ℂ`: if `B` is a
real Brownian motion, then `e^{iB}` is a Brownian motion in the circle. -/
theorem isManifoldBrownianMotion_circleExp (h𝓕 : 𝓕.IsCompleteFor P) {ρ : SmoothRiemannianMetric (𝓡 1) Circle}
    (hρ : ∀ x u v, ρ.inner x u v = inner ℝ (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x u) (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x v))
    {D : HessianConnection (𝓡 1) Circle} (hD : D.IsRiemannianConnection ρ) {B : ℝ≥0 → Ω → ℝ} (hB : IsFiltrationBrownianReal 𝓕 P B) :
    IsManifoldBrownianMotion ρ D 𝓕 P fun t ω ↦ Circle.exp (B t ω) := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldBrownianMotion_circleExp h𝓕 hρ hD hB

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S]

/-- Check of `IsIsotropicMartingaleBefore`: for `ζ = ∞` it is `IsIsotropicMartingale`. -/
theorem isIsotropicMartingaleBefore_top_iff (h𝓕 : 𝓕.IsCompleteFor P) (ρ : SmoothRiemannianMetric I S) (D : HessianConnection I S) {M : ℝ≥0 → Ω → S} :
    IsIsotropicMartingaleBefore ρ D 𝓕 P (fun _ ↦ ⊤) M ↔ IsIsotropicMartingale ρ D 𝓕 P M := by
  exact Kallenberg.Internal.StochasticGeometry.isIsotropicMartingaleBefore_top_iff h𝓕 ρ D

/-- Check of `IsManifoldBrownianMotionBefore`: for `ζ = ∞` it is `IsManifoldBrownianMotion`. -/
theorem isManifoldBrownianMotionBefore_top_iff (h𝓕 : 𝓕.IsCompleteFor P) (ρ : SmoothRiemannianMetric I S) (D : HessianConnection I S) {B : ℝ≥0 → Ω → S} :
    IsManifoldBrownianMotionBefore ρ D 𝓕 P (fun _ ↦ ⊤) B ↔ IsManifoldBrownianMotion ρ D 𝓕 P B := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldBrownianMotionBefore_top_iff h𝓕 ρ D

end General

end ChecksProjection

end Kallenberg
