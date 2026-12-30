/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionChecks
public import Kallenberg.Internal.StochasticGeometry.IsotropicProjection
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Brownian projection

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ProjectedCharacteristics`.
-/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Projection

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] {n : ℕ} {φ : S → EuclideanSpace ℝ (Fin n)}
  {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {Y : ℝ≥0 → Ω → S}

/-- [kallenberg2021], Lemma 35.3 (iv): the projection of a Brownian motion in `ℝ^n` is a Brownian
motion in `S` up to its lifetime, for the induced metric and its Riemannian connection. The lifetime
can be finite, for instance for `S = (0, 1)`. -/
theorem IsStratonovichProjectionBefore_isManifoldBrownianMotionBefore [FiniteDimensional ℝ E] (h𝓕 : 𝓕.IsCompleteFor P) {ρ : SmoothRiemannianMetric I S}
    (hφ : IsIsometricEmbedding ρ (euclideanMetric (EuclideanSpace ℝ (Fin n))) φ) {D : HessianConnection I S} (hD : D.IsRiemannianConnection ρ)
    (hX : IsFiltrationBrownianVec 𝓕 P X) (hY : IsStratonovichProjectionBefore I φ 𝓕 P ζ X Y) : IsManifoldBrownianMotionBefore ρ D 𝓕 P ζ Y :=
  -- one announcing sequence serves both the isotropy and the metric covariation
  IsotropicProjection.sameStops h𝓕 hφ hD ((Kallenberg.isIsotropicWithRate_brownian h𝓕).1 n X hX) hY

end Projection

end Kallenberg.Internal.StochasticGeometry
