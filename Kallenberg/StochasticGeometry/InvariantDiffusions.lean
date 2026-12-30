/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.AffineTranslation
public import Kallenberg.Internal.StochasticGeometry.BridgeRegression
public import Kallenberg.Internal.StochasticGeometry.CircleEnlargement
public import Kallenberg.Internal.StochasticGeometry.ConvolutionDrift
public import Kallenberg.Internal.StochasticGeometry.ConvolutionJets
public import Kallenberg.Internal.StochasticGeometry.EndpointDrift
public import Kallenberg.Internal.StochasticGeometry.IncrementChecks
public import Kallenberg.Internal.StochasticGeometry.InvariantFrame
public import Kallenberg.Internal.StochasticGeometry.InvariantLaws
public import Kallenberg.Internal.StochasticGeometry.InvariantMetric
public import Kallenberg.Internal.StochasticGeometry.LevyRates
public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.MaximalDiffusions
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.StochasticGeometry.TraceClocks

/-! # Continuous Lévy processes in a Lie group

[kallenberg2021], 35.25. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty

universe u w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Definitions: Lévy processes in a group -/

namespace Kallenberg

/-! ### Checks: Lévy processes in a Lie group -/

section ChecksLieGroup

/-- Check of `IsContinuousLeftLevyProcess` on the circle: if `B` is a real Brownian motion, then
`e^{iB}` is a Lévy process in the circle. -/
theorem isContinuousLeftLevyProcess_circleExp {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ} (hB : IsFiltrationBrownianReal 𝓕 P B) :
    IsContinuousLeftLevyProcess (fun t ω ↦ Circle.exp (B t ω)) 𝓕 P := by
  exact Kallenberg.Internal.StochasticGeometry.isContinuousLeftLevyProcess_circleExp hB

/-- Check of `IsContinuousLeftLevyProcess`: a Lévy process for a filtration is one for every smaller
filtration to which it is adapted, such as the filtration induced by the process. -/
theorem IsContinuousLeftLevyProcess.mono {Ω G : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    {𝓕 𝓖 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → G} (hX : IsContinuousLeftLevyProcess X 𝓕 P) (h : 𝓖 ≤ 𝓕) (h𝓖 : Adapted 𝓖 X) :
    IsContinuousLeftLevyProcess X 𝓖 P := by
  exact Kallenberg.Internal.StochasticGeometry.IsContinuousLeftLevyProcess_mono hX h h𝓖

/-- Check of `HasStationaryLeftIncrements`: for a commutative group written additively it is
`HasStationaryIncrements`. The group in multiplicative notation has the same σ-field. -/
theorem hasStationaryLeftIncrements_ofAdd_iff {Ω G : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [AddCommGroup G] [mG : MeasurableSpace G]
    {X : ℝ≥0 → Ω → G} :
    letI : MeasurableSpace (Multiplicative G) := mG
    HasStationaryLeftIncrements (fun t ω ↦ Multiplicative.ofAdd (X t ω)) P ↔ HasStationaryIncrements X P := by
  exact Kallenberg.Internal.StochasticGeometry.hasStationaryLeftIncrements_ofAdd_iff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- Check of `IsLeftInvariantMetric`: every inner product on the tangent space at the identity is
that of exactly one left-invariant metric. -/
theorem existsUnique_isLeftInvariantMetric [FiniteDimensional ℝ E] [LieGroup I ∞ G] (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ)
    (hs : ∀ u v, b u v = b v u) (hp : ∀ u, u ≠ 0 → 0 < b u u) :
    ∃! ρ : SmoothRiemannianMetric I G, IsLeftInvariantMetric ρ ∧ ρ.inner 1 = b := by
  exact Kallenberg.Internal.StochasticGeometry.existsUnique_isLeftInvariantMetric b hs hp

/-- Check of `IsLeftInvariantVectorField`: these are the invariant fields of Mathlib. -/
theorem isLeftInvariantVectorField_iff [LieGroup I ∞ G] (a : ∀ x : G, TangentSpace I x) :
    IsLeftInvariantVectorField I a ↔ a = mulInvariantVectorField (a 1) := by
  exact Kallenberg.Internal.StochasticGeometry.isLeftInvariantVectorField_iff a

/-- Check of `IsLeftInvariantTensorField`: if the vector field `a` is left-invariant, then so is the
tensor field `a ⊗ a`, that is, `b ↦ b(a, a)`. -/
theorem IsLeftInvariantVectorField.isLeftInvariantTensorField {a : ∀ x : G, TangentSpace I x} (ha : IsLeftInvariantVectorField I a)
    {c : ∀ x : G, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ} (hc : ∀ x b, c x b = b (a x) (a x)) :
    IsLeftInvariantTensorField I c := by
  exact Kallenberg.Internal.StochasticGeometry.IsLeftInvariantVectorField_isLeftInvariantTensorField ha hc

end ChecksLieGroup

/-! ### Lévy processes in Lie groups -/

section Levy

/-- In [kallenberg2021], Theorem 35.25, let `X` be a semimartingale in a Lie group `G`, defined for
all times, with local drift `A` and local diffusion rates `C` for the filtration `𝓕`. Compute the
drift using the Riemannian connection `D` of a left-invariant metric `ρ`. Then `X` has stationary
left increments independent of the past **in the filtration `𝓕`** if and only if there are a smooth
left-invariant vector field `a` and a smooth left-invariant tensor field `c` such that `A = a(X)`
and `C = c(X)` almost surely for almost every time. For a counterexample with independence in the
filtration induced by `X` and rates computed in a larger filtration, see
`Kallenberg.exists_isContinuousLeftLevyProcess_induced_and_not_isLeftInvariantVectorField`. -/
theorem isContinuousLeftLevyProcess_iff_exists_isLeftInvariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [BoundarylessManifold I G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {ρ : SmoothRiemannianMetric I G} (hρ : IsLeftInvariantMetric ρ)
    {D : HessianConnection I G} (hD : D.IsRiemannianConnection ρ) {X : ℝ≥0 → Ω → G} {A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω)}
    (hA : IsLocalDrift D 𝓕 P X A) {C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hC : IsLocalDiffusionRate I 𝓕 P X C) :
    IsContinuousLeftLevyProcess X 𝓕 P ↔ ∃ (a : Cₛ^∞⟮I; E, (TangentSpace I : G → Type _)⟯)
      (c : ∀ x : G, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ), IsLeftInvariantVectorField I a ∧ IsSmoothTensorField I c ∧
        IsLeftInvariantTensorField I c ∧ ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, A t ω = a (X t ω) ∧ C t ω = c (X t ω) := by
  exact Kallenberg.Internal.StochasticGeometry.isContinuousLeftLevyProcess_iff_exists_isLeftInvariant h𝓕 hρ hD hA hC

/-- A counterexample for [kallenberg2021], Theorem 35.25, (i) ⇒ (ii), when independence is measured
in the filtration induced by the process and the local rates are measured in a larger filtration. On
the circle, let `X = e^{iW}` for a real Brownian motion `W`, and enlarge the filtration by `W_1` at
time `0`. Then `X` is a Lévy process for its induced filtration. Its local drift for `t < 1` in the
enlarged filtration is `(W_1 - W_t) / (1 - t)` times the unit vector field. No left-invariant vector
field evaluated at `X_t` agrees with this drift almost surely for almost every time. -/
theorem exists_isContinuousLeftLevyProcess_induced_and_not_isLeftInvariantVectorField :
    ∃ (ρ : SmoothRiemannianMetric (𝓡 1) Circle) (D : HessianConnection (𝓡 1) Circle) (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m)
      (X : ℝ≥0 → Ω → Circle) (hX : ∀ t, Measurable (X t)) (A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace (𝓡 1) (X t ω))
      (C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace (𝓡 1) (X t ω) →L[ℝ] TangentSpace (𝓡 1) (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ),
      IsLeftInvariantMetric ρ ∧ D.IsRiemannianConnection ρ ∧ IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsLocalDrift D 𝓕 P X A ∧
        IsLocalDiffusionRate (𝓡 1) 𝓕 P X C ∧ IsContinuousLeftLevyProcess X (Filtration.induced X hX) P ∧
          ¬ ∃ a : ∀ x : Circle, TangentSpace (𝓡 1) x, IsLeftInvariantVectorField (𝓡 1) a ∧ ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, A t ω = a (X t ω) := by
  exact Kallenberg.Internal.StochasticGeometry.exists_isContinuousLeftLevyProcess_induced_and_not_isLeftInvariantVectorField

end Levy

end Kallenberg
