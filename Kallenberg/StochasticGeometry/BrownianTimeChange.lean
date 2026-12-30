/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.BrownianGenerators
public import Kallenberg.Internal.StochasticGeometry.BrownianRestart
public import Kallenberg.Internal.StochasticGeometry.ClockEndpoint
public import Kallenberg.Internal.StochasticGeometry.CompactClock
public import Kallenberg.Internal.StochasticGeometry.InverseProblem
public import Kallenberg.Internal.StochasticGeometry.RestartExtension
public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.MaximalDiffusions
public import Kallenberg.StochasticGeometry.TraceClocks

/-! # Isotropic martingales as time-changed Brownian motions

[kallenberg2021], 35.22. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty

universe u w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Definitions: Lévy processes in a group -/

namespace Kallenberg

/-! ### Isotropic martingales -/

section Isotropic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- In the time-change representation of [kallenberg2021], Theorem 35.22 (iii), let `M` be an
isotropic martingale with rate process `T`. In positive dimension `n`, the rate process is
`T = n⁻¹ ρ[M]`, and in dimension zero it is `0`. There is a standard extension, as in Theorem 19.4,
of the probability space with the inverse-clock filtration `𝓖 s = 𝓕_{τ_s}`. On the extension, `B` is
a Brownian motion for the extended filtration `𝓖'` up to its lifetime `ζ`. Almost surely, at every
finite time the lifted clock is strictly below `ζ` and `M = B ∘ T` holds on the extension, including
when the clock stops increasing. The Brownian motion is maximal: if `ζ < ∞`, then no compact set
contains its path before `ζ`. For a manifold with no Brownian motion defined for all times see
`Kallenberg.isIsotropicMartingale_const_and_not_isManifoldBrownianMotion`. -/
theorem IsIsotropicMartingale.exists_isManifoldBrownianMotionBefore_timeChange {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {ρ : SmoothRiemannianMetric I S} {D : HessianConnection I S} {M : ℝ≥0 → Ω → S}
    (hM : IsIsotropicMartingale ρ D 𝓕 P M) {T : ℝ≥0 → Ω → ℝ} (hT : IsRateProcess ρ 𝓕 P M T) :
    ∃ (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate T s)) (Ω' : Type u) (m' : MeasurableSpace Ω') (P' : Measure Ω') (𝓖' : Filtration ℝ≥0 m') (π : Ω' → Ω)
      (ζ : Ω' → WithTop ℝ≥0) (B : ℝ≥0 → Ω' → S), IsProbabilityMeasure P' ∧ IsStandardExtensionBy (inverseRateFiltration 𝓕 T hτ) P 𝓖' P' π ∧
        IsManifoldBrownianMotionBefore ρ D 𝓖' P' ζ B ∧ IsManifoldExplosionTime P' ζ B ∧
          ∀ᵐ ω ∂P', ∀ t : ℝ≥0, ((T t (π ω)).toNNReal : WithTop ℝ≥0) < ζ ω ∧ M t (π ω) = B (T t (π ω)).toNNReal ω := by
  exact Kallenberg.Internal.StochasticGeometry.IsIsotropicMartingale_exists_isManifoldBrownianMotionBefore_timeChange h𝓕 hM hT

/-- In the time-change representation of [kallenberg2021], Theorem 35.22 (iii), on a compact
manifold the Brownian motion `B` is defined for all times. It is a Brownian motion for the extended
filtration on a standard extension of the space with the inverse-clock filtration. On that
extension, `M = B ∘ T` holds almost surely at all times. -/
theorem IsIsotropicMartingale.exists_isManifoldBrownianMotion_timeChange [CompactSpace S] {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {ρ : SmoothRiemannianMetric I S}
    {D : HessianConnection I S} {M : ℝ≥0 → Ω → S} (hM : IsIsotropicMartingale ρ D 𝓕 P M) {T : ℝ≥0 → Ω → ℝ} (hT : IsRateProcess ρ 𝓕 P M T) :
    ∃ (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate T s)) (Ω' : Type u) (m' : MeasurableSpace Ω') (P' : Measure Ω') (𝓖' : Filtration ℝ≥0 m') (π : Ω' → Ω)
      (B : ℝ≥0 → Ω' → S), IsProbabilityMeasure P' ∧ IsStandardExtensionBy (inverseRateFiltration 𝓕 T hτ) P 𝓖' P' π ∧
        IsManifoldBrownianMotion ρ D 𝓖' P' B ∧ ∀ᵐ ω ∂P', ∀ t : ℝ≥0, M t (π ω) = B (T t (π ω)).toNNReal ω := by
  exact Kallenberg.Internal.StochasticGeometry.IsIsotropicMartingale_exists_isManifoldBrownianMotion_timeChange h𝓕 hM hT

end Isotropic

end Kallenberg
