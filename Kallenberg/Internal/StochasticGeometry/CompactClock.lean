/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.TraceClocks
public import Kallenberg.StochasticGeometry.MaximalDiffusions
public import Kallenberg.StochasticGeometry.BrownianGenerators
public import Kallenberg.Internal.StochasticGeometry.BrownianRestart

/-! # Auxiliary results: Removing the lifetime on compact spaces

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.BrownianTimeChange`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

universe u

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- In the compact-manifold case of the second formula of [kallenberg2021], Theorem 35.22 (iii), an
isotropic martingale with rate process `T` is the time change of a Brownian motion `B` defined for
all times. The equality holds almost surely at all times on a standard extension for the
inverse-clock filtration. -/
theorem IsIsotropicMartingale_exists_isManifoldBrownianMotion_timeChange [CompactSpace S] {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {ρ : SmoothRiemannianMetric I S}
    {D : HessianConnection I S} {M : ℝ≥0 → Ω → S} (hM : IsIsotropicMartingale ρ D 𝓕 P M) {T : ℝ≥0 → Ω → ℝ} (hT : IsRateProcess ρ 𝓕 P M T) :
    ∃ (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate T s)) (Ω' : Type u) (m' : MeasurableSpace Ω') (P' : Measure Ω') (𝓖' : Filtration ℝ≥0 m') (π : Ω' → Ω)
      (B : ℝ≥0 → Ω' → S), IsProbabilityMeasure P' ∧ IsStandardExtensionBy (inverseRateFiltration 𝓕 T hτ) P 𝓖' P' π ∧
        IsManifoldBrownianMotion ρ D 𝓖' P' B ∧ ∀ᵐ ω ∂P', ∀ t : ℝ≥0, M t (π ω) = B (T t (π ω)).toNNReal ω := by
  obtain ⟨hτ, Ω', m', P', 𝓖', π, ζ, B, hP', hExt, hB, hExpl, hEq⟩ :=
    IsIsotropicMartingale_exists_isManifoldBrownianMotionBefore_timeChange h𝓕 hM hT
  have : IsProbabilityMeasure P' := hP'
  have : 𝓖'.IsRightContinuous := hExt.isRightContinuous
  have hζ : ∀ᵐ ω ∂P', ζ ω = ⊤ := IsManifoldExplosionTime.eq_top hExpl
  have hBtop : IsManifoldBrownianMotionBefore ρ D 𝓖' P' (fun _ ↦ ⊤) B := by
    obtain ⟨σ, hσ, hBσ⟩ := hB
    refine ⟨σ, ⟨hσ.isStoppingTime, hσ.mono, ?_, ?_⟩, hBσ⟩
    · filter_upwards [hσ.tendsto, hζ] with ω ht hζω
      rwa [hζω] at ht
    · filter_upwards [hσ.lt, hζ] with ω hlt hζω
      rwa [hζω] at hlt
  have hBmotion : IsManifoldBrownianMotion ρ D 𝓖' P' B :=
    (isManifoldBrownianMotionBefore_top_iff hExt.isCompleteFor ρ D).1 hBtop
  refine ⟨hτ, Ω', m', P', 𝓖', π, B, hP', hExt, hBmotion, ?_⟩
  filter_upwards [hEq] with ω hω t
  exact (hω t).2

end Kallenberg.Internal.StochasticGeometry
