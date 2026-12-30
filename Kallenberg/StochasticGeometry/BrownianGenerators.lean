/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.Internal.StochasticGeometry.BrownianEquivalence
public import Kallenberg.Internal.StochasticGeometry.BrownianExistence
public import Kallenberg.Internal.StochasticGeometry.DynkinConverse
public import Kallenberg.Internal.StochasticGeometry.RateEquivalence
public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.MaximalDiffusions
public import Kallenberg.StochasticGeometry.MetricRateOperators
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.StochasticGeometry.TraceClocks

/-! # Generators of martingales and of Brownian motion in a manifold

[kallenberg2021], 35.19, 35.23. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty

universe u w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Definitions: Lévy processes in a group -/

namespace Kallenberg

/-! ### Martingales with autonomous diffusion rates, Brownian motion -/

section Characterizations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- In the setting of [kallenberg2021], Corollary 35.23, let `X` be a semimartingale in the
Riemannian manifold `(S, ρ)`, defined for all times, and let `D` be a Hessian connection. The
following are equivalent. (i) `f(X) - ½ ∫_0^· Δf(X_s) ds` is a continuous local martingale for every
smooth `f`. (ii) `X` is a martingale for `D` with `b[X] = ∫_0^· (tr b)(X_s) ds` for every smooth
bilinear form `b`. (iii) `X` is a Brownian motion for `ρ` and `D`, that is, an isotropic martingale
with metric quadratic variation `ρ[X]_t = n t`, where `n` is the model dimension. Its rate is `1` in
positive dimension and is taken to be `0` in dimension zero. (iv) `X` is a diffusion with generator
`½ Δ`. Here `Δ` is the metric trace of the `D`-Hessian. In (iv) the diffusion family has path laws
in `S ∪ {∞}`, allowing explosion from other starting points. The generator is taken on smooth
functions with compact support, see `MeasureTheory.HasSmoothGenerator`. -/
theorem isManifoldBrownianMotion_tfae [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) (ρ : SmoothRiemannianMetric I S) (D : HessianConnection I S)
    {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) :
    [∀ f : C^∞⟮I, S; ℝ⟯, IsContinuousLocalMartingale 𝓕 P fun t ω ↦ f (X t ω) - 1 / 2 * ∫ s in Set.Ioc 0 t, metricLaplacian ρ D f (X s ω) ∂lebesgueNNReal,
      IsConnectionMartingale D 𝓕 P X ∧ ∀ b : SmoothBilinearForm I S,
        IsManifoldCovariation I 𝓕 P X (fun x ↦ b x) fun t ω ↦ ∫ s in Set.Ioc 0 t, metricTrace ρ (X s ω) (b (X s ω)) ∂lebesgueNNReal,
      IsManifoldBrownianMotion ρ D 𝓕 P X,
      ∃ κ : Kernel (OnePoint S) (FellerPath S), IsDiffusionFamily κ ∧ HasSmoothGenerator I κ (fun f x ↦ 1 / 2 * metricLaplacian ρ D f x) ∧
        IsDiffusion κ 𝓕 P fun t ω ↦ (X t ω : OnePoint S)].TFAE := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldBrownianMotion_tfae h𝓕 ρ D hX

/-- For any initial probability law on a Riemannian manifold and any Hessian connection `D`, there
exists a Brownian motion with that initial law on a filtered probability space satisfying the usual
conditions. Its lifetime `ζ` is almost surely positive and is an explosion time for the process.
This lifetime formulation is used for [kallenberg2021], Corollary 35.23 and Theorem 35.24 (ii). -/
theorem exists_isManifoldBrownianMotionBefore [MeasurableSpace S] [BorelSpace S] (ρ : SmoothRiemannianMetric I S) (D : HessianConnection I S) (ν : Measure S)
    [IsProbabilityMeasure ν] :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (ζ : Ω → WithTop ℝ≥0) (B : ℝ≥0 → Ω → S), IsProbabilityMeasure P ∧
      𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ (∀ᵐ ω ∂P, 0 < ζ ω) ∧ IsManifoldBrownianMotionBefore ρ D 𝓕 P ζ B ∧ IsManifoldExplosionTime P ζ B ∧
        P.map (B 0) = ν := by
  exact Kallenberg.Internal.StochasticGeometry.exists_isManifoldBrownianMotionBefore ρ D ν

/-- [kallenberg2021], Theorem 35.19: let `L` be a linear, symmetric and nonnegative map from the
bilinear forms to the smooth functions, linear over the smooth functions. For a semimartingale `X`
in `S`, defined for all times, these are equivalent: (i) `f(X) - ½ ∫_0^· L(∇f)(X_s) ds` is a
continuous local martingale for every smooth `f`; (ii) `X` is a martingale with
`b[X] = ∫_0^· (L b)(X_s) ds` for every bilinear form `b`; (iii) `X` is a diffusion with the
generator `½ L ∇`.

In (iii) the laws `P_x` of the diffusion live on the paths in `S ∪ {∞}`: from other starting points
than those of `X` the diffusion can explode. The generator is taken on the smooth functions with
compact support, see `MeasureTheory.HasSmoothGenerator`. -/
theorem IsRateOperator.isConnectionMartingale_tfae [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) (D : HessianConnection I S)
    {L : SmoothBilinearForm I S →ₗ[ℝ] C^∞⟮I, S; ℝ⟯} (hL : IsRateOperator L) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) :
    [∀ f : C^∞⟮I, S; ℝ⟯, IsContinuousLocalMartingale 𝓕 P fun t ω ↦ f (X t ω) - 1 / 2 * ∫ s in Set.Ioc 0 t, L (D.hessian f) (X s ω) ∂lebesgueNNReal,
      IsConnectionMartingale D 𝓕 P X ∧ ∀ b : SmoothBilinearForm I S,
        IsManifoldCovariation I 𝓕 P X (fun x ↦ b x) fun t ω ↦ ∫ s in Set.Ioc 0 t, L b (X s ω) ∂lebesgueNNReal,
      ∃ κ : Kernel (OnePoint S) (FellerPath S), IsDiffusionFamily κ ∧ HasSmoothGenerator I κ (fun f x ↦ 1 / 2 * L (D.hessian f) x) ∧
        IsDiffusion κ 𝓕 P fun t ω ↦ (X t ω : OnePoint S)].TFAE := by
  exact Kallenberg.Internal.StochasticGeometry.IsRateOperator_isConnectionMartingale_tfae h𝓕 D hL hX

end Characterizations

end Kallenberg
