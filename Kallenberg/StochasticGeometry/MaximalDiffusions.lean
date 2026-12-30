/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.Internal.StochasticGeometry.AtlasKernel
public import Kallenberg.Internal.StochasticGeometry.ChartCoefficients
public import Kallenberg.Internal.StochasticGeometry.ChartTransfer
public import Kallenberg.Internal.StochasticGeometry.CompactDiffusion
public import Kallenberg.Internal.StochasticGeometry.CompactOperator
public import Kallenberg.Internal.StochasticGeometry.CompactRecovery
public import Kallenberg.Internal.StochasticGeometry.EuclideanLaws
public import Kallenberg.Internal.StochasticGeometry.GeneratorEstimate
public import Kallenberg.Internal.StochasticGeometry.KilledContinuity
public import Kallenberg.Internal.StochasticGeometry.KilledTests
public import Kallenberg.Internal.StochasticGeometry.KilledUniqueness
public import Kallenberg.Internal.StochasticGeometry.LifetimeLimit
public import Kallenberg.Internal.StochasticGeometry.MaximalLaw
public import Kallenberg.Internal.StochasticGeometry.MinimalTransition
public import Kallenberg.Internal.StochasticGeometry.PrefixChain
public import Kallenberg.Internal.StochasticGeometry.QuadraticBound
public import Kallenberg.Internal.StochasticGeometry.SmoothDiffusion
public import Kallenberg.Internal.StochasticGeometry.SpectralRoot
public import Kallenberg.Internal.StochasticGeometry.SpliceMartingale
public import Kallenberg.Internal.StochasticGeometry.StoppedUniqueness
public import Kallenberg.Internal.StochasticGeometry.SurvivalWeights
public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.RateProblemLaws

/-! # The maximal diffusion with given smooth rates

[kallenberg2021], 35.18. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty

universe u w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Definitions: Lévy processes in a group -/

namespace Kallenberg

/-! ### Diffusions with autonomous rates -/

section Autonomous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- For the maximal solutions in [kallenberg2021], Corollary 35.18 (ii), let `a` be a smooth vector
field and `c` a smooth field of nonnegative tensors. The local martingale problem (10) with
autonomous rates `a` and `c` has a maximal solution for every initial law, with an almost surely
positive lifetime `ζ`. All maximal solutions, sent to `∞` from `ζ` on, are diffusions in `S ∪ {∞}`
with a common family of laws `P_x`. The generator is `f ↦ ½ ⟨c, ∇f⟩ + df(a)` on smooth functions
with compact support. If the family is almost surely nonexplosive from every starting point in `S`,
then `x ↦ E_x f(X_t)` is continuous for every bounded continuous `f`. For an example where the
transition operators do not preserve the functions that vanish at infinity, see
`Kallenberg.exists_smooth_rates_not_isFellerFamily`. On compact `S` the family is Feller, by
`Kallenberg.exists_isFellerFamily_of_smooth_rates`. A solution for all times need not exist, as
`Kallenberg.exists_smooth_rates_not_isRateProblemLaw` shows. The hypothesis `hcn` implies symmetry
because a nonnegative tensor vanishes on antisymmetric forms. -/
theorem exists_isDiffusionFamily_of_smooth_rates [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hc : IsSmoothTensorField I c) (hcn : ∀ x, ∀ b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ, (∀ u, 0 ≤ b u u) → 0 ≤ c x b) :
    ∃ κ : Kernel (OnePoint S) (FellerPath S), IsDiffusionFamily κ ∧
      HasSmoothGenerator I κ (fun f x ↦ 1 / 2 * c x (D.hessian f x) + mvfderiv I f x (a x)) ∧
        (∀ ν : Measure S, IsProbabilityMeasure ν → ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (ζ : Ω → WithTop ℝ≥0)
          (X : ℝ≥0 → Ω → S), IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsMaximalRateSolution D a c 𝓕 P ζ X ∧ P.map (X 0) = ν) ∧
          (∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P →
            ∀ (ζ : Ω → WithTop ℝ≥0) (X : ℝ≥0 → Ω → S), IsMaximalRateSolution D a c 𝓕 P ζ X → IsDiffusion κ 𝓕 P (killedProcess ζ X)) ∧
            ((∀ x : S, ∀ᵐ y ∂κ x, ∀ t, y.1 t ≠ OnePoint.infty) →
              ∀ (t : ℝ≥0) (f : BoundedContinuousFunction S ℝ), Continuous fun x : S ↦ ∫ y, (y.1 t).elim 0 f ∂κ x) := by
  exact Kallenberg.Internal.StochasticGeometry.exists_isDiffusionFamily_of_smooth_rates D a hc hcn

/-- For the local uniqueness in [kallenberg2021], Corollary 35.18 (ii), take smooth rates with a
nonnegative diffusion tensor. Two maximal solutions with the same initial law, on any two filtered
probability spaces satisfying the usual conditions, have the same law as processes in `S ∪ {∞}`
after being sent to `∞` at their lifetimes. Their lifetimes therefore have the same law. -/
theorem IsMaximalRateSolution.map_killedProcess_eq [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    {D : HessianConnection I S} {a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯} {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hc : IsSmoothTensorField I c) (hcn : ∀ x, ∀ b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ, (∀ u, 0 ≤ b u u) → 0 ≤ c x b) {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → S} (hX : IsMaximalRateSolution D a c 𝓕 P ζ X) {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {𝓕' : Filtration ℝ≥0 m'} [𝓕'.IsRightContinuous] (h𝓕' : 𝓕'.IsCompleteFor P') {ζ' : Ω' → WithTop ℝ≥0}
    {X' : ℝ≥0 → Ω' → S} (hX' : IsMaximalRateSolution D a c 𝓕' P' ζ' X') (h0 : P.map (X 0) = P'.map (X' 0)) :
    P.map (fun ω t ↦ killedProcess ζ X t ω) = P'.map fun ω t ↦ killedProcess ζ' X' t ω := by
  exact Kallenberg.Internal.StochasticGeometry.IsMaximalRateSolution_map_killedProcess_eq hc hcn h𝓕 hX h𝓕' hX' h0

/-- In the compact-manifold case of [kallenberg2021], Corollary 35.18 (ii), the local martingale
problem (10) with smooth autonomous rates `a` and `c`, with `c` symmetric and nonnegative, has a
solution for all times for every initial law, unique in law. The solutions form a conservative
Feller diffusion in `S` with generator `½ ⟨c, ∇f⟩ + df(a)` on smooth functions. -/
theorem exists_isFellerFamily_of_smooth_rates [CompactSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hc : IsSmoothTensorField I c) (hcn : ∀ x, ∀ b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ, (∀ u, 0 ≤ b u u) → 0 ≤ c x b) :
    ∃ (T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) (κ : Kernel (OnePoint S) (FellerPath S)), IsFellerFamily T κ ∧ IsConservativeSemigroup T ∧ IsDiffusionFamily κ ∧
      HasSmoothGenerator I κ (fun f x ↦ 1 / 2 * c x (D.hessian f x) + mvfderiv I f x (a x)) ∧
        (∀ μ : Measure S, IsProbabilityMeasure μ → IsRateProblemWellPosed D a c μ) ∧
          ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P →
            ∀ X : ℝ≥0 → Ω → S, IsRateMartingaleProblemSolution D 𝓕 P X (fun t ω ↦ a (X t ω)) (fun t ω ↦ c (X t ω)) →
              IsDiffusion κ 𝓕 P fun t ω ↦ (X t ω : OnePoint S) := by
  exact Kallenberg.Internal.StochasticGeometry.exists_isFellerFamily_of_smooth_rates D a hc hcn

end Autonomous

end Kallenberg
