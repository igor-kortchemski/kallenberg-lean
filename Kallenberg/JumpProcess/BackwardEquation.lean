/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.OptionalJumpDefinitions
public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Internal.PureJump.OptionalRates
public import Kallenberg.Internal.PureJump.BackwardDerivative
public import Kallenberg.Internal.PureJump.InvariantRates
public import Kallenberg.Internal.PureJump.BoundedRates

/-! # The backward equation, invariant laws and bounded generators

[kallenberg2021], 13.9, 13.10, 17.2.

The state space is an arbitrary measurable space, and the first jump is optional, in the sense of
`ProbabilityTheory.HasOptionalRateKernel`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-! ### Optional rate kernels and the backward equation -/

/-- On a standard Borel space, the library's canonical-path rate-kernel notion supplies the optional
realizations required by `HasOptionalRateKernel`. -/
theorem hasOptionalRateKernel_of_hasRateKernel {S : Type v} [MeasurableSpace S]
    [StandardBorelSpace S] {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}
    (hα : HasRateKernel μ α) : HasOptionalRateKernel.{v, v} μ α := by
  exact Internal.PureJump.hasOptionalRateKernel_of_hasRateKernel hα

/-- [kallenberg2021], Theorem 13.9. For a bounded measurable real function, the transition semigroup
satisfies the Kolmogorov backward equation at every nonnegative time, with a right derivative at
zero, and its derivative is continuous. The state space is only measurable. -/
theorem hasDerivWithinAt_semigroup_of_hasOptionalRateKernel {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hα : HasOptionalRateKernel.{u, v} μ α)
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C) (x : S) :
    (∀ t : ℝ≥0, HasDerivWithinAt (fun s : ℝ ↦ ∫ z, f z ∂μ s.toNNReal x)
        (∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂α x) (Set.Ici 0) t) ∧
      Continuous fun t : ℝ≥0 ↦ ∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂α x := by
  exact Internal.PureJump.hasDerivWithinAt_semigroup_of_hasOptionalRateKernel hα hf hbdd x

/-- [kallenberg2021], Proposition 13.10. For a probability law with integrable total jump rate,
invariance under the continuous-time semigroup is equivalent to invariance of the rate-weighted law
under the normalized rate kernel `α.jumpKernel`, which is the Dirac kernel where the rate is zero.
The weighted law is finite but need not be a probability and may be zero. No embedded chain is
constructed: on an arbitrary measurable space the hypothesis does not give one. -/
theorem invariant_iff_invariant_jumpKernel_of_hasOptionalRateKernel
    {S : Type v} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}
    (hα : HasOptionalRateKernel.{u, v} μ α) (ν : Measure S) [IsProbabilityMeasure ν]
    (hc : ∫⁻ x, α x Set.univ ∂ν < ∞) :
    (∀ t, (μ t).Invariant ν) ↔
      α.jumpKernel.Invariant (ν.withDensity fun x ↦ α x Set.univ) := by
  exact Internal.PureJump.invariant_iff_invariant_jumpKernel_of_hasOptionalRateKernel hα ν hc

/-! ### Bounded jump generators -/

/-- [kallenberg2021], Proposition 17.2. A bounded rate kernel defines a bounded generator on bounded
measurable functions, and its operator-norm exponential is the transition semigroup. The bound may
be zero. -/
theorem transitionOp_eq_exp_of_hasOptionalRateKernel {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hα : HasOptionalRateKernel.{u, v} μ α)
    {c : ℝ≥0} (hc : ∀ x, α x Set.univ ≤ c) :
    ∃ A : boundedMeasurable S →L[ℝ] boundedMeasurable S,
      (∀ f x, (A f).1 x = α.jumpGenerator (fun y ↦ f.1 y) x) ∧
      ∀ (t : ℝ≥0) (f : boundedMeasurable S) (x : S),
        (expSemigroup A t f).1 x = (μ t).transitionOp (fun y ↦ f.1 y) x := by
  exact Internal.PureJump.transitionOp_eq_exp_of_hasOptionalRateKernel hα hc

/-- [kallenberg2021], Proposition 17.2, explicitly as convergence of the exponential series. For
each bounded measurable function and time, the finite sums of iterated jump generators converge
uniformly in the state to the transition operator. -/
theorem tendstoUniformly_sum_jumpGenerator_of_hasOptionalRateKernel
    {S : Type v} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}
    (hα : HasOptionalRateKernel.{u, v} μ α) {c : ℝ≥0} (hc : ∀ x, α x Set.univ ≤ c)
    {f : S → ℝ} (hf : Measurable f) (hfb : ∃ C, ∀ x, |f x| ≤ C) (t : ℝ≥0) :
    TendstoUniformly
      (fun (N : ℕ) x ↦ ∑ n ∈ Finset.range N,
        (t : ℝ) ^ n / n.factorial * (α.jumpGenerator^[n] f) x)
      ((μ t).transitionOp f) atTop := by
  exact Internal.PureJump.tendstoUniformly_sum_jumpGenerator_of_hasOptionalRateKernel hα hc hf hfb t

end Kallenberg
