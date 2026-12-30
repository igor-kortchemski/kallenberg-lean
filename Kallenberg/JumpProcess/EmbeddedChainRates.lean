/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.BackwardEquation
public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.Internal.PureJump.EmbeddedRates

/-! # Rates of a pure-jump process given by its embedded chain

[kallenberg2021], 13.3 and 13.10.

The first jump of a pure-jump process need not be optional when the points of the state space are
not separated. The chain and the independent exponential clocks that represent the process give an
almost surely equal process, whose first jump is optional for a larger filtration, with the same
transition kernels. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-- If, from every initial state, the transition semigroup has a pure-jump realization that is
represented, as in [kallenberg2021], Theorem 13.3, by a chain with the jump kernel of `α` and
independent exponential clocks, then `α` is its rate kernel with an optional first jump. The state
space is arbitrary: its points need not be separated. -/
theorem hasOptionalRateKernel_of_forall_isEmbeddedChain {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hμ : Kernel.IsTransitionSemigroup μ) (hfin : α.IsPointwiseFinite)
    (h : ∀ x : S, ∃ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m)
      (X : ℝ≥0 → Ω → S) (Y : ℕ → Ω → S) (γ : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P ∧
      (∀ᵐ ω ∂P, X 0 ω = x ∧ IsPureJumpPath fun t ↦ X t ω) ∧ IsEmbeddedChain X α Y γ P) :
    HasOptionalRateKernel.{u, v} μ α := by
  exact Internal.PureJump.hasOptionalRateKernel_of_forall_isEmbeddedChain hμ hfin h

/-- [kallenberg2021], Proposition 13.10. Let the process with transition semigroup `μ` be related to
its embedded chain as in Theorem 13.3, from every initial state, and let the rate function be
integrable for the probability measure `ν`. Then `ν` is invariant for the process iff the measure
with density the rate function is invariant for the chain. The state space is arbitrary. -/
theorem invariant_iff_invariant_jumpKernel_of_forall_isEmbeddedChain {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hμ : Kernel.IsTransitionSemigroup μ) (hfin : α.IsPointwiseFinite)
    (h : ∀ x : S, ∃ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m)
      (X : ℝ≥0 → Ω → S) (Y : ℕ → Ω → S) (γ : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P ∧
      (∀ᵐ ω ∂P, X 0 ω = x ∧ IsPureJumpPath fun t ↦ X t ω) ∧ IsEmbeddedChain X α Y γ P)
    (ν : Measure S) [IsProbabilityMeasure ν] (hc : ∫⁻ x, α x Set.univ ∂ν < ∞) :
    (∀ t, (μ t).Invariant ν) ↔ α.jumpKernel.Invariant (ν.withDensity fun x ↦ α x Set.univ) := by
  exact invariant_iff_invariant_jumpKernel_of_hasOptionalRateKernel
    (hasOptionalRateKernel_of_forall_isEmbeddedChain hμ hfin h) ν hc

end Kallenberg
