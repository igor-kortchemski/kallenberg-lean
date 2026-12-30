/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.Definitions

/-! # Rate kernels of pure-jump processes whose first jump is optional

[kallenberg2021], 13.9, 13.10, 17.2.

The state space is an arbitrary measurable space. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-- A transition semigroup with, from every initial state, a pure-jump realization whose first jump
is optional and whose holding rate and post-jump law compute `α`. The first jump must be a stopping
time so that the strong Markov argument at that jump is justified; without optionality, an
anticipative realization can satisfy the path and rate formulas while violating the backward
equation. Supplying the optional time directly avoids assuming that the state-space diagonal is
measurable. The realization for each state may use a different sample space in `Type u`.

The rate is computed from the realizations, and on a space whose points are not separated it may
depend on them: this notion implies neither that `α` is unique nor that the holding times are
exponential. -/
def _root_.ProbabilityTheory.HasOptionalRateKernel {S : Type v} [MeasurableSpace S] (μ : ℝ≥0 → Kernel S S)
    (α : Kernel S S) : Prop :=
  Kernel.IsTransitionSemigroup μ ∧ ∀ x : S,
    ∃ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω)
      (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → S) (τ : Ω → WithTop ℝ≥0),
      IsProbabilityMeasure P ∧
      HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P ∧
      (∀ᵐ ω ∂P, X 0 ω = x ∧ IsPureJumpPath (fun t ↦ X t ω) ∧
        τ ω = jumpTime (fun t ↦ X t ω) 1) ∧
      IsStoppingTime 𝓕 τ ∧
      ∀ B, MeasurableSet B →
        α x B = (∫⁻ ω, timeToENNReal (τ ω) ∂P)⁻¹ *
          P {ω | τ ω ≠ ⊤ ∧ X ((τ ω).untopD 0) ω ∈ B}

end Kallenberg
