/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PureJump.SemigroupDifferentiability
public import Kallenberg.JumpProcess.Definitions

/-! # Differentiability of pure jump semigroups on any measurable space

[kallenberg2021], 13.9.

`IsPureJumpFamily μ Q` says that `Q x` is the law `P_x`, on the space of paths of pure jump type, of
the homogeneous Markov process with transition semigroup `μ` and initial law `δ_x`. Nothing is
assumed on the measurable space `S`: its points need not be separated, and the jump times need not
be measurable. At `t = 0` the derivative is one-sided. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg

/-! ### 13.9: the derivative of the semigroup -/

/-- [kallenberg2021], Theorem 13.9, the differentiability, on any measurable space: for bounded
measurable `f`, the function `t ↦ T_t f(x)` is continuously differentiable on `[0, ∞)`. The
derivative is `∫ (T_t f(y) - T_t f(x)) ν(dy)`, where the finite measure `ν` depends neither on `f`
nor on `t`, and is unique among those that vanish on some measurable set containing `x`. No
measurability in `x` is asserted for `ν`. For the equation (6), see
`Kallenberg.hasDerivWithinAt_semigroup_of_hasOptionalRateKernel`. -/
theorem existsUnique_isFiniteMeasure_hasDerivWithinAt_semigroup {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) (x : S) :
    ∃! ν : Measure S, IsFiniteMeasure ν ∧ (∃ N, MeasurableSet N ∧ x ∈ N ∧ ν N = 0) ∧
      ∀ f : S → ℝ, Measurable f → (∃ C, ∀ y, |f y| ≤ C) →
        (∀ t : ℝ≥0, HasDerivWithinAt (fun s : ℝ ↦ ∫ z, f z ∂μ s.toNNReal x)
          (∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂ν) (Set.Ici 0) t) ∧
        Continuous fun t : ℝ≥0 ↦ ∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂ν := by
  exact Internal.PureJump.SemigroupDifferentiability.existsUnique_isFiniteMeasure_hasDerivWithinAt_semigroup hQ x

end Kallenberg
