/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.DiffusionModulusCondition
public import Kallenberg.Internal.StochasticEquations.LocalTimeComparison
public import Kallenberg.Internal.StochasticEquations.LipschitzDriftUniqueness
public import Kallenberg.Internal.StochasticEquations.NonvanishingDiffusionUniqueness
public import Kallenberg.Internal.StochasticEquations.StrictComparison

/-! # Pathwise uniqueness and comparison in dimension one

[kallenberg2021], 33.3, 33.5, 33.6. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u v

open ContinuousMap

namespace Kallenberg

/-! ### 33.3, 33.5 and 33.6: pathwise uniqueness and comparison in dimension one -/

section Comparison

/-- Check of `HasDivergentModulus`: it holds if `σ` is Hölder continuous of order `1/2`, for
instance for `σ(x) = √|x|`, and for Lipschitz functions. -/
theorem hasDivergentModulus_of_abs_sub_le {σ : ℝ → ℝ} {K : ℝ} (hσ : ∀ x y, |x - y| ≤ 1 → |σ x - σ y| ≤ K * √|x - y|) :
    HasDivergentModulus σ := by
  exact Kallenberg.Internal.StochasticEquations.hasDivergentModulus_of_abs_sub_le hσ

/-- [kallenberg2021], Theorem 33.3 (Skorohod, Yamada and Watanabe), first case: let `σ` satisfy the
condition (9) on its modulus of continuity, and let `b` be Lipschitz continuous. Then pathwise
uniqueness holds for the equation `(σ, b)` and every initial law. The book also assumes that `σ` and
`b` are bounded, which is not needed here. The measurability of `σ` follows from (9). -/
theorem pathwiseUniqueness_of_lipschitzWith {σ b : ℝ → ℝ} (hσ : HasDivergentModulus σ) {K : ℝ≥0} (hb : LipschitzWith K b)
    (μ : Measure (Fin 1 → ℝ)) : PathwiseUniqueness (scalarDiffusion σ) (scalarDrift b) μ := by
  exact Kallenberg.Internal.StochasticEquations.pathwiseUniqueness_of_lipschitzWith hσ hb μ

/-- [kallenberg2021], Theorem 33.3 (Skorohod, Yamada and Watanabe), second case: let `σ` and `b` be
bounded and measurable, let `σ` satisfy the condition (9) on its modulus of continuity, and
`σ(x) ≠ 0` for every `x`. Then pathwise uniqueness holds for the equation `(σ, b)` and every initial
law. The measurability of `σ` follows from (9). The book also assumes that `σ` is bounded; it is not
needed. -/
theorem pathwiseUniqueness_of_ne_zero {σ b : ℝ → ℝ} (hσ : HasDivergentModulus σ) (hb : Measurable b)
    (hbdd : ∃ K : ℝ, ∀ x, |b x| ≤ K) (hσ0 : ∀ x, σ x ≠ 0) (μ : Measure (Fin 1 → ℝ)) :
    PathwiseUniqueness (scalarDiffusion σ) (scalarDrift b) μ := by
  exact Kallenberg.Internal.StochasticEquations.pathwiseUniqueness_of_ne_zero hσ hb hbdd hσ0 μ

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))} {σ b₁ b₂ : ℝ → ℝ} {X₁ X₂ : Ω → C(ℝ≥0, Fin 1 → ℝ)}

/-- [kallenberg2021], Theorem 33.5 (weak comparison; Skorohod, Yamada): let `X₁` and `X₂` solve the
equations `(σ, b₁)` and `(σ, b₂)` for the same filtration and the same Brownian motion, where `σ`
satisfies the condition (9) and `b₁` or `b₂` is Lipschitz continuous. If `b₁ ≥ b₂`, and `X₁ ≥ X₂`
almost surely at time `0`, then almost surely `X₁ ≥ X₂` at all times. -/
theorem ae_forall_le_of_drift_le (hσ : HasDivergentModulus σ) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (hLip : (∃ K, LipschitzWith K b₁) ∨ ∃ K, LipschitzWith K b₂) (hX₁ : IsSDESolution (scalarDiffusion σ) (scalarDrift b₁) 𝓕 P B X₁)
    (hX₂ : IsSDESolution (scalarDiffusion σ) (scalarDrift b₂) 𝓕 P B X₂) (hb : ∀ x, b₂ x ≤ b₁ x)
    (h0 : ∀ᵐ ω ∂P, X₂ ω 0 0 ≤ X₁ ω 0 0) : ∀ᵐ ω ∂P, ∀ t, X₂ ω t 0 ≤ X₁ ω t 0 := by
  exact Kallenberg.Internal.StochasticEquations.ae_forall_le_of_drift_le hσ hb₁ hb₂ hLip hX₁ hX₂ hb h0

/-- [kallenberg2021], Theorem 33.6 (strict comparison): let `X₁` and `X₂` solve the equations
`(σ, b₁)` and `(σ, b₂)` for the same filtration and the same Brownian motion, where `σ` is Lipschitz
continuous, and `b₁` and `b₂` are continuous. If `b₁(x) > b₂(x)` for every `x`, and `X₁ ≥ X₂` almost
surely at time `0`, then almost surely `X₁ > X₂` at all times `t > 0`. The initial values may be
equal. -/
theorem ae_forall_lt_of_drift_lt {K : ℝ≥0} (hσ : LipschitzWith K σ) (hb₁ : Continuous b₁) (hb₂ : Continuous b₂)
    (hX₁ : IsSDESolution (scalarDiffusion σ) (scalarDrift b₁) 𝓕 P B X₁)
    (hX₂ : IsSDESolution (scalarDiffusion σ) (scalarDrift b₂) 𝓕 P B X₂) (hb : ∀ x, b₂ x < b₁ x)
    (h0 : ∀ᵐ ω ∂P, X₂ ω 0 0 ≤ X₁ ω 0 0) : ∀ᵐ ω ∂P, ∀ t, 0 < t → X₂ ω t 0 < X₁ ω t 0 := by
  exact Kallenberg.Internal.StochasticEquations.ae_forall_lt_of_drift_lt hσ hb₁ hb₂ hX₁ hX₂ hb h0

end Comparison

end Kallenberg

