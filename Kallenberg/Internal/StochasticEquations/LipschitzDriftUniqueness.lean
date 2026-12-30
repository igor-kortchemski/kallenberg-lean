/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.LocalTimeComparison

/-! # Pathwise uniqueness for a Lipschitz drift

Used for the statements of `Kallenberg.StochasticEquations.PathwiseComparison`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.StochasticEquations

/-- Two continuous paths in `C(ℝ≥0, Fin 1 → ℝ)` with the same value of the coordinate `0` at every
time are equal. -/
theorem eq_of_forall_apply_zero_eq {x y : C(ℝ≥0, Fin 1 → ℝ)} (h : ∀ t, x t 0 = y t 0) : x = y := by
  refine ContinuousMap.ext fun t ↦ ?_
  funext i
  rw [Subsingleton.elim i 0]
  exact h t

/-- [kallenberg2021], Theorem 33.3 (Skorohod, Yamada and Watanabe), first case: let `σ` satisfy the
condition (9) on its modulus of continuity, and let `b` be Lipschitz continuous. Then pathwise
uniqueness holds for the equation `(σ, b)` and every initial law. The book also assumes that `σ` and
`b` are bounded, which is not needed here. The measurability of `σ` follows from (9). -/
theorem pathwiseUniqueness_of_lipschitzWith {σ b : ℝ → ℝ} (hσ : HasDivergentModulus σ) {K : ℝ≥0} (hb : LipschitzWith K b)
    (μ : Measure (Fin 1 → ℝ)) : PathwiseUniqueness (scalarDiffusion σ) (scalarDrift b) μ := by
  intro Ω m P 𝓕 B X Y hP hX hY h0 _
  have measurableSpaceΩ : MeasurableSpace Ω := m
  have probabilityMeasureP : IsProbabilityMeasure P := hP
  have hb_meas : Measurable b := hb.continuous.measurable
  have hYX : ∀ᵐ ω ∂P, ∀ t, Y ω t 0 ≤ X ω t 0 :=
    ae_forall_le_of_drift_le (σ := σ) (b₁ := b) (b₂ := b) (X₁ := X) (X₂ := Y)
      hσ hb_meas hb_meas (Or.inl ⟨K, hb⟩) hX hY (fun x ↦ le_refl _)
      (by filter_upwards [h0] with ω hω; exact le_of_eq (congrFun hω 0).symm)
  have hXY : ∀ᵐ ω ∂P, ∀ t, X ω t 0 ≤ Y ω t 0 :=
    ae_forall_le_of_drift_le (σ := σ) (b₁ := b) (b₂ := b) (X₁ := Y) (X₂ := X)
      hσ hb_meas hb_meas (Or.inl ⟨K, hb⟩) hY hX (fun x ↦ le_refl _)
      (by filter_upwards [h0] with ω hω; exact le_of_eq (congrFun hω 0))
  filter_upwards [hYX, hXY] with ω hYX hXY
  exact eq_of_forall_apply_zero_eq fun t ↦ le_antisymm (hXY t) (hYX t)

end Kallenberg.Internal.StochasticEquations
