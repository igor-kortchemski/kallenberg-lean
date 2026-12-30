/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Kallenberg.Internal.ErgodicTheory.VaryingAverageCounterexample

/-! # A counterexample for averages of varying functions

[kallenberg2021], 25.8. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-- [kallenberg2021], Corollary 25.8 (ii): without a bound on `‖f_{m,k}‖_p` for fixed `k` the
averages need not converge, even if all the hypotheses of part (i) are kept and every function
`f_{m,k}` is in `L²`. On `(0, 1)` with Lebesgue measure, take `T` and `ξ` equal to the identity,
`f = 0`, `f_{m,0} = m² 1_{(0, m⁻³)}` for `m ≥ 1`, and `f_{m,k} = 0` if `k ≥ 1` or `m = 0`. These
functions are bounded. Their supremum is at most `x^{-2/3}`, and `f_{m,k} → 0` almost everywhere and
in `L²` as `m, k → ∞`, but the average has norm `√m / n` in `L²`, which is `1` for `m = n²`. Without
the condition that every `f_{m,k}` is in `L²`, the constant first column `x^{-1/2}` would do. For
the statement with this bound see
`Kallenberg.tendsto_eLpNorm_inv_mul_sum_varying_sub_condExp_invariants`. -/
theorem exists_tendsto_eLpNorm_not_tendsto_eLpNorm_average :
    ∃ F : ℕ → ℕ → ℝ → ℝ, (∀ m k, Measurable (F m k)) ∧
      (∀ m k, MemLp (F m k) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) ∧
      (∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1), Tendsto (fun q : ℕ × ℕ ↦ F q.1 q.2 x) (atTop ×ˢ atTop) (𝓝 0)) ∧
      (∫⁻ x in Set.Ioo (0 : ℝ) 1, (⨆ (m : ℕ) (k : ℕ), ‖F m k x‖ₑ)) < ∞ ∧
      Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (F q.1 q.2) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) (atTop ×ˢ atTop) (𝓝 0) ∧
      ¬ Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (fun x ↦ (q.2 : ℝ)⁻¹ * ∑ k ∈ Finset.range q.2, F q.1 k (id^[k] x)) 2
        (volume.restrict (Set.Ioo (0 : ℝ) 1))) (atTop ×ˢ atTop) (𝓝 0) := by
  exact Kallenberg.Internal.ErgodicTheory.exists_tendsto_eLpNorm_not_tendsto_eLpNorm_average

end Kallenberg
