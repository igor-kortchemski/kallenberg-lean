/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsOperators
public import Kallenberg.Internal.ErgodicTheory.HopfMaximalInequalities
public import Kallenberg.Internal.ErgodicTheory.MaximalFunctionSupremumBound

/-! # Operator ergodic and maximal inequalities

[kallenberg2021], 26.3. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### The operator ergodic theorem and the maximum inequalities, 26.2 and 26.3 -/

section Maximal

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S} {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}

/-- [kallenberg2021], Lemma 26.3 (i): for a positive `L¹`-contraction and `f` in `L¹`, one has
`μ(f ; M f > 0) ≥ 0`. -/
theorem setIntegral_maximalAverage_pos_nonneg (hT : IsPositiveLpContraction T) (f : Lp ℝ 1 μ) :
    0 ≤ ∫ s in {s | 0 < maximalAverage T f s}, f s ∂μ := by
  exact Kallenberg.Internal.ErgodicTheory.setIntegral_maximalAverage_pos_nonneg hT f

/-- [kallenberg2021], Lemma 26.3 (iii), for `p = ∞`: for any contraction of `L^∞`, one has
`‖M f‖_∞ ≤ ‖f‖_∞`. The operator on `L^∞` is a datum, since an operator on `L¹` does not determine it
in general. -/
theorem eLpNorm_top_maximalAverage_le {U : Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ} (hU : ∀ f, ‖U f‖ ≤ ‖f‖) (f : Lp ℝ ∞ μ) :
    eLpNorm (fun s ↦ (maximalAverage U f s).abs) ∞ μ ≤ eLpNorm f ∞ μ := by
  exact Kallenberg.Internal.ErgodicTheory.eLpNorm_top_maximalAverage_le hU f

end Maximal

end Kallenberg

