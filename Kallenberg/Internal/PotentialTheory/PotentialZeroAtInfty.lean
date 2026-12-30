/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-! # The norm of a function vanishing at infinity

The norm of `f ∈ C₀(S, ℝ)` is at most `C` when `|f| ≤ C` pointwise. -/

@[expose] public section

open scoped ZeroAtInfty

namespace Kallenberg.Internal.PotentialTheory

/-- If `C ≥ 0` and `|h x| ≤ C` for every `x`, then `‖h‖ ≤ C`. -/
lemma norm_zeroAtInfty_le {S : Type*} [TopologicalSpace S] (h : C₀(S, ℝ)) {C : ℝ} (hC : 0 ≤ C) (hh : ∀ x, |h x| ≤ C) : ‖h‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).2 hh

end Kallenberg.Internal.PotentialTheory
