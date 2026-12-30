/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.PositiveMeasureGraph
public import Kallenberg.Internal.LocalTime.GraphBasedAdditivityFailure

/-! # An adapted process that is not additive

[kallenberg2021], 29.25. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-- In the definition of a continuous additive functional, a null set that does not depend on `t` is
more than a null set for each `t`. For Brownian motion in `ℝ` there is an adapted process `A` which
is almost surely `0` at all times, under every `P_x`, and which is not a continuous additive
functional. Take an injective Borel map `φ : ℝ → (1, 2)`, and a function `g : ℝ → ℝ` whose graph
meets every compact subset of the plane with positive measure. Let `A_t = 1` if `t = φ(X_0)` and
`X_1 - X_0 = g(X_0)`, and `A_t = 0` otherwise. For `s = 1`, the set of the paths with
`A_t ∘ θ_1 = 1` for some `t` has outer measure `1`. The function `g` is obtained by transfinite
induction, and it is not measurable. -/
theorem exists_indistinguishable_zero_not_isContinuousPathAdditiveFunctional {Q : Kernel ℝ (ContinuousPath ℝ)} (hQ : IsRealBrownianFamily Q) :
    ∃ A : ℝ≥0 → ContinuousPath ℝ → ℝ, Adapted (Filtration.pathRightCont Continuous) A ∧
      (∀ x, Indistinguishable (Q x) A fun _ _ ↦ 0) ∧ ¬ IsContinuousPathAdditiveFunctional Q A := by
  exact Kallenberg.Internal.LocalTime.exists_indistinguishable_zero_not_isContinuousPathAdditiveFunctional hQ

end Kallenberg
