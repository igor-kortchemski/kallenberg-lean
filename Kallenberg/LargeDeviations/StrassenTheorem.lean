/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
public import Kallenberg.Internal.LargeDeviations.StrassenLimitPoints
public import Kallenberg.Internal.LargeDeviations.StrassenProbabilityBounds

/-! # Functional law of the iterated logarithm

[kallenberg2021], 24.18. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InformationTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg

/-! ### 24.18: functional law of the iterated logarithm -/

section Strassen

variable {d : ℕ}

/-- [kallenberg2021], Theorem 24.18, the equivalence of (i) and (ii), for a fixed continuous path
`x` and its rescalings `X^t_s = x_{st} / √(2 t log log t)`: the set of the `X^t` with `t ≥ 3` is
relatively compact, with `K` as set of limit points as `t → ∞`, iff
`limsup_{t → ∞} F(X^t) = sup_K F` for every continuous real function `F` on the path space. The
upper limit is taken in `[-∞, ∞]`. -/
theorem isCompact_closure_and_mapClusterPt_eq_strassenSet_iff_limsup_eq (x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    (IsCompact (closure (iteratedLogScaling x '' Set.Ici 3)) ∧ {y | MapClusterPt y atTop (iteratedLogScaling x)} = strassenSet d) ↔
      ∀ F : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → ℝ, Continuous F →
        limsup (fun t : ℝ≥0 ↦ (F (iteratedLogScaling x t) : EReal)) atTop = ⨆ y ∈ strassenSet d, (F y : EReal) := by
  exact Kallenberg.Internal.LargeDeviations.isCompact_closure_and_mapClusterPt_eq_strassenSet_iff_limsup_eq x

/-- [kallenberg2021], Theorem 24.18 (Strassen): for a Brownian motion `B` in `ℝ^d` with continuous
paths, and `X^t_s = B_{st} / √(2 t log log t)`, outside one null set, (i) the set of the paths `X^t`
with `t ≥ 3` is relatively compact in `C(ℝ₊, ℝ^d)`, and its limit points as `t → ∞` form the set `K`
of the paths of the Cameron–Martin space with `‖ẋ‖₂ ≤ 1`; and (ii) `limsup_{t → ∞} F(X^t) = sup_K F`
for all continuous real functions `F` on the path space together. -/
theorem ae_isCompact_closure_and_limsup_iteratedLogScaling {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hB : IsBrownianVec (fun t ω ↦ B ω t) P) :
    ∀ᵐ ω ∂P,
      (IsCompact (closure (iteratedLogScaling (B ω) '' Set.Ici 3)) ∧
        {y | MapClusterPt y atTop (iteratedLogScaling (B ω))} = strassenSet d) ∧
      ∀ F : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → ℝ, Continuous F →
        limsup (fun t : ℝ≥0 ↦ (F (iteratedLogScaling (B ω) t) : EReal)) atTop = ⨆ y ∈ strassenSet d, (F y : EReal) := by
  exact Kallenberg.Internal.LargeDeviations.ae_isCompact_closure_and_limsup_iteratedLogScaling hB

end Strassen

end Kallenberg

