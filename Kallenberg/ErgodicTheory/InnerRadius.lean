/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsInnerRadius
public import Kallenberg.Internal.ErgodicTheory.InnerRadius

/-! # The volume near the boundary of a convex set and its inner radius

[kallenberg2021], A6.5. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

/-! ### The inner radius -/

namespace Kallenberg

/-- Check of `Metric.innerRadius`: in a real normed space other than `{0}`, the inner radius of a
ball is its radius, or `0` if the ball is empty. -/
theorem innerRadius_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] (x : E) (r : ℝ) :
    Metric.innerRadius (Metric.ball x r) = ENNReal.ofReal r := by
  exact Kallenberg.Internal.ErgodicTheory.innerRadius_ball x r

/-! ### A6.5 (ii): the volume near the boundary of a convex set -/

/-- For [kallenberg2021], Lemma A6.5 (ii), let `B` be convex in `ℝ^d` with inner radius
`0 < r_B < ∞`. For every `ε > 0`, `λ^d(∂_ε B) ≤ 2 {(1 + ε / r_B)^d - 1} λ^d B`. Here `λ^d` denotes
Lebesgue outer measure and `∂_ε B` is the closed `ε`-neighborhood of the boundary, which contains
the open `ε`-neighborhood. It is not needed that `B` be bounded, be Borel, or contain a ball of
radius `r_B`. For examples at `r_B = 0` and `r_B = ∞`, see
`exists_convex_not_volume_thickening_frontier_le_of_innerRadius`. -/
theorem volume_cthickening_frontier_le_of_convex_of_innerRadius {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))} (hB : Convex ℝ B)
    (h0 : Metric.innerRadius B ≠ 0) (htop : Metric.innerRadius B ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    volume (Metric.cthickening ε (frontier B)) ≤ 2 * ((1 + ENNReal.ofReal ε / Metric.innerRadius B) ^ d - 1) * volume B := by
  exact Kallenberg.Internal.ErgodicTheory.volume_cthickening_frontier_le_of_convex_of_innerRadius hB h0 htop hε

/-- Counterexamples for the bound in [kallenberg2021], Lemma A6.5 (ii), evaluated in `[0, ∞]`
without the condition `0 < r_B < ∞`. In dimension `1`, for `r_B = 0` take a singleton and for
`r_B = ∞` take a closed half-line. For every `ε > 0`, the open `ε`-neighborhood of the boundary in
each case has length `2 ε`. The right-hand side of the bound is `∞ * 0 = 0` for the singleton and
`0 * ∞ = 0` for the half-line. The closed `ε`-neighborhood also has positive measure in both cases.
-/
theorem exists_convex_not_volume_thickening_frontier_le_of_innerRadius {R : ℝ≥0∞} (hR : R = 0 ∨ R = ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 1)), Convex ℝ B ∧ Metric.innerRadius B = R ∧
      ¬ volume (Metric.thickening ε (frontier B)) ≤ 2 * ((1 + ENNReal.ofReal ε / Metric.innerRadius B) ^ 1 - 1) * volume B := by
  exact Kallenberg.Internal.ErgodicTheory.exists_convex_not_volume_thickening_frontier_le_of_innerRadius hR hε

end Kallenberg
