/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.ConvexAverages

/-! # Definition: the inner radius of a set

[kallenberg2021], A6.5. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

/-! ### Definition: the inner radius -/

/-- [kallenberg2021], before Theorem 25.14, and Lemma A6.5 (ii): the inner radius `r_B` of a set
`B`: the supremum, in `[0, ∞]`, of the radii of the open balls contained in `B`. In a Euclidean
space it is `0` iff `B` has no interior point. -/
noncomputable def Metric.innerRadius {E : Type*} [PseudoMetricSpace E] (B : Set E) : ℝ≥0∞ :=
  ⨆ (x : E) (r : ℝ≥0) (_ : Metric.ball x r ⊆ B), (r : ℝ≥0∞)
