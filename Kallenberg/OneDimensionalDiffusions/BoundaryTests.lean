/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.EdgeBehavior
public import Kallenberg.Internal.OneDimensionalDiffusions.LeftTests
public import Kallenberg.Internal.OneDimensionalDiffusions.RightTests

/-! # Accessible and entrance endpoints in terms of the speed measure

[kallenberg2021], 33.12. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

/-! ### Definitions: diffusions in an interval, scale functions -/

namespace Kallenberg

/-! ### 33.12, 33.13: boundary behavior, Feller property -/

section Boundary

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {ν : Measure ℝ}

/-- [kallenberg2021], Theorem 33.12 (Feller), for the right endpoint `b ≤ ∞` of `I`: let `X` be a
regular diffusion in `I` which is a time-changed Brownian motion based on `ν`, and let `u` be an
interior point. (i) `b` is accessible iff `b < ∞` and `∫_u^b (b - y) ν(dy) < ∞`; the integrand is
`0` at `b`, also if `ν {b} = ∞`. (ii) `b` is accessible and reflecting iff `b < ∞` and
`ν (u, b] < ∞`. (iii) `b` is an entrance boundary iff `b = ∞` and `∫_u^∞ y ν(dy) < ∞`; the negative
part of the integrand, if `u < 0`, plays no role. The measure `ν` is `0` on the right of `b`. -/
theorem isAccessiblePoint_right_iff (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν) {b : EReal}
    (hb : IsLUB ((↑) '' I : Set EReal) b) {u : ℝ} (hu : u ∈ interior I) :
    (IsAccessiblePoint I P b ↔ b ≠ ⊤ ∧ ∫⁻ y in Set.Ioi u, ENNReal.ofReal (b.toReal - y) ∂ν < ∞) ∧
      (IsAccessiblePoint I P b ∧ IsReflectingPoint P b ↔ b ≠ ⊤ ∧ ν (Set.Ioi u) < ∞) ∧
      (IsEntranceBoundary I P b ↔ b = ⊤ ∧ ∫⁻ y in Set.Ioi u, ENNReal.ofReal y ∂ν < ∞) := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.isAccessiblePoint_right_iff hP hν hb hu

/-- [kallenberg2021], Theorem 33.12 (Feller), for the left endpoint `a` of an interval `I` carrying
a regular diffusion given by a Brownian time change based on `ν`. Fix `u` in the interior of `I`.
The endpoint is accessible exactly when `a` is finite and `∫_{y < u} (y - a)⁺ ν(dy) < ∞`. It is
accessible and reflecting exactly when `a` is finite and `ν(-∞, u) < ∞`. It is an entrance boundary
exactly when `a = -∞` and `∫_{y < u} (-y)⁺ ν(dy) < ∞`. Reflection by `x ↦ -x` exchanges these tests
with the right-endpoint tests in `isAccessiblePoint_right_iff`. -/
theorem isAccessiblePoint_left_iff (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν) {a : EReal}
    (ha : IsGLB ((↑) '' I : Set EReal) a) {u : ℝ} (hu : u ∈ interior I) :
    (IsAccessiblePoint I P a ↔ a ≠ ⊥ ∧ ∫⁻ y in Set.Iio u, ENNReal.ofReal (y - a.toReal) ∂ν < ∞) ∧
      (IsAccessiblePoint I P a ∧ IsReflectingPoint P a ↔ a ≠ ⊥ ∧ ν (Set.Iio u) < ∞) ∧
      (IsEntranceBoundary I P a ↔ a = ⊥ ∧ ∫⁻ y in Set.Iio u, ENNReal.ofReal (-y) ∂ν < ∞) := by
  exact Kallenberg.Internal.OneDimensionalDiffusions.isAccessiblePoint_left_iff hP hν ha hu

end Boundary

end Kallenberg
