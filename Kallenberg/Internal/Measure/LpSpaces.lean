/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Auxiliary results for `Kallenberg.Measure.Integration` -/

@[expose] public section

namespace MeasureTheory.L2

/-- The real inner product of two elements of `Lp ℝ 2 μ` is the integral of the product of
their representatives. -/
theorem real_inner_eq_integral_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 2 μ) : inner ℝ f g = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  congr 1
  funext x
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

end MeasureTheory.L2
