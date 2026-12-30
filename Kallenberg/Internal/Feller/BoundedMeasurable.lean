/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Feller.DefinitionsSemigroup

/-! # Feller processes: the space of bounded, measurable functions

Shared lemmas on `boundedMeasurable S`, for the proofs of the statements of
`Kallenberg.Internal.Feller`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Kallenberg.Internal.Feller

variable {S : Type*} [MeasurableSpace S]

/-- For `F : boundedMeasurable S` and `x : S`, the absolute value of `F x` is bounded by the norm of
`F`. -/
theorem abs_apply_le_norm (F : boundedMeasurable S) (x : S) : |F.1 x| ≤ ‖F‖ := by
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero F.1 x
  simpa [Real.norm_eq_abs] using h

/-- Package a bounded, measurable function as an element of `boundedMeasurable S`. -/
noncomputable def mkBoundedMeasurable (f : S → ℝ) (hf : Measurable f) (hfb : ∃ C, ∀ x, |f x| ≤ C) :
    boundedMeasurable S :=
  let hbd : BddAbove (Set.range fun x : S ↦ ‖f x‖) := by
    obtain ⟨C, hC⟩ := hfb
    refine ⟨C, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hC x
  ⟨⟨f, memℓp_infty hbd⟩, hf⟩

/-- The values of `mkBoundedMeasurable f` are those of `f`. -/
theorem mkBoundedMeasurable_apply (f : S → ℝ) (hf : Measurable f) (hfb : ∃ C, ∀ x, |f x| ≤ C) (x : S) :
    (mkBoundedMeasurable f hf hfb).1 x = f x := rfl

end Kallenberg.Internal.Feller
