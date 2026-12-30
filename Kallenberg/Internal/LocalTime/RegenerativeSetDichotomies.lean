/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LocalTime.InitialIntervalDichotomy
public import Kallenberg.Internal.LocalTime.OccupationDichotomy
public import Kallenberg.Internal.LocalTime.ReturnTimeDichotomy

/-! # Auxiliary results: Three dichotomies for a regenerative set

The three dichotomies are proved in `InitialIntervalDichotomy`, `ReturnTimeDichotomy` and
`OccupationDichotomy`. This file puts them together, for the statement of
`Kallenberg.LocalTime.FiveTypes`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Lemma 29.8, for an abstract regenerative set `Ξ`. In each part exactly one of
the two alternatives holds. (i) Almost surely `Ξ` is nowhere dense, or almost surely the closure of
the interior of `Ξ` is the closure of `Ξ`. (ii) Almost surely all points of `Ξ` are isolated, or
almost surely none is. (iii) Almost surely `Ξ` has Lebesgue measure `0`, or almost surely the
support of Lebesgue measure on `Ξ` is the closure of `Ξ`. -/
theorem xor_isNowhereDense_and_isolated_and_lebesgueNNReal_of_isRegenerativeSet (h𝓕 : 𝓕.IsCompleteFor P) {Ξ : Ω → Set ℝ≥0}
    {R : Measure (ℝ≥0 → WithTop ℝ≥0)} (hΞ : IsRegenerativeSet Ξ 𝓕 R P) :
    Xor (∀ᵐ ω ∂P, IsNowhereDense (Ξ ω)) (∀ᵐ ω ∂P, closure (interior (Ξ ω)) = closure (Ξ ω)) ∧
      Xor (∀ᵐ ω ∂P, ∀ t ∈ Ξ ω, ¬ AccPt t (𝓟 (Ξ ω))) (∀ᵐ ω ∂P, Preperfect (Ξ ω)) ∧
      Xor (∀ᵐ ω ∂P, lebesgueNNReal (Ξ ω) = 0) (∀ᵐ ω ∂P, (lebesgueNNReal.restrict (Ξ ω)).support = closure (Ξ ω)) :=
  ⟨xor_ae_isNowhereDense_ae_closure_interior_eq h𝓕 hΞ, xor_ae_not_accPt_ae_preperfect h𝓕 hΞ, xor_ae_lebesgueNNReal_eq_zero_ae_support_eq_closure h𝓕 hΞ⟩

end Kallenberg.Internal.LocalTime
