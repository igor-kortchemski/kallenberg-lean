/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsAdditiveFunctional
public import Kallenberg.Internal.LocalTime.RegenerativeSetDichotomies
public import Kallenberg.Internal.LocalTime.RegenerativeSetFiveCases
public import Kallenberg.Internal.LocalTime.RegenerativeVisitClassification

/-! # The five types of regenerative sets

[kallenberg2021], 29.7, 29.8. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### Checks of the definitions: regenerative sets -/

section Regenerative

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-! ### 29.8: local dichotomies -/

section Dichotomies

variable [𝓕.IsRightContinuous]

/-- [kallenberg2021], Lemma 29.8, for the set `Ξ = {t ≥ 0 ; X_t = a}` of a process started at `a`
and regenerative at `a`. In each part exactly one of the two alternatives holds. (i) Almost surely
`Ξ` is nowhere dense, or almost surely the closure of the interior of `Ξ` is the closure of `Ξ`.
(ii) Almost surely all points of `Ξ` are isolated, or almost surely none is. (iii) Almost surely `Ξ`
has Lebesgue measure `0`, or almost surely the support of Lebesgue measure on `Ξ` is the closure of
`Ξ`. -/
theorem xor_isNowhereDense_and_isolated_and_lebesgueNNReal_of_isRegenerativeAt {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S]
    [BorelSpace S] (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} {a : S} {R : Measure (ℝ≥0 → S)} (hX : IsRegenerativeAt X 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, X 0 ω = a) :
    Xor (∀ᵐ ω ∂P, IsNowhereDense {t | X t ω = a}) (∀ᵐ ω ∂P, closure (interior {t | X t ω = a}) = closure {t | X t ω = a}) ∧
      Xor (∀ᵐ ω ∂P, ∀ t ∈ {t | X t ω = a}, ¬ AccPt t (𝓟 {t | X t ω = a})) (∀ᵐ ω ∂P, Preperfect {t | X t ω = a}) ∧
      Xor (∀ᵐ ω ∂P, lebesgueNNReal {t | X t ω = a} = 0)
        (∀ᵐ ω ∂P, (lebesgueNNReal.restrict {t | X t ω = a}).support = closure {t | X t ω = a}) := by
  exact Kallenberg.Internal.LocalTime.xor_isNowhereDense_and_isolated_and_lebesgueNNReal_of_isRegenerativeAt h𝓕 hX h0

/-- [kallenberg2021], Lemma 29.8, for an abstract regenerative set `Ξ`. The three parts are those of
`xor_isNowhereDense_and_isolated_and_lebesgueNNReal_of_isRegenerativeAt`. -/
theorem xor_isNowhereDense_and_isolated_and_lebesgueNNReal_of_isRegenerativeSet (h𝓕 : 𝓕.IsCompleteFor P) {Ξ : Ω → Set ℝ≥0}
    {R : Measure (ℝ≥0 → WithTop ℝ≥0)} (hΞ : IsRegenerativeSet Ξ 𝓕 R P) :
    Xor (∀ᵐ ω ∂P, IsNowhereDense (Ξ ω)) (∀ᵐ ω ∂P, closure (interior (Ξ ω)) = closure (Ξ ω)) ∧
      Xor (∀ᵐ ω ∂P, ∀ t ∈ Ξ ω, ¬ AccPt t (𝓟 (Ξ ω))) (∀ᵐ ω ∂P, Preperfect (Ξ ω)) ∧
      Xor (∀ᵐ ω ∂P, lebesgueNNReal (Ξ ω) = 0) (∀ᵐ ω ∂P, (lebesgueNNReal.restrict (Ξ ω)).support = closure (Ξ ω)) := by
  exact Kallenberg.Internal.LocalTime.xor_isNowhereDense_and_isolated_and_lebesgueNNReal_of_isRegenerativeSet h𝓕 hΞ

/-! ### 29.7: the five types of regenerative sets -/

/-- [kallenberg2021], Theorem 29.7, for the set `Ξ = {t ≥ 0 ; X_t = a}` of a process started at `a`
and regenerative at `a`: exactly one of the five cases of `RegenerativeSetCase` occurs. Each case is
a property of the law of `Ξ`, so the case does not depend on the path. Moreover, the case (iii) is
excluded if `Ξ` is almost surely closed. -/
theorem existsUnique_regenerativeSetCase_of_isRegenerativeAt {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} {a : S} {R : Measure (ℝ≥0 → S)} (hX : IsRegenerativeAt X 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, X 0 ω = a) :
    (∃! i, RegenerativeSetCase (fun ω ↦ {t | X t ω = a}) P i) ∧
      ((∀ᵐ ω ∂P, IsClosed {t | X t ω = a}) → ¬ HasExponentialIntervals (fun ω ↦ {t | X t ω = a}) P) := by
  exact Kallenberg.Internal.LocalTime.existsUnique_regenerativeSetCase_of_isRegenerativeAt h𝓕 hX h0

/-- [kallenberg2021], Theorem 29.7, for an abstract regenerative set `Ξ`: exactly one of the five
cases occurs, and the case (iii) is excluded if `Ξ` is almost surely closed. -/
theorem existsUnique_regenerativeSetCase_of_isRegenerativeSet (h𝓕 : 𝓕.IsCompleteFor P) {Ξ : Ω → Set ℝ≥0}
    {R : Measure (ℝ≥0 → WithTop ℝ≥0)} (hΞ : IsRegenerativeSet Ξ 𝓕 R P) :
    (∃! i, RegenerativeSetCase Ξ P i) ∧ ((∀ᵐ ω ∂P, IsClosed (Ξ ω)) → ¬ HasExponentialIntervals Ξ P) := by
  exact Kallenberg.Internal.LocalTime.existsUnique_regenerativeSetCase_of_isRegenerativeSet h𝓕 hΞ

end Dichotomies

end Regenerative

end Kallenberg

