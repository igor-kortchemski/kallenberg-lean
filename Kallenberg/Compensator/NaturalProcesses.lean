/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Internal.Compensator.NaturalProcesses
public import Kallenberg.Internal.Compensator.ConstantMartingales
public import Kallenberg.Internal.Compensator.Doleans

/-! # Natural and predictable increasing processes

[kallenberg2021], 10.10 to 10.12. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace Kallenberg

/-! ### 10.10 to 10.12: natural and predictable processes -/

section Natural

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Lemma 10.10: a natural increasing process is predictable. -/
theorem isStronglyPredictable_of_isNatural (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ} (hA : IsNatural 𝓕 P A) :
    IsStronglyPredictable 𝓕 A := by
  exact Kallenberg.Internal.Compensator.isStronglyPredictable_of_isNatural h𝓕 hA

/-- [kallenberg2021], Lemma 10.11: a right-continuous martingale of integrable variation is
predictable iff it is almost surely constant in time. The variation is taken over `[0, ∞)`. All
paths are right-continuous, since predictability allows no null set. -/
theorem isStronglyPredictable_iff_ae_const (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω)
    (hvar : ∫⁻ ω, eVariationOn (fun t ↦ M t ω) Set.univ ∂P < ∞) :
    IsStronglyPredictable 𝓕 M ↔ ∀ᵐ ω ∂P, ∀ t, M t ω = M 0 ω := by
  exact Kallenberg.Internal.Compensator.isStronglyPredictable_iff_ae_const h𝓕 hM hrc hvar

/-- [kallenberg2021], Lemma 10.11, the direct implication, for a martingale whose paths are only
almost surely right-continuous. -/
theorem ae_const_of_isStronglyPredictable (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω)
    (hvar : ∫⁻ ω, eVariationOn (fun t ↦ M t ω) Set.univ ∂P < ∞) (hpred : IsStronglyPredictable 𝓕 M) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = M 0 ω := by
  exact Kallenberg.Internal.Compensator.ae_const_of_isStronglyPredictable h𝓕 hM hrc hvar hpred

/-- [kallenberg2021], Theorem 10.12: an integrable increasing process is natural iff it is
predictable. -/
theorem isNatural_iff_isStronglyPredictable (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (hint : HasIntegrableLimit P A) :
    IsNatural 𝓕 P A ↔ IsStronglyPredictable 𝓕 A := by
  exact Kallenberg.Internal.Compensator.isNatural_iff_isStronglyPredictable h𝓕 hA hint

end Natural

end Kallenberg

