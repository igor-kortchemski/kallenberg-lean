/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticIntegrators.Definitions
public import Kallenberg.Internal.StochasticIntegrators.ExchangeablePathRegularity

/-! # Regular versions of exchangeable processes

[kallenberg2021], 27.16. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg

/-! ### 27.16: predictable invariance -/

section PredictableInvariance

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- [kallenberg2021], Theorem 27.16, implicit, for `I = ℝ₊`: an `𝓕`-exchangeable process has a
version with regular paths, which is again `𝓕`-exchangeable. So the regularity assumed in
`exists_isPredictableImage_and_identDistrib` is only the choice of a version. -/
theorem exists_isCadlag_isVersion_of_isFiltrationExchangeableProcess {𝓕 : Filtration ℝ≥0 m} (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsFiltrationExchangeableProcess 𝓕 X P) :
    ∃ Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), (∀ ω, IsCadlag fun t ↦ Z t ω) ∧ IsVersion P X Z ∧
      IsFiltrationExchangeableProcess 𝓕 Z P := by
  exact Kallenberg.Internal.StochasticIntegrators.exists_isCadlag_isVersion_of_isFiltrationExchangeableProcess h𝓕 hX

/-- [kallenberg2021], Theorem 27.16, implicit, for `I = [0, 1]`: an `𝓕`-exchangeable process has a
version with regular paths, which is again `𝓕`-exchangeable. -/
theorem exists_isCadlag_isVersion_of_isFiltrationExchangeableProcess_unitInterval {𝓕 : Filtration I m} (h𝓕 : 𝓕.IsCompleteFor P)
    {X : I → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsFiltrationExchangeableProcess 𝓕 X P) :
    ∃ Z : I → Ω → EuclideanSpace ℝ (Fin d), (∀ ω, IsCadlag fun t ↦ Z t ω) ∧ IsVersion P X Z ∧
      IsFiltrationExchangeableProcess 𝓕 Z P := by
  exact Kallenberg.Internal.StochasticIntegrators.exists_isCadlag_isVersion_of_isFiltrationExchangeableProcess_unitInterval h𝓕 hX

end PredictableInvariance

end Kallenberg

