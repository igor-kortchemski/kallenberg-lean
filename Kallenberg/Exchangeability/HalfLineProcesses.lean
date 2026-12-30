/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Internal.Exchangeability.MixedLevyProcesses

/-! # Exchangeable processes on the half-line

[kallenberg2021], 27.9. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg

/-! ### 27.9: exchangeable processes on the half-line -/

section HalfLine

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], Proposition 27.9, Bühlmann's theorem: for a process `X` in `ℝᵈ` on the time
set `ℝ≥0`, the following are equivalent: `X` is exchangeable; `X` is contractable; `X` is a mixed
Lévy process; `X` is conditionally a Lévy process, given some σ-field `𝓘`. The σ-field is on the
given probability space. The book assumes from the start that `X` is continuous in probability with
`X_0 = 0`; here this is part of each of the four conditions. -/
theorem isExchangeableProcess_isMixedLevyProcess_tfae {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ t, Measurable (X t)) :
    List.TFAE [IsExchangeableProcess X P, IsContractableProcess X P, IsMixedLevyProcess X P,
      ∃ 𝓘 : MeasurableSpace Ω, IsConditionallyLevyProcess 𝓘 X P] := by
  exact Kallenberg.Internal.Exchangeability.isExchangeableProcess_isMixedLevyProcess_tfae hX

/-- [kallenberg2021], Proposition 27.9, in the form of the book: `X` is continuous in probability
with `X_0 = 0`, and the first two conditions are on the increments only. -/
theorem hasExchangeableIncrements_isMixedLevyProcess_tfae {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ t, Measurable (X t)) (hXc : IsContinuousInProbability X P) (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) :
    List.TFAE [HasExchangeableIncrements X P, HasContractableIncrements X P, IsMixedLevyProcess X P,
      ∃ 𝓘 : MeasurableSpace Ω, IsConditionallyLevyProcess 𝓘 X P] := by
  exact Kallenberg.Internal.Exchangeability.hasExchangeableIncrements_isMixedLevyProcess_tfae hX hXc hX0

end HalfLine

end Kallenberg

