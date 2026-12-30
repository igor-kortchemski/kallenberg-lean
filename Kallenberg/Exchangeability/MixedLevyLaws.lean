/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Internal.Exchangeability.MixedLevyChecks
public import Kallenberg.Internal.Exchangeability.ConditionalLevyProcesses

/-! # Mixtures and conditional laws of Lévy processes

[kallenberg2021], 27.9. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg

/-! ### Checks of the definitions -/

section LevyChecks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-- Check of `IsMixedLevyProcess`: the parameter space `Λ` of the mixture can be any probability
space, in any universe. -/
theorem isMixedLevyProcess_of_kernel {Λ : Type*} [MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {κ : Kernel Λ (ℝ≥0 → EuclideanSpace ℝ (Fin d))} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hκ : ∀ a, IsLevyProcess (fun (t : ℝ≥0) (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) ↦ x t) (κ a))
    (hXm : AEMeasurable (fun ω t ↦ X t ω) P) (hX : P.map (fun ω t ↦ X t ω) = Q.bind κ) : IsMixedLevyProcess X P := by
  exact Kallenberg.Internal.Exchangeability.isMixedLevyProcess_of_kernel hκ hXm hX

/-- Check of `IsMixedLevyProcess`: the process `t Z`, with a random slope `Z`, is always a mixed
Lévy process, and it is a Lévy process only if `Z` is almost surely constant. -/
theorem isMixedLevyProcess_mul_and_isLevyProcess_iff [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) :
    IsMixedLevyProcess (fun (t : ℝ≥0) ω ↦ (t : ℝ) * Z ω) P ∧
      (IsLevyProcess (fun (t : ℝ≥0) ω ↦ (t : ℝ) * Z ω) P ↔ ∃ c : ℝ, Z =ᵐ[P] fun _ ↦ c) := by
  exact Kallenberg.Internal.Exchangeability.isMixedLevyProcess_mul_and_isLevyProcess_iff hZ

/-- Check of `IsConditionallyLevyProcess`: given the trivial σ-field, it says that `X` is a Lévy
process. -/
theorem isConditionallyLevyProcess_bot_iff [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {X : ℝ≥0 → Ω → E} (hX : ∀ t, Measurable (X t)) :
    IsConditionallyLevyProcess ⊥ X P ↔ IsLevyProcess X P := by
  exact Kallenberg.Internal.Exchangeability.isConditionallyLevyProcess_bot_iff hX

/-- Check of `IsConditionallyLevyProcess` against the words of the book before Proposition 27.9: `X`
is continuous in probability with `X_0 = 0`, and given `𝓘` its increments are conditionally
stationary and independent. -/
theorem isConditionallyLevyProcess_iff_hasCondStationaryIndepIncrements [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ t, Measurable[m] (X t)) {𝓘 : MeasurableSpace Ω} :
    IsConditionallyLevyProcess 𝓘 X P ↔ 𝓘 ≤ m ∧ (∀ᵐ ω ∂P, X 0 ω = 0) ∧ IsContinuousInProbability X P ∧
      HasCondStationaryIndepIncrements 𝓘 X P := by
  exact Kallenberg.Internal.Exchangeability.isConditionallyLevyProcess_iff_hasCondStationaryIndepIncrements hX

end LevyChecks

end Kallenberg

