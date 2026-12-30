/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsMeasureMartingale
public import Kallenberg.Exchangeability.StrongStationarity
public import Kallenberg.Internal.Exchangeability.PredictionMartingaleChecks

/-! # Prediction sequences and measure-valued martingales

[kallenberg2021], 27.6. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type*} [MeasurableSpace S] {𝓕 : Filtration ℕ m}

/-- The terms of a prediction sequence are almost surely probability measures, all together. So for
a prediction sequence the second condition of `IsMeasureMartingale` always holds. The space `S` is
any measurable space. -/
theorem ae_forall_isProbabilityMeasure_of_isPredictionSequence {ξ : ℕ → Ω → S} {π : ℕ → Ω → Measure (ℕ → S)}
    (hπ : IsPredictionSequence 𝓕 ξ π P) : ∀ᵐ ω ∂P, ∀ n, IsProbabilityMeasure (π n ω) := by
  exact Kallenberg.Internal.Exchangeability.ae_forall_isProbabilityMeasure_of_isPredictionSequence hπ

/-- [kallenberg2021], Corollary 27.6: let `ξ` be an infinite, `𝓕`-adapted sequence in a Borel space,
with prediction sequence `π`. Then `ξ` is `𝓕`-exchangeable (i) iff it is `𝓕`-contractable (ii), iff
it is `𝓕`-stationary (iii), iff the measure-valued sequence `π` is an `𝓕`-martingale (iv). A
prediction sequence exists by `Kallenberg.exists_isPredictionSequence`. -/
theorem tfae_isFiltrationExchangeable_isStronglyStationary_isMeasureMartingale [StandardBorelSpace S] {ξ : ℕ → Ω → S}
    (hξ : ∀ k, Measurable[𝓕 (k + 1)] (ξ k)) {π : ℕ → Ω → Measure (ℕ → S)} (hπ : IsPredictionSequence 𝓕 ξ π P) :
    [IsFiltrationExchangeable 𝓕 ξ P, IsFiltrationContractable 𝓕 ξ P, IsStronglyStationary 𝓕 ξ P, IsMeasureMartingale π 𝓕 P].TFAE := by
  exact Kallenberg.Internal.Exchangeability.tfae_isFiltrationExchangeable_isStronglyStationary_isMeasureMartingale hξ hπ

end Kallenberg
