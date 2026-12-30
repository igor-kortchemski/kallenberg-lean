/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsMeasureMartingale
public import Kallenberg.Exchangeability.DefinitionsSequence
public import Kallenberg.Internal.Exchangeability.StrongStationarityCriteria

/-! # Auxiliary results ([kallenberg2021], 27.6: prediction sequences as measure-valued martingales)

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.PredictionMartingales`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Exchangeability

/-- The terms of a prediction sequence are almost surely probability measures, all together. So for
a prediction sequence the second condition of `IsMeasureMartingale` always holds. The space `S` is
any measurable space. -/
theorem ae_forall_isProbabilityMeasure_of_isPredictionSequence {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Type*} [MeasurableSpace S] {𝓕 : Filtration ℕ m}
    {ξ : ℕ → Ω → S} {π : ℕ → Ω → Measure (ℕ → S)}
    (hπ : IsPredictionSequence 𝓕 ξ π P) : ∀ᵐ ω ∂P, ∀ n, IsProbabilityMeasure (π n ω) := by
  rw [ae_all_iff]
  intro n
  have h0 := (hπ.hasConditionalLaw n).condExp_eq Set.univ MeasurableSet.univ
  simp only [Set.preimage_univ, Set.indicator_univ] at h0
  filter_upwards [h0] with ω hω
  have hc : condExp (𝓕 n) P (fun _ => (1 : ℝ)) ω = 1 := by
    rw [condExp_const (𝓕.le n)]
  have hreal : (π n ω).real Set.univ = 1 := by
    rw [← hω, hc]
  rw [Measure.real_def] at hreal
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp hreal⟩

/-- [kallenberg2021], Corollary 27.6: let `ξ` be an infinite, `𝓕`-adapted sequence in a Borel space,
with prediction sequence `π`. Then `ξ` is `𝓕`-exchangeable (i) iff it is `𝓕`-contractable (ii), iff
it is `𝓕`-stationary (iii), iff the measure-valued sequence `π` is an `𝓕`-martingale (iv). A
prediction sequence exists by `Kallenberg.exists_isPredictionSequence`. -/
theorem tfae_isFiltrationExchangeable_isStronglyStationary_isMeasureMartingale {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Type*} [MeasurableSpace S] {𝓕 : Filtration ℕ m}
    [StandardBorelSpace S] {ξ : ℕ → Ω → S}
    (hξ : ∀ k, Measurable[𝓕 (k + 1)] (ξ k)) {π : ℕ → Ω → Measure (ℕ → S)} (hπ : IsPredictionSequence 𝓕 ξ π P) :
    [IsFiltrationExchangeable 𝓕 ξ P, IsFiltrationContractable 𝓕 ξ P, IsStronglyStationary 𝓕 ξ P, IsMeasureMartingale π 𝓕 P].TFAE := by
  have hpi := ae_forall_isProbabilityMeasure_of_isPredictionSequence hπ
  have h12 : IsFiltrationExchangeable 𝓕 ξ P ↔ IsFiltrationContractable 𝓕 ξ P :=
    isFiltrationExchangeable_iff_isFiltrationContractable
  have h23 : IsFiltrationContractable 𝓕 ξ P ↔ IsStronglyStationary 𝓕 ξ P :=
    isFiltrationContractable_iff_isStronglyStationary
  have h34 : IsStronglyStationary 𝓕 ξ P ↔ IsMeasureMartingale π 𝓕 P := by
    rw [isStronglyStationary_iff_forall_martingale_real hξ hπ]
    constructor
    · intro hM
      exact ⟨hπ.measurable, fun n ↦ hpi.mono fun ω hω ↦ hω n, hM⟩
    · intro hM
      exact hM.martingale
  tfae_have 1 → 2 := h12.mp
  tfae_have 2 → 3 := h23.mp
  tfae_have 3 → 4 := h34.mp
  tfae_have 4 → 1 := fun h4 ↦ h12.mpr (h23.mpr (h34.mpr h4))
  tfae_finish

end Kallenberg.Internal.Exchangeability
