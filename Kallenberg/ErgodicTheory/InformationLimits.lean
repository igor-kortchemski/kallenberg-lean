/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.ConditionalInformationBound
public import Kallenberg.Internal.ErgodicTheory.InformationEntropyAlmostSure
public import Kallenberg.Internal.ErgodicTheory.InformationEntropyLp

/-! # Entropy and information of stationary sequences

[kallenberg2021], 25.29, 25.30. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v w

namespace Kallenberg

/-! ### 25.29 and 25.30: entropy and information -/

section Entropy

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type*} [MeasurableSpace S] [Countable S]
  [MeasurableSingletonClass S]

/-- [kallenberg2021], Lemma 25.30 (Chung, Neveu): `E sup_n I(ξ | 𝓕_n) ≤ H(ξ) + 1`, for a random
element `ξ` of a countable space and a filtration `(𝓕_n)` in discrete time. Both sides may be
infinite. -/
theorem lintegral_iSup_condInformation_le_entropy_add_one {ξ : Ω → S} (hξ : Measurable ξ) (𝓕 : Filtration ℕ m) :
    ∫⁻ ω, ⨆ n, condInformation (𝓕 n) P ξ ω ∂P ≤ entropy P ξ + 1 := by
  exact Kallenberg.Internal.ErgodicTheory.lintegral_iSup_condInformation_le_entropy_add_one hξ 𝓕

variable {ξ : ℤ → Ω → S}

/-- [kallenberg2021], Theorem 25.29 (Shannon, McMillan, Breiman, Ionescu Tulcea), almost sure
convergence: let `ξ` be a stationary and ergodic sequence in a countable space, indexed by `ℤ`, with
`H(ξ_0) < ∞`. Then `H(ξ_0 | ξ_{-1}, ξ_{-2}, …) < ∞`, and `n⁻¹ I(ξ_1, …, ξ_n)` converges to it almost
surely. That the shift is `Ergodic` for the law of `ξ` includes the stationarity. -/
theorem ae_tendsto_inv_mul_information_condEntropy (hξ : ∀ k, Measurable (ξ k))
    (herg : Ergodic (shiftPath 1 : (ℤ → S) → ℤ → S) (P.map fun ω k ↦ ξ k ω)) (hH : entropy P (ξ 0) < ∞) :
    condEntropy (⨆ k : ℕ, MeasurableSpace.comap (ξ (-(k + 1 : ℤ))) inferInstance) P (ξ 0) < ∞ ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * information P (fun ω (i : Fin n) ↦ ξ ((i : ℕ) + 1 : ℤ) ω) ω) atTop
        (𝓝 (condEntropy (⨆ k : ℕ, MeasurableSpace.comap (ξ (-(k + 1 : ℤ))) inferInstance) P (ξ 0))) := by
  exact Kallenberg.Internal.ErgodicTheory.ae_tendsto_inv_mul_information_condEntropy hξ herg hH

/-- [kallenberg2021], Theorem 25.29 (Shannon, McMillan, Breiman, Ionescu Tulcea), convergence in
`L¹`. The distance `|a - b|` of two numbers of `[0, ∞]` is written `(a - b) + (b - a)`, where the
subtraction is truncated at `0`; so no infinite value is hidden. -/
theorem tendsto_lintegral_abs_inv_mul_information_sub_condEntropy (hξ : ∀ k, Measurable (ξ k))
    (herg : Ergodic (shiftPath 1 : (ℤ → S) → ℤ → S) (P.map fun ω k ↦ ξ k ω)) (hH : entropy P (ξ 0) < ∞) :
    Tendsto (fun n : ℕ ↦ ∫⁻ ω,
      (((n : ℝ≥0∞)⁻¹ * information P (fun ω (i : Fin n) ↦ ξ ((i : ℕ) + 1 : ℤ) ω) ω -
          condEntropy (⨆ k : ℕ, MeasurableSpace.comap (ξ (-(k + 1 : ℤ))) inferInstance) P (ξ 0)) +
        (condEntropy (⨆ k : ℕ, MeasurableSpace.comap (ξ (-(k + 1 : ℤ))) inferInstance) P (ξ 0) -
          (n : ℝ≥0∞)⁻¹ * information P (fun ω (i : Fin n) ↦ ξ ((i : ℕ) + 1 : ℤ) ω) ω)) ∂P) atTop (𝓝 0) := by
  exact Kallenberg.Internal.ErgodicTheory.tendsto_lintegral_abs_inv_mul_information_sub_condEntropy hξ herg hH

/-- [kallenberg2021], before Theorem 25.29: under the same hypotheses, the averages
`n⁻¹ H(ξ_1, …, ξ_n)` of the entropies in formula (27) have the same limit as the averages of the
information. -/
theorem tendsto_inv_mul_entropy_condEntropy (hξ : ∀ k, Measurable (ξ k))
    (herg : Ergodic (shiftPath 1 : (ℤ → S) → ℤ → S) (P.map fun ω k ↦ ξ k ω)) (hH : entropy P (ξ 0) < ∞) :
    Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * entropy P (fun ω (i : Fin n) ↦ ξ ((i : ℕ) + 1 : ℤ) ω)) atTop
      (𝓝 (condEntropy (⨆ k : ℕ, MeasurableSpace.comap (ξ (-(k + 1 : ℤ))) inferInstance) P (ξ 0))) := by
  exact Kallenberg.Internal.ErgodicTheory.tendsto_inv_mul_entropy_condEntropy hξ herg hH

end Entropy

end Kallenberg

