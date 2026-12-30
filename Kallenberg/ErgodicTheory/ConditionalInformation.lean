/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.EntropyInformationBasics
public import Kallenberg.Internal.ErgodicTheory.InformationEntropyChainRule

/-! # Information and entropy of countable random elements

[kallenberg2021], 25.29. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v w

namespace Kallenberg

/-! ### Checks of the definitions -/

section ChecksEntropy

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type*} [MeasurableSpace S] [Countable S]
  [MeasurableSingletonClass S]

/-- Check of `entropy`, [kallenberg2021], before Theorem 25.29: `H(X) = - ∑_j p_j log p_j`, with
`0 log 0 = 0`. -/
theorem entropy_eq_tsum_negMulLog {X : Ω → S} (hX : Measurable X) :
    entropy P X = ∑' j, ENNReal.ofReal (Real.negMulLog (P.real (X ⁻¹' {j}))) := by
  exact Kallenberg.Internal.ErgodicTheory.entropy_eq_tsum_negMulLog hX

/-- [kallenberg2021], after Theorem 25.29: the entropy of a random element of a finite space is
finite. -/
theorem entropy_lt_top_of_finite [Finite S] {X : Ω → S} (hX : Measurable X) : entropy P X < ∞ := by
  exact Kallenberg.Internal.ErgodicTheory.entropy_lt_top_of_finite hX

/-- Check of `condInformation`: given the trivial σ-field, it is the information. -/
theorem condInformation_bot {X : Ω → S} (hX : Measurable X) : condInformation ⊥ P X =ᵐ[P] information P X := by
  exact Kallenberg.Internal.ErgodicTheory.condInformation_bot hX

/-- [kallenberg2021], formula (26) of Chapter 25:
`I(ξ_1, …, ξ_n) = I(ξ_1) + I(ξ_2 | ξ_1) + ⋯ + I(ξ_n | ξ_1, …, ξ_{n-1})` almost surely. The indices
start at `0`, and the first term is the conditional information given the trivial σ-field. -/
theorem information_ae_eq_sum_condInformation {ξ : ℕ → Ω → S} (hξ : ∀ k, Measurable (ξ k)) (n : ℕ) :
    information P (fun ω (i : Fin n) ↦ ξ i ω) =ᵐ[P]
      fun ω ↦ ∑ k ∈ Finset.range n, condInformation (⨆ j < k, MeasurableSpace.comap (ξ j) inferInstance) P (ξ k) ω := by
  exact Kallenberg.Internal.ErgodicTheory.information_ae_eq_sum_condInformation hξ n

/-- [kallenberg2021], formula (27) of Chapter 25:
`H(ξ_1, …, ξ_n) = H(ξ_1) + H(ξ_2 | ξ_1) + ⋯ + H(ξ_n | ξ_1, …, ξ_{n-1})`. The indices start at `0`.
-/
theorem entropy_eq_sum_condEntropy {ξ : ℕ → Ω → S} (hξ : ∀ k, Measurable (ξ k)) (n : ℕ) :
    entropy P (fun ω (i : Fin n) ↦ ξ i ω) =
      ∑ k ∈ Finset.range n, condEntropy (⨆ j < k, MeasurableSpace.comap (ξ j) inferInstance) P (ξ k) := by
  exact Kallenberg.Internal.ErgodicTheory.entropy_eq_sum_condEntropy hξ n

end ChecksEntropy

end Kallenberg

