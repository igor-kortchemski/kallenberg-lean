/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsSequence
public import Kallenberg.Internal.Exchangeability.PredictableSequenceSampling
public import Kallenberg.Internal.Exchangeability.SparreAndersenIdentity

/-! # Predictable sampling of exchangeable sequences

[kallenberg2021], 27.7, 27.8. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v

namespace Kallenberg

/-! ### 27.7: predictable sampling -/

section PredictableSampling

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] {𝓕 : Filtration ℕ m}

/-- [kallenberg2021], Theorem 27.7, for infinite sequences: if `ξ` is `𝓕`-exchangeable and
`τ_1, …, τ_n` are predictable times, almost surely distinct, then `(ξ_{τ_1}, …, ξ_{τ_n})` has the
law of `(ξ_1, …, ξ_n)`. Here `τ k` is the book's time minus `1`, which is optional. The times need
not be increasing. -/
theorem identDistrib_comp_isStoppingTime_of_isFiltrationExchangeable {ξ : ℕ → Ω → S} (hξ : IsFiltrationExchangeable 𝓕 ξ P) {n : ℕ}
    {τ : Fin n → Ω → ℕ} (hτ : ∀ k, IsStoppingTime 𝓕 fun ω ↦ (τ k ω : WithTop ℕ))
    (hdist : ∀ᵐ ω ∂P, Function.Injective fun k ↦ τ k ω) :
    IdentDistrib (fun ω k ↦ ξ (τ k ω) ω) (fun ω (k : Fin n) ↦ ξ k ω) P P := by
  exact Kallenberg.Internal.Exchangeability.identDistrib_comp_isStoppingTime_of_isFiltrationExchangeable hξ hτ hdist

/-- [kallenberg2021], Theorem 27.7, for finite sequences `ξ_1, …, ξ_N`: the times have their values
in `{1, …, N}`, that is, in `Fin N` after the subtraction of `1`. Since they are distinct, `n ≤ N`.
-/
theorem identDistrib_comp_isStoppingTime_of_isFiltrationExchangeableFin {N : ℕ} {ξ : Fin N → Ω → S}
    (hξ : IsFiltrationExchangeableFin 𝓕 ξ P) {n : ℕ} {τ : Fin n → Ω → Fin N}
    (hτ : ∀ k, IsStoppingTime 𝓕 fun ω ↦ ((τ k ω : ℕ) : WithTop ℕ)) (hdist : ∀ᵐ ω ∂P, Function.Injective fun k ↦ τ k ω) :
    ∃ hn : n ≤ N, IdentDistrib (fun ω k ↦ ξ (τ k ω) ω) (fun ω (k : Fin n) ↦ ξ (Fin.castLE hn k) ω) P P := by
  exact Kallenberg.Internal.Exchangeability.identDistrib_comp_isStoppingTime_of_isFiltrationExchangeableFin hξ hτ hdist

end PredictableSampling

/-! ### 27.8: sojourns and maxima -/

section Sojourns

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- [kallenberg2021], Corollary 27.8 (Sparre Andersen): let `ξ_1, …, ξ_n` be exchangeable random
variables, and `S_k = ξ_1 + ⋯ + ξ_k`, with `S_0 = 0`. The number of the `k ≤ n` with `S_k > 0` has
the law of the first index `k ≥ 0` at which `S_k` is the largest of `S_0, …, S_n`. Only the first
`n` terms of `ξ` are used. The measure `P` need not be a probability measure. -/
theorem identDistrib_card_pos_firstMaxTime_of_isExchangeable {ξ : ℕ → Ω → ℝ} {n : ℕ} (hξ : IsExchangeable (fun i : Fin n ↦ ξ i) P) :
    IdentDistrib (fun ω ↦ ((Finset.Icc 1 n).filter fun k ↦ 0 < ∑ i ∈ Finset.range k, ξ i ω).card)
      (fun ω ↦ firstMaxTime (fun k ↦ ∑ i ∈ Finset.range k, ξ i ω) n) P P := by
  exact Kallenberg.Internal.Exchangeability.identDistrib_card_pos_firstMaxTime_of_isExchangeable hξ

/-- [kallenberg2021], Corollary 27.8, in a stronger form: the two laws agree jointly with the final
value `S_n`. -/
theorem identDistrib_sum_card_pos_firstMaxTime_of_isExchangeable {ξ : ℕ → Ω → ℝ} {n : ℕ}
    (hξ : IsExchangeable (fun i : Fin n ↦ ξ i) P) :
    IdentDistrib
      (fun ω ↦ (∑ i ∈ Finset.range n, ξ i ω, ((Finset.Icc 1 n).filter fun k ↦ 0 < ∑ i ∈ Finset.range k, ξ i ω).card))
      (fun ω ↦ (∑ i ∈ Finset.range n, ξ i ω, firstMaxTime (fun k ↦ ∑ i ∈ Finset.range k, ξ i ω) n)) P P := by
  exact Kallenberg.Internal.Exchangeability.identDistrib_sum_card_pos_firstMaxTime_of_isExchangeable hξ

end Sojourns

end Kallenberg

