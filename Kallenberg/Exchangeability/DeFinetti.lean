/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsSequence
public import Kallenberg.Internal.Exchangeability.DirectingMeasureLaw
public import Kallenberg.Internal.Exchangeability.DeFinettiRepresentation

/-! # Exchangeable sequences and de Finetti's theorem

[kallenberg2021], 27.2. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v

namespace Kallenberg

/-! ### 27.2: exchangeable sequences and de Finetti's theorem -/

section DeFinetti

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]

/-- [kallenberg2021], Theorem 27.2 (de Finetti, Ryll-Nardzewski): an infinite sequence `ξ` in a
Borel space is exchangeable (i) iff it is contractable (ii), iff it is mixed i.i.d. (iii), iff there
is a random probability measure `η` on the given probability space with `L(ξ | η) = η^∞` almost
surely (iv). -/
theorem isExchangeable_isContractable_isMixedIID_exists_isIIDDirectedBy_tfae [StandardBorelSpace S] {ξ : ℕ → Ω → S}
    (hξ : ∀ k, Measurable (ξ k)) :
    [IsExchangeable ξ P, IsContractable ξ P, IsMixedIID ξ P, ∃ η : Ω → Measure S, IsIIDDirectedBy ξ η P].TFAE := by
  exact Kallenberg.Internal.Exchangeability.isExchangeable_isContractable_isMixedIID_exists_isIIDDirectedBy_tfae hξ

/-- [kallenberg2021], Theorem 27.2, last assertion: the directing random measure is almost surely
unique. It is enough that the σ-field of `S` is countably generated, as in a Borel space. -/
theorem ae_eq_of_isIIDDirectedBy [MeasurableSpace.CountablyGenerated S] {ξ : ℕ → Ω → S} {η η' : Ω → Measure S} (hη : IsIIDDirectedBy ξ η P)
    (hη' : IsIIDDirectedBy ξ η' P) : η =ᵐ[P] η' := by
  exact Kallenberg.Internal.Exchangeability.ae_eq_of_isIIDDirectedBy hη hη'

/-- [kallenberg2021], Theorem 27.2, last assertion: the directing random measure is the conditional
law of the first term `ξ 0` given the invariant σ-field of `ξ`. This holds in any measurable space.
-/
theorem hasConditionalLaw_shiftInvariantField_of_isIIDDirectedBy {ξ : ℕ → Ω → S} (hξ : ∀ k, Measurable (ξ k))
    {η : Ω → Measure S} (hη : IsIIDDirectedBy ξ η P) : HasConditionalLaw (shiftInvariantField ξ) (ξ 0) η P := by
  exact Kallenberg.Internal.Exchangeability.hasConditionalLaw_shiftInvariantField_of_isIIDDirectedBy hξ hη

/-- [kallenberg2021], before and in Theorem 27.2, in a stronger form: for an exchangeable sequence,
the directing random measure can be chosen measurable for the invariant σ-field, and `ξ` is
conditionally i.i.d. given this σ-field, and also given the larger σ-field of the events that are
invariant under finite permutations. -/
theorem exists_isConditionallyIID_shiftInvariantField_of_isExchangeable [StandardBorelSpace S] {ξ : ℕ → Ω → S}
    (hξ : ∀ k, Measurable (ξ k)) (hex : IsExchangeable ξ P) :
    ∃ η : Ω → Measure S, IsIIDDirectedBy ξ η P ∧ IsConditionallyIID (shiftInvariantField ξ) ξ η P ∧
      IsConditionallyIID ((MeasurableSpace.permInvariants S).comap fun ω k ↦ ξ k ω) ξ η P := by
  exact Kallenberg.Internal.Exchangeability.exists_isConditionallyIID_shiftInvariantField_of_isExchangeable hξ hex

/-- [kallenberg2021], proof of Theorem 27.2: by the law of large numbers, the proportion of the
terms `ξ 0, …, ξ (n - 1)` in `B` tends to `η B` almost surely. The space `S` is any measurable
space. -/
theorem ae_tendsto_average_indicator_of_isIIDDirectedBy {ξ : ℕ → Ω → S} {η : Ω → Measure S}
    (hη : IsIIDDirectedBy ξ η P) {B : Set S} (hB : MeasurableSet B) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, B.indicator (fun _ ↦ (1 : ℝ)) (ξ k ω)) atTop
      (𝓝 ((η ω).real B)) := by
  exact Kallenberg.Internal.Exchangeability.ae_tendsto_average_indicator_of_isIIDDirectedBy hη hB

/-- [kallenberg2021], before Lemma 27.5: Theorem 27.2 fails for finite sequences. There are two
exchangeable random variables, for example `(1, -1)` or `(-1, 1)` with probability `1/2` each, that
are not mixed i.i.d. -/
theorem exists_isExchangeable_not_isMixedIID :
    ∃ Q : Measure (Fin 2 → ℝ), IsProbabilityMeasure Q ∧ IsExchangeable (fun (i : Fin 2) (x : Fin 2 → ℝ) ↦ x i) Q ∧
      ¬ IsMixedIID (fun (i : Fin 2) (x : Fin 2 → ℝ) ↦ x i) Q := by
  exact Kallenberg.Internal.Exchangeability.exists_isExchangeable_not_isMixedIID

end DeFinetti

end Kallenberg

