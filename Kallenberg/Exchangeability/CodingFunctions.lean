/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsSequence
public import Kallenberg.Internal.Exchangeability.DirectingMeasureCoding
public import Kallenberg.Internal.Exchangeability.ExchangeableSequenceCoding
public import Kallenberg.Internal.Exchangeability.CodingCounterexamples
public import Kallenberg.Internal.Exchangeability.CodingFunctionEquivalence

/-! # Coding functions for exchangeable sequences

[kallenberg2021], 27.3, 27.4. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v

namespace Kallenberg

/-! ### 27.3 and 27.4: coding functions -/

section Coding

/-- [kallenberg2021], Corollary 27.3: an infinite sequence `ξ` in a Borel space is exchangeable iff,
on an extension of the probability space, `ξ j = f (α, ζ j)` almost surely for a measurable function
`f` and independent uniform variables `α, ζ 0, ζ 1, …`. The extension, which the book allows once
for all in Chapter 8, is stated here explicitly; without it the assertion fails, see
`exists_isExchangeable_not_exists_measurable_isUniformFamily_ae_eq`. -/
theorem isExchangeable_iff_exists_measurePreserving_isUniformFamily {Ω : Type u} {S : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    [MeasurableSpace S] [StandardBorelSpace S] {ξ : ℕ → Ω → S} (hξ : ∀ k, Measurable (ξ k)) :
    IsExchangeable ξ P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : I × I → S) (α : Ω' → I) (ζ : ℕ → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable f ∧
          IsUniformFamily (fun o : Option ℕ ↦ o.elim α ζ) P' ∧ ∀ᵐ ω ∂P', ∀ j, ξ j (π ω) = f (α ω, ζ j ω) := by
  exact Kallenberg.Internal.Exchangeability.isExchangeable_iff_exists_measurePreserving_isUniformFamily hξ

/-- [kallenberg2021], Corollary 27.3: the extension of the space, a standing convention of the book,
cannot be omitted: a constant sequence on a space with one point is exchangeable, but there is no
uniform variable on that space. -/
theorem exists_isExchangeable_not_exists_measurable_isUniformFamily_ae_eq :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : ℕ → Ω → ℝ), IsProbabilityMeasure P ∧ (∀ k, Measurable (ξ k)) ∧
      IsExchangeable ξ P ∧ ¬ ∃ (f : I × I → ℝ) (α : Ω → I) (ζ : ℕ → Ω → I), Measurable f ∧
        IsUniformFamily (fun o : Option ℕ ↦ o.elim α ζ) P ∧ ∀ᵐ ω ∂P, ∀ j, ξ j ω = f (α ω, ζ j ω) := by
  exact Kallenberg.Internal.Exchangeability.exists_isExchangeable_not_exists_measurable_isUniformFamily_ae_eq

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace S]

/-- [kallenberg2021], Corollary 27.3, last assertion: if `ξ j = f (α, ζ j)` almost surely, a
directing random measure `ν` of `ξ` is given by `ν B = λ {x ; f (α, x) ∈ B}`, that is, `ν ω` is the
image of Lebesgue measure by `x ↦ f (α ω, x)`. The space `S` is any measurable space. In particular
`ξ` is exchangeable. -/
theorem isIIDDirectedBy_map_of_isUniformFamily {ξ : ℕ → Ω → S} (hξ : ∀ k, Measurable (ξ k)) {f : I × I → S} (hf : Measurable f) {α : Ω → I}
    {ζ : ℕ → Ω → I} (hU : IsUniformFamily (fun o : Option ℕ ↦ o.elim α ζ) P) (h : ∀ᵐ ω ∂P, ∀ j, ξ j ω = f (α ω, ζ j ω)) :
    IsIIDDirectedBy ξ (fun ω ↦ (volume : Measure I).map fun x ↦ f (α ω, x)) P := by
  exact Kallenberg.Internal.Exchangeability.isIIDDirectedBy_map_of_isUniformFamily hξ hf hU h

/-- [kallenberg2021], Corollary 27.3, last assertion, when the coding is on an extension of the
space: every directing random measure `ν` of `ξ` is almost surely the image of Lebesgue measure by
`x ↦ f (α, x)`. It is enough that the σ-field of `S` is countably generated. -/
theorem ae_eq_map_of_isIIDDirectedBy_of_isUniformFamily [MeasurableSpace.CountablyGenerated S] {ξ : ℕ → Ω → S}
    (hξ : ∀ k, Measurable (ξ k)) {ν : Ω → Measure S} (hν : IsIIDDirectedBy ξ ν P) {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {f : I × I → S} (hf : Measurable f) {α : Ω' → I} {ζ : ℕ → Ω' → I}
    (hU : IsUniformFamily (fun o : Option ℕ ↦ o.elim α ζ) P') (h : ∀ᵐ ω ∂P', ∀ j, ξ j (π ω) = f (α ω, ζ j ω)) :
    ∀ᵐ ω ∂P', ν (π ω) = (volume : Measure I).map fun x ↦ f (α ω, x) := by
  exact Kallenberg.Internal.Exchangeability.ae_eq_map_of_isIIDDirectedBy_of_isUniformFamily hξ hν hπ hf hU h

/-- [kallenberg2021], Proposition 27.4 (Hoover): let `f, g : [0, 1]² → S` be measurable, and let
`α, α'` and the `ξ i`, `ξ' i` be independent uniform variables. The following are equivalent: (i)
there are independent uniform variables `α₁, ξ₁ 0, ξ₁ 1, …` with `f (α, ξ i) = g (α₁, ξ₁ i)` almost
surely; (ii) the sequences `f (α, ξ i)` and `g (α, ξ i)` have the same law; (iii)
`f (T α, U (α, ξ i)) = g (T' α, U' (α, ξ i))` almost surely, for some functions that preserve
Lebesgue measure in the last argument; (iv) `f (α, ξ i) = g (T (α, α'), U (α, α', ξ i, ξ' i))`
almost surely, for some functions that send `λ²` to `λ` in the last pair of arguments. In (i) the
new variables are on the given space: the variables `α'`, `ξ' i` make an extension unnecessary. The
introduction refers back to Corollary 27.3, where `S` is a Borel space. Here it suffices that `S` be
countably separated. For arbitrary measurable spaces the equivalence can fail, as shown by
`Kallenberg.exists_identDistrib_not_exists_ae_eq_coding`. -/
theorem identDistrib_exists_isFiberwiseMeasurePreserving_tfae [MeasurableSpace.CountablySeparated S] {f g : I × I → S} (hf : Measurable f)
    (hg : Measurable g)
    {α α' : Ω → I} {ξ ξ' : ℕ → Ω → I}
    (hU : IsUniformFamily (Sum.elim (fun o : Option ℕ ↦ o.elim α ξ) (fun o : Option ℕ ↦ o.elim α' ξ')) P) :
    [∃ (α₁ : Ω → I) (ξ₁ : ℕ → Ω → I), IsUniformFamily (fun o : Option ℕ ↦ o.elim α₁ ξ₁) P ∧
        ∀ i, ∀ᵐ ω ∂P, f (α ω, ξ i ω) = g (α₁ ω, ξ₁ i ω),
      IdentDistrib (fun ω i ↦ f (α ω, ξ i ω)) (fun ω i ↦ g (α ω, ξ i ω)) P P,
      ∃ (T T' : I → I) (U U' : I × I → I), MeasurePreserving T volume volume ∧ MeasurePreserving T' volume volume ∧
        IsFiberwiseMeasurePreserving U volume volume ∧ IsFiberwiseMeasurePreserving U' volume volume ∧
          ∀ i, ∀ᵐ ω ∂P, f (T (α ω), U (α ω, ξ i ω)) = g (T' (α ω), U' (α ω, ξ i ω)),
      ∃ (T : I × I → I) (U : (I × I) × I × I → I), MeasurePreserving T (volume.prod volume) volume ∧
        IsFiberwiseMeasurePreserving U (volume.prod volume) volume ∧
          ∀ i, ∀ᵐ ω ∂P, f (α ω, ξ i ω) = g (T (α ω, α' ω), U ((α ω, α' ω), ξ i ω, ξ' i ω))].TFAE := by
  exact Kallenberg.Internal.Exchangeability.identDistrib_exists_isFiberwiseMeasurePreserving_tfae hf hg hU

/-- [kallenberg2021], footnote to Proposition 27.4: in (iii) it is not enough to consider functions
`U`, `U'` of the variable `ξ i` alone. For example `f (a, x) = (a, x)` and
`g (a, x) = (a, a + x mod 1)`. -/
theorem exists_identDistrib_not_exists_measurePreserving {α : Ω → I} {ξ : ℕ → Ω → I}
    (hU : IsUniformFamily (fun o : Option ℕ ↦ o.elim α ξ) P) :
    ∃ f g : I × I → I × I, Measurable f ∧ Measurable g ∧
      IdentDistrib (fun ω i ↦ f (α ω, ξ i ω)) (fun ω i ↦ g (α ω, ξ i ω)) P P ∧
        ¬ ∃ T T' U U' : I → I, MeasurePreserving T volume volume ∧ MeasurePreserving T' volume volume ∧
          MeasurePreserving U volume volume ∧ MeasurePreserving U' volume volume ∧
            ∀ i, ∀ᵐ ω ∂P, f (T (α ω), U (ξ i ω)) = g (T' (α ω), U' (ξ i ω)) := by
  exact Kallenberg.Internal.Exchangeability.exists_identDistrib_not_exists_measurePreserving hU

/-- [kallenberg2021], footnote to Proposition 27.4: (iv) does not follow from (ii) without the
additional variables `α'`, `ξ' i`. For example `f (a, x) = (a, x)` and `g (a, x) = (2a mod 1, x)`.
-/
theorem exists_identDistrib_not_exists_measurePreserving_isFiberwiseMeasurePreserving {α : Ω → I} {ξ : ℕ → Ω → I}
    (hU : IsUniformFamily (fun o : Option ℕ ↦ o.elim α ξ) P) :
    ∃ f g : I × I → I × I, Measurable f ∧ Measurable g ∧
      IdentDistrib (fun ω i ↦ f (α ω, ξ i ω)) (fun ω i ↦ g (α ω, ξ i ω)) P P ∧
        ¬ ∃ (T : I → I) (U : I × I → I), MeasurePreserving T volume volume ∧ IsFiberwiseMeasurePreserving U volume volume ∧
          ∀ i, ∀ᵐ ω ∂P, f (α ω, ξ i ω) = g (T (α ω), U (α ω, ξ i ω)) := by
  exact Kallenberg.Internal.Exchangeability.exists_identDistrib_not_exists_measurePreserving_isFiberwiseMeasurePreserving hU

end Coding

end Kallenberg

