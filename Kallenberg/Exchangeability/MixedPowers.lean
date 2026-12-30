/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.MixtureMeasurability
public import Kallenberg.Internal.Exchangeability.ConditionalProductLaws

/-! # Mixtures of infinite product measures

[kallenberg2021], 27.2. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u v

namespace Kallenberg

/-! ### Checks of the mixtures -/

section Mixtures

variable {ι : Type*}

/-- The product of probability measures `μ i` depends measurably on the family `μ`. -/
theorem measurable_infinitePi_coe {S : ι → Type*} [∀ i, MeasurableSpace (S i)] :
    Measurable fun μ : (i : ι) → ProbabilityMeasure (S i) ↦ Measure.infinitePi fun i ↦ (μ i : Measure (S i)) := by
  exact Kallenberg.Internal.Exchangeability.measurable_infinitePi_coe

variable {S : Type v} [MeasurableSpace S]

/-- [kallenberg2021], used in Theorem 27.2: the infinite power `μ^∞` of a probability measure
depends measurably on `μ`. -/
theorem measurable_infinitePi_const_coe :
    Measurable fun μ : ProbabilityMeasure S ↦ Measure.infinitePi fun _ : ι ↦ (μ : Measure S) := by
  exact Kallenberg.Internal.Exchangeability.measurable_infinitePi_const_coe

/-- The map `μ ↦ μ^∞` is measurable on the space of all the measures on `S`. If `μ` is not a
probability measure, `μ^∞` is the junk value `0` (for `ι` nonempty). -/
theorem measurable_infinitePi_const : Measurable fun μ : Measure S ↦ Measure.infinitePi fun _ : ι ↦ μ := by
  exact Kallenberg.Internal.Exchangeability.measurable_infinitePi_const

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Check of `IsMixedIID`: the law of `X` is `E η^∞`, for a random probability measure `η` defined
on some probability space. -/
theorem isMixedIID_iff_exists_lintegral_infinitePi {X : ι → Ω → S} (hX : AEMeasurable (fun ω i ↦ X i ω) P) :
    IsMixedIID X P ↔ ∃ (Ω' : Type v) (_ : MeasurableSpace Ω') (P' : Measure Ω') (η : Ω' → Measure S),
      IsProbabilityMeasure P' ∧ Measurable η ∧ (∀ᵐ ω ∂P', IsProbabilityMeasure (η ω)) ∧
        ∀ B, MeasurableSet B → P ((fun ω i ↦ X i ω) ⁻¹' B) = ∫⁻ ω, Measure.infinitePi (fun _ : ι ↦ η ω) B ∂P' := by
  exact Kallenberg.Internal.Exchangeability.isMixedIID_iff_exists_lintegral_infinitePi hX

/-- [kallenberg2021], after Theorem 27.2: a conditionally i.i.d. family is mixed i.i.d. -/
theorem isMixedIID_of_isConditionallyIID [IsProbabilityMeasure P] {𝓖 : MeasurableSpace Ω} {X : ι → Ω → S} {η : Ω → Measure S}
    (h : IsConditionallyIID 𝓖 X η P) : IsMixedIID X P := by
  exact Kallenberg.Internal.Exchangeability.isMixedIID_of_isConditionallyIID h

/-- [kallenberg2021], after Theorem 27.2: a mixed i.i.d. family is exchangeable. -/
theorem isExchangeable_of_isMixedIID {X : ι → Ω → S} (h : IsMixedIID X P) : IsExchangeable X P := by
  exact Kallenberg.Internal.Exchangeability.isExchangeable_of_isMixedIID h

/-- Check of `IsConditionallyIID`: the variables `X i` are conditionally independent given `𝓖`, each
with the conditional law `η`. -/
theorem isConditionallyIID_iff_iCondIndepField [IsProbabilityMeasure P] {𝓖 : MeasurableSpace Ω} {X : ι → Ω → S} {η : Ω → Measure S}
    (hX : ∀ i, Measurable[m] (X i)) :
    IsConditionallyIID 𝓖 X η P ↔ 𝓖 ≤ m ∧ Measurable[𝓖] η ∧ (∀ᵐ ω ∂P, IsProbabilityMeasure (η ω)) ∧
      (∀ i, HasConditionalLaw 𝓖 (X i) η P) ∧ iCondIndepField 𝓖 (fun i ↦ MeasurableSpace.comap (X i) inferInstance) P := by
  exact Kallenberg.Internal.Exchangeability.isConditionallyIID_iff_iCondIndepField hX

/-- If `X` is conditionally i.i.d. with the law `η` given `𝓖`, it is so given any σ-field between
`σ(η)` and `𝓖`; in particular `η` is a directing random measure of `X`. -/
theorem isConditionallyIID_of_le_of_measurable [IsProbabilityMeasure P] {𝓖 𝓗 : MeasurableSpace Ω} {X : ι → Ω → S} {η : Ω → Measure S}
    (h : IsConditionallyIID 𝓖 X η P) (h𝓗 : 𝓗 ≤ 𝓖) (hη : Measurable[𝓗] η) : IsConditionallyIID 𝓗 X η P := by
  exact Kallenberg.Internal.Exchangeability.isConditionallyIID_of_le_of_measurable h h𝓗 hη

/-- Check of `IsConditionallyIID`: for a law `ν` that is not random, given the trivial σ-field, it
says that the `X i` are i.i.d. with the law `ν`. -/
theorem isConditionallyIID_bot_const_iff [IsProbabilityMeasure P] {X : ι → Ω → S} (hX : ∀ i, Measurable (X i)) {ν : Measure S}
    [IsProbabilityMeasure ν] : IsConditionallyIID ⊥ X (fun _ ↦ ν) P ↔ iIndepFun X P ∧ ∀ i, HasLaw (X i) ν P := by
  exact Kallenberg.Internal.Exchangeability.isConditionallyIID_bot_const_iff hX

/-- Comparison of `IsIIDDirectedBy` with Mathlib's `HasCondDistrib`, for a kernel `κ` with
`κ μ = μ^∞`. Such a kernel exists by `measurable_infinitePi_const`. -/
theorem isIIDDirectedBy_iff_hasCondDistrib [IsProbabilityMeasure P] {X : ι → Ω → S} {η : Ω → Measure S} (hη : Measurable η)
    (hη1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (η ω)) {κ : Kernel (Measure S) (ι → S)}
    (hκ : ∀ μ : Measure S, κ μ = Measure.infinitePi fun _ : ι ↦ μ) :
    IsIIDDirectedBy X η P ↔ HasCondDistrib (fun ω i ↦ X i ω) η κ P := by
  exact Kallenberg.Internal.Exchangeability.isIIDDirectedBy_iff_hasCondDistrib hη hη1 hκ

end Mixtures

end Kallenberg

