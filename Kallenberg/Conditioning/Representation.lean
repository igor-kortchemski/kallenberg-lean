/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Kallenberg.Measure.Supplements
public import Kallenberg.Conditioning.Disintegration
public import Kallenberg.Internal.Conditioning.Representation

/-! # The conditioning representation

[kallenberg2021], A1.3.

The main theorem assumes a uniform variable independent of the σ-field and the random element
jointly, which the book's convention before Theorem 8.17 provides. A second one assumes no such
variable: it builds the copy of `η` on an extension of the probability space. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

universe u v w x

namespace Kallenberg

/-- [kallenberg2021], Corollary A1.3, under the standing randomization convention before Theorem
8.17. Let `κ` be a version of the conditional law of `ξ` given `𝒢`. If, almost surely, `κ ω` is the
law of `f (t, η)` for some `t ∈ T`, then `ξ = f (τ, η̃)` almost surely, for a `𝒢`-measurable `τ` and
a random element `η̃` with the law of `η`, independent of `τ`. The convention gives a uniform
variable `ϑ` independent of everything introduced before; here it suffices that `ϑ` be independent
of `𝒢` and `ξ` jointly. -/
theorem exists_conditioning_representation {Ω S T U : Type*}
    {𝒢 m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace T] [StandardBorelSpace T] [MeasurableSpace U] [StandardBorelSpace U] (h𝒢 : 𝒢 ≤ m)
    {f : T × U → S} (hf : Measurable f) {ξ : Ω → S} (hξ : Measurable ξ) {η : Ω → U} (hη : Measurable η)
    {ϑ : Ω → I} (hϑ : Measurable ϑ) (hϑ_law : HasLaw ϑ volume P)
    (hϑ_indep : Indep (𝒢 ⊔ MeasurableSpace.comap ξ inferInstance) (MeasurableSpace.comap ϑ inferInstance) P)
    {κ : @Kernel Ω S 𝒢 _} [@IsMarkovKernel Ω S 𝒢 _ κ] (hκ : @HasCondDistrib Ω Ω S m 𝒢 _ ξ id κ P)
    (h : ∀ᵐ ω ∂P, ∃ t : T, κ ω = P.map fun ω' ↦ f (t, η ω')) :
    ∃ (τ : Ω → T) (η' : Ω → U), Measurable[𝒢] τ ∧ Measurable η' ∧ IdentDistrib η' η P P ∧ IndepFun η' τ P ∧
      ∀ᵐ ω ∂P, ξ ω = f (τ ω, η' ω) := by
  exact Internal.Conditioning.Representation.exists_conditioning_representation h𝒢 hf hξ hη hϑ hϑ_law hϑ_indep hκ h

/-- [kallenberg2021], Corollary A1.3, with the extension of the probability space that underlies the
standing randomization convention before Theorem 8.17 made explicit. Let `κ` be a version of the
conditional law of `ξ` given `𝒢`. If, almost surely, `κ ω` is the law of `f (t, η)` for some
`t ∈ T`, then `ξ = f (τ, η̃)` almost surely, for a `𝒢`-measurable `τ` on the given space and a
random element `η̃` with the law of `η`, independent of `τ`, on an extension of it with projection
`π`. On an arbitrary given space `η̃` need not exist, see `exists_not_conditioning_representation`.
-/
theorem exists_extension_conditioning_representation {Ω : Type u} {S : Type v} {T : Type w} {U : Type x}
    {𝒢 m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace T] [StandardBorelSpace T] [MeasurableSpace U] [StandardBorelSpace U] (h𝒢 : 𝒢 ≤ m)
    {f : T × U → S} (hf : Measurable f) {ξ : Ω → S} (hξ : Measurable ξ) {η : Ω → U} (hη : Measurable η)
    {κ : @Kernel Ω S 𝒢 _} [@IsMarkovKernel Ω S 𝒢 _ κ] (hκ : @HasCondDistrib Ω Ω S m 𝒢 _ ξ id κ P)
    (h : ∀ᵐ ω ∂P, ∃ t : T, κ ω = P.map fun ω' ↦ f (t, η ω')) :
    ∃ τ : Ω → T, Measurable[𝒢] τ ∧
      ∃ (Ω' : Type (max u x)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (η' : Ω' → U),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable η' ∧
          IdentDistrib η' η P' P ∧ IndepFun η' (fun ω ↦ τ (π ω)) P' ∧ ∀ᵐ ω ∂P', ξ (π ω) = f (τ (π ω), η' ω) := by
  exact Internal.Conditioning.Representation.exists_extension_conditioning_representation h𝒢 hf hξ hη hκ h

/-- The conclusion of [kallenberg2021], Corollary A1.3, can fail on a given probability space
without the standing randomization convention before Theorem 8.17. On a space with two points of
probability `1/2`, let `𝒢` contain all the sets, `ξ = η = ω` and `f (t, u) = t`. Then `τ = ξ`, and
no variable with the law of `η` on this space is independent of `τ`. -/
theorem exists_not_conditioning_representation :
    ∃ (P : Measure Bool) (f : Bool × Bool → Bool) (ξ η : Bool → Bool) (κ : Kernel Bool Bool),
      IsProbabilityMeasure P ∧ Measurable f ∧ Measurable ξ ∧ Measurable η ∧ IsMarkovKernel κ ∧ HasCondDistrib ξ id κ P ∧
        (∀ ω, ∃ t, κ ω = P.map fun ω' ↦ f (t, η ω')) ∧
          ¬ ∃ τ η' : Bool → Bool, Measurable τ ∧ Measurable η' ∧ IdentDistrib η' η P P ∧ IndepFun η' τ P ∧
            ∀ᵐ ω ∂P, ξ ω = f (τ ω, η' ω) := by
  exact Internal.Conditioning.Representation.exists_not_conditioning_representation

end Kallenberg
