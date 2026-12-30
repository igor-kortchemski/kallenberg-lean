/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsArray
public import Kallenberg.Exchangeability.InvariantCoding
public import Kallenberg.Internal.Exchangeability.InvariantConditionalCoding

/-! # Coding conditionally independent and invariant variables

[kallenberg2021], 28.8, 28.9. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u v w

namespace Kallenberg

section Extension

variable {Ω : Type u} {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Theorem 8.17, the extension of a probability space by randomization
variables: every probability space has an extension with a U-array `ϑ` on a given index set,
independent of all the old variables, that is, of the projection `π`. One takes the product of `Ω`
with a power of `[0, 1]`. So the uniform variables in the conclusions of
`exists_measurable_coding_of_condIndepField` and `exists_invariant_coding` always exist on some
space, whatever the given space is. -/
theorem exists_extension_isUniformFamily_indepFun (P : Measure Ω) [IsProbabilityMeasure P] (ι : Type v) :
    ∃ (Ω' : Type (max u v)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (ϑ : ι → Ω' → I),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsUniformFamily ϑ P' ∧
        IndepFun (fun ω j ↦ ϑ j ω) π P' := by
  exact Kallenberg.Internal.Exchangeability.exists_extension_isUniformFamily_indepFun P ι

end Extension

section Coding

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S T : Type*} [MeasurableSpace S]
  [MeasurableSpace T]

/-- [kallenberg2021], Lemma 28.8: let `(ξ_j, η_j)` be pairs with the same law for all `j`, such that
`ξ_j` is conditionally independent of all the other variables `ξ_i`, `i ≠ j`, and `η`, given `η_j`.
Then there are measurable functions `f`, `g` with the following property. Let `(ξ', η')` be arrays
with the same law as `(ξ, η)`, on any probability space, and let `ϑ` be a U-array on that space,
independent of `(ξ', η')`. Then the variables `ζ_j = g (ξ'_j, η'_j, ϑ_j)` form a U-array independent
of `η'`, and `ξ'_j = f (η'_j, ζ_j)` almost surely.

Before Theorem 8.17 the book allows extensions of the space by independent randomization variables.
Here the same functions `f`, `g` work for every measurable realization of the joint law, including
`ξ ∘ π`, `η ∘ π` on such an extension, see `exists_extension_isUniformFamily_indepFun`.

The space `S` of the values of `ξ` is a Borel space, as needed for Theorem 8.17, which the proof
uses. Without a restriction on `S` the assertion can fail: if `S` has two points and the trivial
σ-field, `η` is constant and `ξ_j` takes each value with probability `1/2`, then `g` does not depend
on its first argument, and `f (η_j, ζ_j)` cannot be equal to `ξ_j` almost surely. The space `T` of
the values of `η` is arbitrary. The index set need not be countable, as it is in the book; `ξ'_j` is
then recovered almost surely for each `j` separately. It is not empty, since otherwise `f` need not
exist for empty `S`. -/
theorem exists_measurable_coding_of_condIndepField {ι : Type*} [Nonempty ι] [StandardBorelSpace S] {ξ : ι → Ω → S} {η : ι → Ω → T}
    (hξ : ∀ j, Measurable (ξ j)) (hη : ∀ j, Measurable (η j))
    (hid : ∀ i j, IdentDistrib (fun ω ↦ (ξ i ω, η i ω)) (fun ω ↦ (ξ j ω, η j ω)) P P)
    (hci : ∀ j, CondIndepField (MeasurableSpace.comap (η j) inferInstance) (MeasurableSpace.comap (ξ j) inferInstance)
      ((⨆ (i : ι) (_ : i ≠ j), MeasurableSpace.comap (ξ i) inferInstance) ⊔ ⨆ i : ι, MeasurableSpace.comap (η i) inferInstance) P) :
    ∃ (f : T × I → S) (g : S × T × I → I), Measurable f ∧ Measurable g ∧
      ∀ {Ω' : Type w} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ' : ι → Ω' → S} {η' : ι → Ω' → T}
        {ϑ : ι → Ω' → I}, (∀ j, Measurable (ξ' j)) → (∀ j, Measurable (η' j)) →
        IdentDistrib (fun ω ↦ (fun j ↦ ξ' j ω, fun j ↦ η' j ω)) (fun ω ↦ (fun j ↦ ξ j ω, fun j ↦ η j ω)) P' P →
        IsUniformFamily ϑ P' → IndepFun (fun ω j ↦ ϑ j ω) (fun ω ↦ (fun j ↦ ξ' j ω, fun j ↦ η' j ω)) P' →
          IsUniformFamily (fun j ω ↦ g (ξ' j ω, η' j ω, ϑ j ω)) P' ∧
            IndepFun (fun ω j ↦ g (ξ' j ω, η' j ω, ϑ j ω)) (fun ω j ↦ η' j ω) P' ∧
            ∀ j, ∀ᵐ ω ∂P', ξ' j ω = f (η' j ω, g (ξ' j ω, η' j ω, ϑ j ω)) := by
  exact Kallenberg.Internal.Exchangeability.exists_measurable_coding_of_condIndepField hξ hη hid hci

variable {G : Type*} [Group G]

/-- [kallenberg2021], Proposition 28.9 (i) and (ii): a finite group `G` acts measurably on the Borel
spaces `S` and `T`, the law of `(ξ, η)` is invariant under `G`, and every `r ≠ 1` in `G` moves `η`
almost surely. Then there are measurable functions `f` and `b`, where `b` is invariant,
`b (r x, r y, t) = b (x, y, t)` everywhere, with the following property. Let `(ξ', η')` have the
same law as `(ξ, η)`, on any probability space, and let `ϑ` be uniform and independent of
`(ξ', η')`. Then the variable `ζ = b (ξ', η', ϑ)` is uniform, independent of `η'`, and satisfies
`r ξ' = f (r η', ζ)` almost surely for all `r` in `G`.

Before Theorem 8.17 the book allows extensions of the space by independent randomization variables.
Here `f` and `b` are chosen before the realization and the uniform variable. This gives one coding
for infinitely many pairs `(ξ', η')` with the same law, as needed in the proof of Theorem 28.1 (i).
The book has `S = T`. It asks that every `r ∈ G` moves `η`, which is impossible for `r = 1`, see
`Kallenberg.not_forall_ae_smul_ne`. -/
theorem exists_invariant_coding [Finite G] [MulAction G S] [MulAction G T] [MeasurableConstSMul G S] [MeasurableConstSMul G T]
    [StandardBorelSpace S] [StandardBorelSpace T] {ξ : Ω → S} {η : Ω → T} (hξ : Measurable ξ) (hη : Measurable η)
    (hinv : ∀ r : G, IdentDistrib (fun ω ↦ (r • ξ ω, r • η ω)) (fun ω ↦ (ξ ω, η ω)) P P)
    (hfree : ∀ r : G, r ≠ 1 → ∀ᵐ ω ∂P, r • η ω ≠ η ω) :
    ∃ (f : T × I → S) (b : S × T × I → I), Measurable f ∧ Measurable b ∧
      (∀ (r : G) (x : S) (y : T) (t : I), b (r • x, r • y, t) = b (x, y, t)) ∧
      ∀ {Ω' : Type w} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ' : Ω' → S} {η' : Ω' → T} {ϑ : Ω' → I},
        Measurable ξ' → Measurable η' → IdentDistrib (fun ω ↦ (ξ' ω, η' ω)) (fun ω ↦ (ξ ω, η ω)) P' P →
        Measurable ϑ → HasLaw ϑ volume P' → IndepFun ϑ (fun ω ↦ (ξ' ω, η' ω)) P' →
          HasLaw (fun ω ↦ b (ξ' ω, η' ω, ϑ ω)) volume P' ∧ IndepFun (fun ω ↦ b (ξ' ω, η' ω, ϑ ω)) η' P' ∧
            ∀ r : G, ∀ᵐ ω ∂P', r • ξ' ω = f (r • η' ω, b (ξ' ω, η' ω, ϑ ω)) := by
  exact Kallenberg.Internal.Exchangeability.exists_invariant_coding hξ hη hinv hfree

end Coding

end Kallenberg
