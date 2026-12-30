/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.ShellConditionalIndependence
public import Kallenberg.Internal.Exchangeability.IndependentFaceArrays
public import Kallenberg.Internal.Exchangeability.IndependentContractableArrays
public import Kallenberg.Internal.Exchangeability.InverseArrayCoding
public import Kallenberg.Internal.Exchangeability.ArrayCodingExtension
public import Kallenberg.Internal.Exchangeability.ContractableArrayRecursion
public import Kallenberg.Internal.Exchangeability.RecursionCounterexample

/-! # Conditional independence and inversion of coded arrays

[kallenberg2021], 28.6, 28.7, 28.12, 28.13, 28.16. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

/-- The unit interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg

/-! ### Proposition 28.6 and Corollary 28.7 -/

section Shell

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {E S : Type*} [MeasurableSpace E] [MeasurableSpace S] {d : ℕ}

/-- [kallenberg2021], Proposition 28.6 (Aldous, Hoover): for an array `X` on `ℤ₊^d` that is
separately exchangeable for the permutations of `ℕ`, the restriction `X⁺` of `X` to `ℕ^d` is
conditionally independent of the other entries of `X`, given the shell σ-field of `X⁺`. The space
`S` is any measurable space. -/
theorem condIndepField_shellField_of_isSeparatelyExchangeableOnOption [IsProbabilityMeasure P] {X : (Fin d → Option ℕ) → Ω → S}
    (hX : ∀ k, Measurable (X k)) (hexch : IsSeparatelyExchangeableOnOption X P) :
    CondIndepField (shellField fun k : Fin d → ℕ ↦ X fun i ↦ some (k i))
      (⨆ k : Fin d → ℕ, MeasurableSpace.comap (X fun i ↦ some (k i)) inferInstance)
      (⨆ (k : Fin d → Option ℕ) (_ : ∃ i, k i = none), MeasurableSpace.comap (X k) inferInstance) P := by
  exact Kallenberg.Internal.Exchangeability.condIndepField_shellField_of_isSeparatelyExchangeableOnOption hX hexch

/-- [kallenberg2021], Corollary 28.7 (i): let `ξ` be an array on `ℤ₊^d` with independent entries,
separately exchangeable under permutations on `ℕ`, and let `η_k = f (ξ̂_k)`. Then `η` has
independent entries iff, for every `k`, `η_k` is independent of `ξ̂_k \ ξ_k`, that is, of the `ξ_h`
with `h ⊂ k`, `h ≠ k`. In that case, for every set `I` of coordinates, the sub-array `η^I` is
independent of the entries of `ξ` that are not in `ξ^I`. -/
theorem iIndepFun_faceCodedArray_iff_indep {ξ : (Fin d → Option ℕ) → Ω → E} (hξ : ∀ k, Measurable (ξ k)) (hind : iIndepFun ξ P)
    (hexch : IsSeparatelyExchangeableOnOption ξ P) {f : Finset (Fin d) → (Finset (Fin d) → E) → S} (hf : ∀ J, Measurable (f J)) :
    (iIndepFun (fun k ω ↦ faceCodedArray f (fun h ↦ ξ h ω) k) P ↔
      ∀ k, Indep (MeasurableSpace.comap (fun ω ↦ faceCodedArray f (fun h ↦ ξ h ω) k) inferInstance)
        (⨆ (h : Fin d → Option ℕ) (_ : IsSubindex h k ∧ h ≠ k), MeasurableSpace.comap (ξ h) inferInstance) P) ∧
      (iIndepFun (fun k ω ↦ faceCodedArray f (fun h ↦ ξ h ω) k) P →
        ∀ J : Finset (Fin d),
          Indep (⨆ (k : Fin d → Option ℕ) (_ : presentCoords k = J),
              MeasurableSpace.comap (fun ω ↦ faceCodedArray f (fun h ↦ ξ h ω) k) inferInstance)
            (⨆ (k : Fin d → Option ℕ) (_ : presentCoords k ≠ J), MeasurableSpace.comap (ξ k) inferInstance) P) := by
  exact Kallenberg.Internal.Exchangeability.iIndepFun_faceCodedArray_iff_indep hξ hind hexch hf

/-- [kallenberg2021], Corollary 28.7 (ii): let `ξ` be a contractable array on `ℕ̃^d` with
independent entries, and let `η_J = f (ξ̂_J)`. Then `η` has independent entries iff, for every `J`,
`η_J` is independent of `ξ̂_J \ ξ_J`, that is, of the `ξ_K` with `K ⊂ J`, `K ≠ J`. In that case, for
every `k ≤ d`, the entries `η_J` with `|J| = k` are independent of the entries `ξ_J` with `|J| ≠ k`.
-/
theorem iIndepFun_codedArray_iff_indep {ξ : SetIndex ℕ d → Ω → E} (hξ : ∀ J, Measurable (ξ J)) (hind : iIndepFun ξ P)
    (hcon : IsContractableOnSets ξ P) {f : CodingFamily E S} (hf : ∀ n, Measurable (f n)) :
    (iIndepFun (fun (J : SetIndex ℕ d) ω ↦ f.codedArray (fun K ↦ ξ K ω) J) P ↔
      ∀ J : SetIndex ℕ d, Indep (MeasurableSpace.comap (fun ω ↦ f.codedArray (fun K ↦ ξ K ω) J) inferInstance)
        (⨆ (K : SetIndex ℕ d) (_ : K.1 ⊂ J.1), MeasurableSpace.comap (ξ K) inferInstance) P) ∧
      (iIndepFun (fun (J : SetIndex ℕ d) ω ↦ f.codedArray (fun K ↦ ξ K ω) J) P →
        ∀ k ≤ d,
          Indep (⨆ (J : SetIndex ℕ d) (_ : J.1.card = k),
              MeasurableSpace.comap (fun ω ↦ f.codedArray (fun K ↦ ξ K ω) J) inferInstance)
            (⨆ (J : SetIndex ℕ d) (_ : J.1.card ≠ k), MeasurableSpace.comap (ξ J) inferInstance) P) := by
  exact Kallenberg.Internal.Exchangeability.iIndepFun_codedArray_iff_indep hξ hind hcon hf

end Shell

/-! ### Proposition 28.12 and Lemma 28.13 -/

section Inversion

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {E : Type w} [MeasurableSpace E] [StandardBorelSpace E] {S : Type v} [MeasurableSpace S]
  {d : ℕ}

/-- [kallenberg2021], Proposition 28.12 (i): let `ξ` be a contractable array on `ℕ̃^d` with
independent entries in a Borel space, and suppose that the array `η_J = f (ξ̂_J)` has independent
entries. Then there are measurable functions `g` and `h` such that, for every U-array `ϑ` on `ℕ̃^d`
independent of `ξ`, the variables `ζ_J = g (ξ̂_J, ϑ_J)` form a U-array independent of `η`, and
`ξ_J = h (η̂_J, ζ̂_J)` almost surely for every `J`. The functions are chosen before `ϑ`. Here `g t`
is a coding function for each value `t` of `ϑ_J`. Only the space of `ξ` has to be Borel. If the
given space carries no such `ϑ`, see `exists_extension_inverse_coding`. -/
theorem exists_measurable_inverse_coding {ξ : SetIndex ℕ d → Ω → E} (hξ : ∀ J, Measurable (ξ J)) (hcon : IsContractableOnSets ξ P)
    (hind : iIndepFun ξ P) {f : CodingFamily E S} (hf : ∀ n, Measurable (f n))
    (hη : iIndepFun (fun (J : SetIndex ℕ d) ω ↦ f.codedArray (fun K ↦ ξ K ω) J) P) :
    ∃ (g : I → CodingFamily E I) (h : CodingFamily (S × I) E),
      (∀ n, Measurable fun t : I × (Finset (Fin n) → E) ↦ g t.1 n t.2) ∧ (∀ n, Measurable (h n)) ∧
        ∀ ϑ : SetIndex ℕ d → Ω → I, IsUniformFamily ϑ P → IndepFun (fun ω J ↦ ϑ J ω) (fun ω J ↦ ξ J ω) P →
          let η : SetIndex ℕ d → Ω → S := fun J ω ↦ f.codedArray (fun K ↦ ξ K ω) J
          let ζ : SetIndex ℕ d → Ω → I := fun J ω ↦ (g (ϑ J ω)).codedArray (fun K ↦ ξ K ω) J
          IsUniformFamily ζ P ∧ IndepFun (fun ω J ↦ ζ J ω) (fun ω J ↦ η J ω) P ∧
            ∀ J, ∀ᵐ ω ∂P, ξ J ω = h.codedArray (fun K ↦ (η K ω, ζ K ω)) J := by
  exact Kallenberg.Internal.Exchangeability.exists_measurable_inverse_coding hξ hcon hind hf hη

/-- [kallenberg2021], Proposition 28.12 (ii): if the function `f` is symmetric, the functions `g`
and `h` of part (i) can be chosen symmetric. For `g` this means that `g (x, t)` does not change
under the permutations of the positions, for every value `t` of `ϑ_J`. -/
theorem exists_isSymmetric_inverse_coding {ξ : SetIndex ℕ d → Ω → E} (hξ : ∀ J, Measurable (ξ J)) (hcon : IsContractableOnSets ξ P)
    (hind : iIndepFun ξ P) {f : CodingFamily E S} (hf : ∀ n, Measurable (f n)) (hsymm : f.IsSymmetric)
    (hη : iIndepFun (fun (J : SetIndex ℕ d) ω ↦ f.codedArray (fun K ↦ ξ K ω) J) P) :
    ∃ (g : I → CodingFamily E I) (h : CodingFamily (S × I) E),
      (∀ n, Measurable fun t : I × (Finset (Fin n) → E) ↦ g t.1 n t.2) ∧ (∀ n, Measurable (h n)) ∧ (∀ t, (g t).IsSymmetric) ∧ h.IsSymmetric ∧
        ∀ ϑ : SetIndex ℕ d → Ω → I, IsUniformFamily ϑ P → IndepFun (fun ω J ↦ ϑ J ω) (fun ω J ↦ ξ J ω) P →
          let η : SetIndex ℕ d → Ω → S := fun J ω ↦ f.codedArray (fun K ↦ ξ K ω) J
          let ζ : SetIndex ℕ d → Ω → I := fun J ω ↦ (g (ϑ J ω)).codedArray (fun K ↦ ξ K ω) J
          IsUniformFamily ζ P ∧ IndepFun (fun ω J ↦ ζ J ω) (fun ω J ↦ η J ω) P ∧
            ∀ J, ∀ᵐ ω ∂P, ξ J ω = h.codedArray (fun K ↦ (η K ω, ζ K ω)) J := by
  exact Kallenberg.Internal.Exchangeability.exists_isSymmetric_inverse_coding hξ hcon hind hf hsymm hη

/-- [kallenberg2021], Proposition 28.12, on an extension of the probability space: there is always
an extension with a U-array `ζ` independent of `η` and `ξ_J = h (η̂_J, ζ̂_J)` almost surely, with
`h` symmetric if `f` is. This is what the proposition says when the given space carries no U-array
`ϑ` independent of `ξ`. -/
theorem exists_extension_inverse_coding {ξ : SetIndex ℕ d → Ω → E} (hξ : ∀ J, Measurable (ξ J)) (hcon : IsContractableOnSets ξ P)
    (hind : iIndepFun ξ P) {f : CodingFamily E S} (hf : ∀ n, Measurable (f n))
    (hη : iIndepFun (fun (J : SetIndex ℕ d) ω ↦ f.codedArray (fun K ↦ ξ K ω) J) P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (h : CodingFamily (S × I) E) (ζ : SetIndex ℕ d → Ω' → I),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, Measurable (h n)) ∧ (f.IsSymmetric → h.IsSymmetric) ∧
        IsUniformFamily ζ P' ∧ IndepFun (fun ω J ↦ ζ J ω) (fun ω J ↦ f.codedArray (fun K ↦ ξ K (π ω)) J) P' ∧
          ∀ J, ∀ᵐ ω ∂P', ξ J (π ω) = h.codedArray (fun K ↦ (f.codedArray (fun L ↦ ξ L (π ω)) K, ζ K ω)) J := by
  exact Kallenberg.Internal.Exchangeability.exists_extension_inverse_coding hξ hcon hind hf hη

/-- [kallenberg2021], Lemma 28.13: suppose that all the contractable arrays on `ℕ̃^d` are
representable; it is enough to suppose it for the laws of arrays with values in `[0, 1]`. Let
`(X, ξ)` be a contractable array on `ℕ̃^d`, with values in Borel spaces, where `ξ` has independent
entries. Then on an extension of the probability space there are a coding function `f` and a U-array
`η` independent of `ξ` with `X_J = f (ξ̂_J, η̂_J)` almost surely for every `J`. -/
theorem exists_extension_coding_of_iIndepFun [StandardBorelSpace S]
    (hrep : ∀ Q : Measure (SetIndex ℕ d → I), IsProbabilityMeasure Q →
      IsContractableOnSets (fun J (x : SetIndex ℕ d → I) ↦ x J) Q → HasUniformCodingOnSets (fun J (x : SetIndex ℕ d → I) ↦ x J) Q)
    {X : SetIndex ℕ d → Ω → S} (hX : ∀ J, Measurable (X J)) {ξ : SetIndex ℕ d → Ω → E} (hξ : ∀ J, Measurable (ξ J))
    (hcon : IsContractableOnSets (fun J ω ↦ (X J ω, ξ J ω)) P) (hind : iIndepFun ξ P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : CodingFamily (E × I) S) (η : SetIndex ℕ d → Ω' → I),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, Measurable (f n)) ∧ IsUniformFamily η P' ∧
        IndepFun (fun ω J ↦ η J ω) (fun ω J ↦ ξ J (π ω)) P' ∧
          ∀ J, ∀ᵐ ω ∂P', X J (π ω) = f.codedArray (fun K ↦ (ξ K (π ω), η K ω)) J := by
  exact Kallenberg.Internal.Exchangeability.exists_extension_coding_of_iIndepFun hrep hX hξ hcon hind

end Inversion

/-! ### Lemma 28.16 -/

section Recursion

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- [kallenberg2021], Lemma 28.16, where the book's `d ≥ 1` is `d + 1`: suppose that all the
contractable arrays on `ℕ̃^d` are representable; it is enough to suppose it for the laws of arrays
with values in `[0, 1]`. Let `X` be a contractable array on `ℕ̃^(d+1)` with values in a Borel space.
Then on an extension of the probability space there is a U-array `η` on `ℕ̃^d` such that the pair
`(X, η)` is contractable, `X_∅` is a measurable function of `η_∅`, and for every `n` the array
`X^n`, made of the `X_K` where `K` has the smallest element `n`, is conditionally independent of all
the other entries of `X` and of `η`, given the `η_K` with `K ⊂ {n, n + 1, …}`. Given only the `η_K`
with `K ⊂ {n + 1, n + 2, …}` this can fail for `d + 1 = 2`, see
`not_exists_condIndepField_forall_lt_max`. -/
theorem exists_extension_condIndepField_isLeast_of_forall_hasUniformCodingOnSets [IsProbabilityMeasure P] {S : Type v} [MeasurableSpace S]
    [StandardBorelSpace S] {d : ℕ}
    (hrep : ∀ Q : Measure (SetIndex ℕ d → I), IsProbabilityMeasure Q →
      IsContractableOnSets (fun J (x : SetIndex ℕ d → I) ↦ x J) Q → HasUniformCodingOnSets (fun J (x : SetIndex ℕ d → I) ↦ x J) Q)
    {X : SetIndex ℕ (d + 1 : ℕ) → Ω → S} (hX : ∀ J, Measurable (X J)) (hcon : IsContractableOnSets X P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (η : SetIndex ℕ d → Ω' → I),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsUniformFamily η P' ∧
        IsContractableOnSetsPair (fun J ω ↦ X J (π ω)) η P' ∧
          (∃ φ : I → S, Measurable φ ∧ ∀ ω : Ω', X .empty (π ω) = φ (η .empty ω)) ∧
            ∀ n : ℕ, CondIndepField
              (⨆ (K : SetIndex ℕ d) (_ : ∀ j ∈ K.1, n ≤ j), MeasurableSpace.comap (η K) inferInstance)
              (⨆ (K : SetIndex ℕ (d + 1 : ℕ)) (_ : IsLeast (K.1 : Set ℕ) n), MeasurableSpace.comap (fun ω ↦ X K (π ω)) inferInstance)
              ((⨆ (K : SetIndex ℕ (d + 1 : ℕ)) (_ : ¬ IsLeast (K.1 : Set ℕ) n), MeasurableSpace.comap (fun ω ↦ X K (π ω)) inferInstance) ⊔
                ⨆ K : SetIndex ℕ d, MeasurableSpace.comap (η K) inferInstance) P' := by
  exact Kallenberg.Internal.Exchangeability.exists_extension_condIndepField_isLeast_of_forall_hasUniformCodingOnSets hrep hX hcon

/-- [kallenberg2021], Lemma 28.16, the reading with `K ⊂ {n + 1, n + 2, …}` does not hold for
`d = 2`: for a U-sequence `ξ`, let `X_J = ξ_{max J}` and `X_∅ = 0`. This array is contractable, see
`isContractableOnSets_max_and_not_isExchangeableOnSets`, but on no extension of the probability
space is there a U-array `η` on `ℕ̃¹` such that `(X, η)` is contractable and, for every `n`, the
array `X^n` is conditionally independent of the other entries of `X` and of `η`, given the `η_K`
with `K ⊂ {n + 1, n + 2, …}`. Indeed `X_{1}` is in `X^1` and is equal to `X_{0, 1}`, which is not;
so `ξ_1` would be a function of `η_∅, η_{2}, η_{3}, …`, and then of `η_∅` only. -/
theorem not_exists_condIndepField_forall_lt_max {ξ : ℕ → Ω → I} (hξ : IsUniformFamily ξ P) :
    let X : SetIndex ℕ (2 : ℕ) → Ω → I := fun J ω ↦ if h : J.1.Nonempty then ξ (J.1.max' h) ω else 0
    ¬ ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (η : SetIndex ℕ (1 : ℕ) → Ω' → I),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsUniformFamily η P' ∧
        IsContractableOnSetsPair (fun J ω ↦ X J (π ω)) η P' ∧
          ∀ n : ℕ, CondIndepField
            (⨆ (K : SetIndex ℕ (1 : ℕ)) (_ : ∀ j ∈ K.1, n < j), MeasurableSpace.comap (η K) inferInstance)
            (⨆ (K : SetIndex ℕ (2 : ℕ)) (_ : IsLeast (K.1 : Set ℕ) n), MeasurableSpace.comap (fun ω ↦ X K (π ω)) inferInstance)
            ((⨆ (K : SetIndex ℕ (2 : ℕ)) (_ : ¬ IsLeast (K.1 : Set ℕ) n), MeasurableSpace.comap (fun ω ↦ X K (π ω)) inferInstance) ⊔
              ⨆ K : SetIndex ℕ (1 : ℕ), MeasurableSpace.comap (η K) inferInstance) P' := by
  exact Kallenberg.Internal.Exchangeability.not_exists_condIndepField_forall_lt_max hξ

end Recursion

end Kallenberg

