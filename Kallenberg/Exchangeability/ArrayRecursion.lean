/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsArray
public import Kallenberg.Internal.Exchangeability.ArrayCodingInduction
public import Kallenberg.Internal.Exchangeability.JointArrayRepresentation

/-! # The induction step for jointly exchangeable arrays

[kallenberg2021], 28.14. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u v w

namespace Kallenberg

/-! ### Lemma 28.14 -/

section Recursion

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type v} [MeasurableSpace S]
  [StandardBorelSpace S] {d : ℕ}

/-- [kallenberg2021], Lemma 28.14, where the book's `d ≥ 1` is `d + 1`. Suppose that all the jointly
exchangeable arrays on `ℕ̂^(d)` are representable; it is enough to suppose it for the laws of arrays
with values in `[0, 1]`. Let `X` be a jointly exchangeable array on `ℕ̂^(d+1)`, with values in a
Borel space. Then on an extension of the probability space there are a coding function `f` and a
U-array `ξ` on `ℕ̃^d` such that `X_k = f (ξ̂_k)` almost surely for the sequences `k` of at most `d`
indices, the pair `(X, ξ)` is jointly exchangeable, and for every sequence `k` of `d + 1` indices
the variables `X_h` with `h̃ = k̃` are conditionally independent of the other entries of `X` and of
`ξ`, given the variables `ξ_J` with `J ⊂ k̃`. -/
theorem exists_extension_coding_castLE_of_forall_hasUniformCoding
    (hrep : ∀ Q : Measure (TupleIndex ℕ d → I), IsProbabilityMeasure Q →
      IsJointlyExchangeable (fun k (x : TupleIndex ℕ d → I) ↦ x k) Q → HasUniformCoding (fun k (x : TupleIndex ℕ d → I) ↦ x k) Q)
    {X : TupleIndex ℕ (d + 1 : ℕ) → Ω → S} (hX : ∀ k, Measurable (X k)) (hexch : IsJointlyExchangeable X P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : CodingFamily I S) (ξ : SetIndex ℕ d → Ω' → I),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, Measurable (f n)) ∧ IsUniformFamily ξ P' ∧
        (∀ k : TupleIndex ℕ d, ∀ᵐ ω ∂P',
          X (k.castLE (Nat.cast_le.2 d.le_succ)) (π ω) = f k.length (arrayHat (fun J ↦ ξ J ω) k)) ∧
        (∀ p : Equiv.Perm ℕ,
          IdentDistrib (fun ω ↦ (fun k ↦ X (k.map p.toEmbedding) (π ω), fun J ↦ ξ (J.map p.toEmbedding) ω))
            (fun ω ↦ (fun k ↦ X k (π ω), fun J ↦ ξ J ω)) P' P') ∧
        ∀ k : Fin (d + 1) ↪ ℕ,
          CondIndepField
            (⨆ (J : SetIndex ℕ d) (_ : J.1 ⊆ Finset.univ.map k), MeasurableSpace.comap (ξ J) inferInstance)
            (⨆ (h : TupleIndex ℕ (d + 1 : ℕ)) (_ : h.toSetIndex.1 = Finset.univ.map k),
              MeasurableSpace.comap (fun ω ↦ X h (π ω)) inferInstance)
            ((⨆ (h : TupleIndex ℕ (d + 1 : ℕ)) (_ : h.toSetIndex.1 ≠ Finset.univ.map k),
              MeasurableSpace.comap (fun ω ↦ X h (π ω)) inferInstance) ⊔
              ⨆ J : SetIndex ℕ d, MeasurableSpace.comap (ξ J) inferInstance) P' := by
  exact Kallenberg.Internal.Exchangeability.exists_extension_coding_castLE_of_forall_hasUniformCoding hrep hX hexch

/-- The hypothesis of Lemma 28.14 holds for every `d`: this is Theorem 28.1 (i), for the law of the
array. The conclusion of the lemma is therefore true without this hypothesis; the lemma keeps it
because it is the induction step in the proof of the theorem. -/
theorem hasUniformCoding_of_isJointlyExchangeable {X : TupleIndex ℕ d → Ω → S} (hX : ∀ k, Measurable (X k))
    (hexch : IsJointlyExchangeable X P) : HasUniformCoding X P := by
  exact Kallenberg.Internal.Exchangeability.hasUniformCoding_of_isJointlyExchangeable hX hexch

end Recursion

end Kallenberg

