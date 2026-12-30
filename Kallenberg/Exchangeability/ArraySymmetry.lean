/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsArray
public import Kallenberg.Internal.Exchangeability.ExchangeabilityChecks
public import Kallenberg.Internal.Exchangeability.ContractableArraySymmetry
public import Kallenberg.Internal.Exchangeability.ArrayRepresentationInLaw

/-! # Symmetries of arrays

[kallenberg2021], 28.1. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u v w

namespace Kallenberg

/-! ### Checks of the symmetries of arrays -/

section SymmetryChecks

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {T : Type*} {S : Type v} [MeasurableSpace S] {d : ℕ∞}

/-- Check of `IsJointlyExchangeable`: the array has the same law after every permutation of `T`. -/
theorem isJointlyExchangeable_iff_forall_perm {X : TupleIndex T d → Ω → S} :
    IsJointlyExchangeable X P ↔
      ∀ p : Equiv.Perm T, IdentDistrib (fun ω k ↦ X (k.map p.toEmbedding) ω) (fun ω k ↦ X k ω) P P := by
  exact Kallenberg.Internal.Exchangeability.isJointlyExchangeable_iff_forall_perm

/-- Comparison of `IsJointlyExchangeable` with `IsExchangeable`, for the sequences of one index: if
`X` is jointly exchangeable, the family `(X_{(t)})_t` is exchangeable. -/
theorem isExchangeable_of_isJointlyExchangeable {X : TupleIndex T (1 : ℕ) → Ω → S} (hX : IsJointlyExchangeable X P) :
    IsExchangeable (fun t : T ↦ X ⟨1, le_rfl, ⟨fun _ ↦ t, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩) P := by
  exact Kallenberg.Internal.Exchangeability.isExchangeable_of_isJointlyExchangeable hX

/-- Comparison of `IsSeparatelyExchangeable`, for two coordinates, with the invariance of an array
on `T × T` under pairs of permutations. -/
theorem isSeparatelyExchangeable_fin_two_iff_isInvariantInLaw {X : T × T → Ω → S} :
    IsSeparatelyExchangeable (fun k : Fin 2 → T ↦ X (k 0, k 1)) P ↔
      IsInvariantInLaw X (Set.range fun (p : Equiv.Perm T × Equiv.Perm T) (t : T × T) ↦ (p.1 t.1, p.2 t.2)) P := by
  exact Kallenberg.Internal.Exchangeability.isSeparatelyExchangeable_fin_two_iff_isInvariantInLaw

/-- [kallenberg2021], before Theorem 28.1: a separately exchangeable array is jointly exchangeable.
Here the array is restricted to the sequences of `n` distinct indices, for `ι = Fin n`. -/
theorem isInvariantInLaw_embedding_of_isSeparatelyExchangeable {n : ℕ} {X : (Fin n → T) → Ω → S} (hX : IsSeparatelyExchangeable X P) :
    IsInvariantInLaw (fun k : Fin n ↪ T ↦ X k)
      (Set.range fun (p : Equiv.Perm T) (k : Fin n ↪ T) ↦ k.trans p.toEmbedding) P := by
  exact Kallenberg.Internal.Exchangeability.isInvariantInLaw_embedding_of_isSeparatelyExchangeable hX

/-- Check of `IsContractableOnSets`, for `T = ℕ`: the law is invariant under the infinite
subsequences. This is the definition of the book. -/
theorem isContractableOnSets_iff_forall_orderEmbedding [IsProbabilityMeasure P] {X : SetIndex ℕ d → Ω → S} :
    IsContractableOnSets X P ↔
      ∀ p : ℕ ↪o ℕ, IdentDistrib (fun ω J ↦ X (J.map p.toEmbedding) ω) (fun ω J ↦ X J ω) P P := by
  exact Kallenberg.Internal.Exchangeability.isContractableOnSets_iff_forall_orderEmbedding

/-- Comparison of `IsContractableOnSets` with `IsContractable`, for the sets of one element. -/
theorem isContractable_of_isContractableOnSets [Preorder T] {X : SetIndex T (1 : ℕ) → Ω → S} (hX : IsContractableOnSets X P) :
    IsContractable (fun t : T ↦ X ⟨{t}, by simp⟩) P := by
  exact Kallenberg.Internal.Exchangeability.isContractable_of_isContractableOnSets hX

/-- An exchangeable array on `T̃^d` is contractable. -/
theorem isContractableOnSets_of_isExchangeableOnSets [LinearOrder T] {X : SetIndex T d → Ω → S} (hX : IsExchangeableOnSets X P) :
    IsContractableOnSets X P := by
  exact Kallenberg.Internal.Exchangeability.isContractableOnSets_of_isExchangeableOnSets hX

/-- [kallenberg2021], Theorem 28.1 (ii), the easy direction: the restriction of a jointly
exchangeable array to the increasing sequences is contractable. -/
theorem isContractableOnSets_of_isJointlyExchangeable [LinearOrder T] {X : TupleIndex T d → Ω → S} (hX : IsJointlyExchangeable X P) :
    IsContractableOnSets (fun J : SetIndex T d ↦ X J.toTupleIndex) P := by
  exact Kallenberg.Internal.Exchangeability.isContractableOnSets_of_isJointlyExchangeable hX

/-- Check of the difference between the two symmetries on `ℕ̃²`: for a U-sequence `ξ`, the array
`X_J = ξ_{max J}`, with `X_∅ = 0`, is contractable and not exchangeable. -/
theorem isContractableOnSets_max_and_not_isExchangeableOnSets {ξ : ℕ → Ω → I} (hξ : IsUniformFamily ξ P) :
    IsContractableOnSets (fun (J : SetIndex ℕ (2 : ℕ)) ω ↦ if h : J.1.Nonempty then ξ (J.1.max' h) ω else 0) P ∧
      ¬ IsExchangeableOnSets (fun (J : SetIndex ℕ (2 : ℕ)) ω ↦ if h : J.1.Nonempty then ξ (J.1.max' h) ω else 0) P := by
  exact Kallenberg.Internal.Exchangeability.isContractableOnSets_max_and_not_isExchangeableOnSets hξ

/-- Check of `HasUniformCoding`: an array with values in a Borel space is representable iff on an
extension of the probability space there are a coding function `f` and a U-array `ξ` with
`X_k = f (ξ̂_k)` almost surely, for every `k`. -/
theorem hasUniformCoding_iff_exists_extension [IsProbabilityMeasure P] [Countable T] [StandardBorelSpace S]
    {X : TupleIndex T d → Ω → S} (hX : ∀ k, Measurable (X k)) :
    HasUniformCoding X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : CodingFamily I S) (ξ : SetIndex T d → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, Measurable (f n)) ∧
          IsUniformFamily ξ P' ∧ ∀ k, ∀ᵐ ω ∂P', X k (π ω) = f k.length (arrayHat (fun J ↦ ξ J ω) k) := by
  exact Kallenberg.Internal.Exchangeability.hasUniformCoding_iff_exists_extension hX

end SymmetryChecks

end Kallenberg

