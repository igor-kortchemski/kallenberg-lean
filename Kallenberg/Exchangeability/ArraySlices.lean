/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsArray
public import Kallenberg.Internal.Exchangeability.SliceIndexSets
public import Kallenberg.Internal.Exchangeability.SmallestIndexSlices

/-! # Slices of contractable arrays

[kallenberg2021], 28.15. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u v w

namespace Kallenberg

/-! ### Lemma 28.15 -/

section KeyConstruction

/-- Check of `consShift`: the sets `{n} ∪ (J + n)` are the nonempty finite sets of indices, each
obtained once; `n` is the smallest element. -/
theorem existsUnique_eq_consShift_iff_nonempty (K : Finset ℕ) :
    (∃! t : ℕ × Finset ℕ, K = consShift t.1 t.2) ↔ K.Nonempty := by
  exact Kallenberg.Internal.Exchangeability.existsUnique_eq_consShift_iff_nonempty K

/-- Check of `NegativeSet` and `negativeSlice`: a finite set of integers with a negative element is
`K' ∪ J` for one nonempty finite set `K'` of negative integers and one finite set `J` of integers
`≥ 0`. So the `Y_J` contain exactly the entries of `X` at these sets, each one once. -/
theorem existsUnique_eq_union_iff_exists_lt_zero (K : Finset ℤ) :
    (∃! t : NegativeSet × Finset ℕ, K = t.1.1 ∪ t.2.map Nat.castEmbedding) ↔ ∃ k ∈ K, k < 0 := by
  exact Kallenberg.Internal.Exchangeability.existsUnique_eq_union_iff_exists_lt_zero K

/-- The element `n` is the smallest one of the set `{n} ∪ (J + n)`. -/
theorem isLeast_consShift (n : ℕ) (J : Finset ℕ) : IsLeast (consShift n J : Set ℕ) n := by
  exact Kallenberg.Internal.Exchangeability.isLeast_consShift n J

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], Lemma 28.15: let `X` be a contractable array on the set `ℤ̃` of all the finite
sets of integers. For the sets `J` of indices in `ℕ`, let `Y_J`, `X^n_J` and `Y^n_J` be the arrays
`negativeSlice`, `minSlice` and `minNegativeSlice`. Then the pair `(X, Y)` on `ℕ̃` is contractable,
all the pairs `(X^n, Y^n)` are contractable and have the same law, and `X^n` is conditionally
independent of the other entries of `X`, given `Y^n`. The other entries of `X` are all the `X_K`,
`K` a finite set of integers, that are not in `X^n`; this includes `X_∅` and the sets with negative
elements. -/
theorem isContractableOnSets_and_condIndepField_minSlice {X : Finset ℤ → Ω → S} (hX : ∀ K, Measurable (X K))
    (hcon : IsContractableOnSets (fun K : SetIndex ℤ ⊤ ↦ X K) P) :
    IsContractableOnSets (fun (J : SetIndex ℕ ⊤) ω ↦ (X (J.1.map Nat.castEmbedding) ω, negativeSlice X J ω)) P ∧
      (∀ n, IsContractableOnSets (fun (J : SetIndex ℕ ⊤) ω ↦ (minSlice X n J ω, minNegativeSlice X n J ω)) P) ∧
      (∀ n n', IdentDistrib (fun ω (J : Finset ℕ) ↦ (minSlice X n J ω, minNegativeSlice X n J ω))
        (fun ω (J : Finset ℕ) ↦ (minSlice X n' J ω, minNegativeSlice X n' J ω)) P P) ∧
      ∀ n, CondIndepField (⨆ J : Finset ℕ, MeasurableSpace.comap (minNegativeSlice X n J) inferInstance)
        (⨆ J : Finset ℕ, MeasurableSpace.comap (minSlice X n J) inferInstance)
        (⨆ (K : Finset ℤ) (_ : ∀ J : Finset ℕ, K ≠ (consShift n J).map Nat.castEmbedding),
          MeasurableSpace.comap (X K) inferInstance) P := by
  exact Kallenberg.Internal.Exchangeability.isContractableOnSets_and_condIndepField_minSlice hX hcon

end KeyConstruction

end Kallenberg

