/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.ENat.Basic
public import Kallenberg.Conditioning.Definitions
public import Kallenberg.Exchangeability.Definitions

/-! # Indices, coding functions and symmetries of arrays

[kallenberg2021], Chapter 28. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u v w

/-! ### Definitions -/

namespace ProbabilityTheory

/-! #### Index sets -/

section Index

variable {T T' : Type*} {d d' : ℕ∞}

/-- [kallenberg2021], before Theorem 28.1: the index set `T̂^(d)` of the finite sequences of at most
`d` distinct elements of `T`. The empty sequence is allowed. For `d = ⊤` the length is not bounded.
A sequence of exactly `n` elements is an embedding `Fin n ↪ T`. -/
structure TupleIndex (T : Type*) (d : ℕ∞) where
  /-- The number of elements of the sequence. -/
  length : ℕ
  length_le : (length : ℕ∞) ≤ d
  /-- The sequence itself. -/
  toEmbedding : Fin length ↪ T

/-- [kallenberg2021], before Theorem 28.1: the index set `T̃^d` of the subsets of `T` with at most
`d` elements. The empty set is allowed. For `d = ⊤` this is the set `T̃` of all the finite subsets.
-/
abbrev SetIndex (T : Type*) (d : ℕ∞) : Type _ := {J : Finset T // (J.card : ℕ∞) ≤ d}

/-- The image `(p (k 0), p (k 1), …)` of a sequence `k` under an injective map `p`. -/
def TupleIndex.map (p : T ↪ T') (k : TupleIndex T d) : TupleIndex T' d :=
  ⟨k.length, k.length_le, k.toEmbedding.trans p⟩

/-- The image `{p j ; j ∈ J}` of a finite set `J` under an injective map `p`. -/
def SetIndex.map (p : T ↪ T') (J : SetIndex T d) : SetIndex T' d :=
  ⟨J.1.map p, by simpa using J.2⟩

/-- [kallenberg2021], before Theorem 28.1: the set `k̃` of the components of the sequence `k`. -/
def TupleIndex.toSetIndex (k : TupleIndex T d) : SetIndex T d :=
  ⟨Finset.univ.map k.toEmbedding, by simpa using k.length_le⟩

/-- [kallenberg2021], before Theorem 28.1: a finite set `J` seen as the sequence of its elements in
increasing order. -/
def SetIndex.toTupleIndex [LinearOrder T] (J : SetIndex T d) : TupleIndex T d :=
  ⟨J.1.card, J.2, (J.1.orderEmbOfFin rfl).toEmbedding⟩

/-- A sequence of at most `d` elements seen as a sequence of at most `d'` elements, for `d ≤ d'`. -/
def TupleIndex.castLE (h : d ≤ d') (k : TupleIndex T d) : TupleIndex T d' :=
  ⟨k.length, k.length_le.trans h, k.toEmbedding⟩

end Index

/-! #### Hats and coding functions -/

section Coding

variable {T E F S : Type*} {d : ℕ∞}

/-- [kallenberg2021], before Theorem 28.1: the family `x̂_k = (x_{h̃} ; h ⊂ k)` of the entries of
the array `x` on the subsets of `k`. A sub-sequence `h` of `k` is given by the set `A` of its
positions in `k`, so that the order of `k` is kept: the entry `A` of `x̂_k` is `x` at the set
`{k a ; a ∈ A}`. For a set `J`, the book's `x̂_J` is `arrayHat x J.toTupleIndex`. -/
def arrayHat (x : SetIndex T d → E) (k : TupleIndex T d) : Finset (Fin k.length) → E :=
  fun A ↦ x ⟨A.map k.toEmbedding, le_trans (by simpa using Finset.card_le_univ A) k.length_le⟩

/-- [kallenberg2021], Corollary 28.2: the family `x̂_k` for an array `x` whose index has a
coordinate `i ∈ ι` that may be absent (`none`). The book writes `ℕ̂^d`, or `ℤ₊^d` with `0` for
"absent". The entry `A` of `x̂_k` is `x` at the index that keeps the coordinates in `A` and forgets
the others. Unlike in `arrayHat`, the entries for the row `i` and for the column `i` are different
entries of `x`. -/
def separateHat {ι : Type*} [DecidableEq ι] (x : (ι → Option T) → E) (k : ι → Option T) : Finset ι → E :=
  fun A ↦ x fun i ↦ if i ∈ A then k i else none

/-- [kallenberg2021], Theorem 28.1: a coding function `f`, that is, one function `f m` for each
number `m` of indices, whose argument is indexed by the subsets of the `m` positions. Only the `f m`
with `m ≤ d` matter for an array on `T̂^(d)`. -/
abbrev CodingFamily (E S : Type*) : Type _ := (m : ℕ) → (Finset (Fin m) → E) → S

/-- [kallenberg2021], before Lemma 28.11: the function `f̂`, defined by
`f̂ (x_I ; I ⊂ {1, …, m}) = (f (x_{J ∘ I} ; I) ; J ⊂ {1, …, m})`. Here `J ∘ I` is the set of the
elements of `J` whose rank in `J` is in `I`. -/
def CodingFamily.hat (f : CodingFamily E S) (m : ℕ) (x : Finset (Fin m) → E) : Finset (Fin m) → S :=
  fun J ↦ f J.card fun A ↦ x (A.map (J.orderEmbOfFin rfl).toEmbedding)

/-- [kallenberg2021], Lemma 28.11 (iii): the composition `f ∘ ĝ` of two coding functions. -/
def CodingFamily.comp (f : CodingFamily F S) (g : CodingFamily E F) : CodingFamily E S :=
  fun m x ↦ f m (g.hat m x)

/-- [kallenberg2021], Theorem 28.1 (iii) and Lemma 28.11: the coding function `f` is symmetric if a
permutation of the `m` positions does not change its value. The permutation acts on the subsets of
the positions, not on the `2^m` arguments arbitrarily. -/
def CodingFamily.IsSymmetric (f : CodingFamily E S) : Prop :=
  ∀ (m : ℕ) (p : Equiv.Perm (Fin m)) (x : Finset (Fin m) → E), f m (fun A ↦ x (A.map p.toEmbedding)) = f m x

end Coding

/-! #### Symmetries of arrays -/

section Symmetries

variable {Ω : Type*} {m : MeasurableSpace Ω} {T S : Type*} [MeasurableSpace S] {d : ℕ∞}

/-- [kallenberg2021], formula (1) of Chapter 28: an array on `T̂^(d)` is jointly exchangeable if its
law is invariant when one permutation of `T` is applied to all the indices. -/
def IsJointlyExchangeable (X : TupleIndex T d → Ω → S) (P : Measure Ω) : Prop :=
  IsInvariantInLaw X (Set.range fun (p : Equiv.Perm T) (k : TupleIndex T d) ↦ k.map p.toEmbedding) P

/-- [kallenberg2021], before Theorem 28.1: an array on `ι → T`, the book's `ℕ^d`, is separately
exchangeable if its law is invariant when a permutation is applied to each coordinate, with possibly
different permutations. -/
def IsSeparatelyExchangeable {ι : Type*} (X : (ι → T) → Ω → S) (P : Measure Ω) : Prop :=
  IsInvariantInLaw X (Set.range fun (p : ι → Equiv.Perm T) (k : ι → T) (i : ι) ↦ p i (k i)) P

/-- [kallenberg2021], Theorem 28.1 (iii): an array on `T̃^d` is exchangeable if its law is invariant
under the permutations of `T`. -/
def IsExchangeableOnSets (X : SetIndex T d → Ω → S) (P : Measure Ω) : Prop :=
  IsInvariantInLaw X (Set.range fun (p : Equiv.Perm T) (J : SetIndex T d) ↦ J.map p.toEmbedding) P

/-- [kallenberg2021], before Theorem 28.1: an array on `T̃^d` is contractable if for every `n` its
restrictions to the subsets of `{k 0 < ⋯ < k (n - 1)}` have the same law for all the increasing
sequences `k` of length `n`. For `T = ℕ` this is the invariance under the infinite subsequences, see
`isContractableOnSets_iff_forall_orderEmbedding`. -/
def IsContractableOnSets [Preorder T] (X : SetIndex T d → Ω → S) (P : Measure Ω) : Prop :=
  ∀ n : ℕ, IsInvariantInLaw X (Set.range fun (p : Fin n ↪o T) (J : SetIndex (Fin n) d) ↦ J.map p.toEmbedding) P

/-- [kallenberg2021], before Lemma 28.13: an array on `T̂^(d)` is representable if it can be
represented as in Theorem 28.1 (i). This is a property of its law: the array has the law of
`(f (ξ̂_k))_k` for some coding function `f`, where `ξ` is the canonical U-array on `T̃^d`. On an
extension of the space the equality in law becomes an almost sure equality, see
`hasUniformCoding_iff_exists_extension`. The array is required to be almost everywhere measurable,
since `Measure.map` has an arbitrary value otherwise. -/
def HasUniformCoding (X : TupleIndex T d → Ω → S) (P : Measure Ω) : Prop :=
  AEMeasurable (fun ω k ↦ X k ω) P ∧ ∃ f : CodingFamily I S, (∀ n, Measurable (f n)) ∧
    P.map (fun ω k ↦ X k ω) =
      (Measure.infinitePi fun _ : SetIndex T d ↦ (volume : Measure I)).map fun x k ↦ f k.length (arrayHat x k)

end Symmetries

/-! #### The slices of an array on the finite sets of integers -/

section Slices

variable {Ω S : Type*}

/-- [kallenberg2021], Lemma 28.15: the set `{n} ∪ (J + n)` of integers. In the book `n ≥ 1` and
`J ⊂ {1, 2, …}`; with indices from `0` it is `{n} ∪ {n + 1 + j ; j ∈ J}`. These are the finite sets
of integers with the smallest element `n`. -/
def consShift (n : ℕ) (J : Finset ℕ) : Finset ℕ :=
  insert n (J.map (addRightEmbedding (n + 1)))

/-- [kallenberg2021], before Lemma 28.15: the class of the nonempty finite sets of negative
integers. The book's `ℤ₋` contains `0`, which is Lean's `-1`. -/
abbrev NegativeSet : Type := {K : Finset ℤ // K.Nonempty ∧ ∀ k ∈ K, k < 0}

/-- [kallenberg2021], Lemma 28.15: the element `Y_J = (X_{K ∪ J} ; K)`, where `K` runs through the
nonempty finite sets of negative integers. -/
def negativeSlice (X : Finset ℤ → Ω → S) (J : Finset ℕ) : Ω → NegativeSet → S :=
  fun ω K ↦ X (K.1 ∪ J.map Nat.castEmbedding) ω

/-- [kallenberg2021], Lemma 28.15: the array `X^n_J = X_{{n} ∪ (J + n)}`. -/
def minSlice (X : Finset ℤ → Ω → S) (n : ℕ) (J : Finset ℕ) : Ω → S :=
  X ((consShift n J).map Nat.castEmbedding)

/-- [kallenberg2021], Lemma 28.15: the array `Y^n_J = (Y_{J + n}, Y_{{n} ∪ (J + n)})`. -/
def minNegativeSlice (X : Finset ℤ → Ω → S) (n : ℕ) (J : Finset ℕ) :
    Ω → (NegativeSet → S) × (NegativeSet → S) :=
  fun ω ↦ (negativeSlice X (J.map (addRightEmbedding (n + 1))) ω, negativeSlice X (consShift n J) ω)

end Slices

end ProbabilityTheory
