/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsArray
public import Mathlib.Data.Finset.Preimage

/-! # The index sets of arrays: sequences and finite sets of indices

The maps of the index sets `TupleIndex T d` and `SetIndex T d` induced by an embedding `T ↪ T'`.

* `SetIndex.map_map`, `SetIndex.map_refl`, `SetIndex.map_eq_self`, `SetIndex.exists_map_eq` and the
  same names for `TupleIndex`: composition, identity, fixed indices, indices in the range of the
  map.
* `SetIndex.equivMap`, `SetIndex.permEquiv`, `TupleIndex.equivMap`, `TupleIndex.permEquiv`: the
  bijections induced by a bijection.
* `TupleIndex.mem_toSetIndex`, `TupleIndex.card_toSetIndex`, `TupleIndex.toSetIndex_map`: the set of
  the components of a sequence.
* `SetIndex.toTupleIndex_map`: the increasing enumeration commutes with the order embeddings. -/

@[expose] public section

open ProbabilityTheory

namespace Kallenberg.Internal.Exchangeability

variable {T T' T'' : Type*} {d : ℕ∞}

/-! ### Finite sets -/

/-- An embedding that fixes every element of a finite set fixes the set. -/
theorem finset_map_eq_self {p : T ↪ T} {K : Finset T} (h : ∀ k ∈ K, p k = k) : K.map p = K := by
  ext k
  rw [Finset.mem_map]
  exact ⟨fun ⟨j, hj, hjk⟩ ↦ hjk ▸ (h j hj).symm ▸ hj, fun hk ↦ ⟨k, hk, h k hk⟩⟩

/-- A finite set contained in the range of an embedding is the image of a finite set. -/
theorem exists_finset_map_eq {f : T ↪ T'} {K : Finset T'} (h : ∀ k ∈ K, k ∈ Set.range f) : ∃ J : Finset T, J.map f = K := by
  refine ⟨K.preimage f f.injective.injOn, Finset.ext fun k ↦ ?_⟩
  simp only [Finset.mem_map, Finset.mem_preimage]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · intro hk
    obtain ⟨j, rfl⟩ := h k hk
    exact ⟨j, hk, rfl⟩

/-- Two sequences of `n` distinct elements with the same set of components differ by a permutation
of the positions. -/
theorem exists_perm_trans_eq_of_map_univ_eq {n : ℕ} {k k' : Fin n ↪ T} (h : Finset.univ.map k = Finset.univ.map k') :
    ∃ p : Equiv.Perm (Fin n), p.toEmbedding.trans k' = k := by
  have hmem (i : Fin n) : ∃ j, k' j = k i := by
    have hi : k i ∈ Finset.univ.map k' := h ▸ Finset.mem_map_of_mem k (Finset.mem_univ i)
    simpa using hi
  choose p hp using hmem
  have hinj : Function.Injective p := fun i j hij ↦ k.injective (by rw [← hp i, ← hp j, hij])
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.1 hinj), Function.Embedding.ext hp⟩

/-! ### Finite sets of at most `d` indices -/

/-- Composition of the maps of the index sets induced by embeddings. -/
theorem SetIndex.map_map (J : SetIndex T d) (p : T ↪ T') (q : T' ↪ T'') : (J.map p).map q = J.map (p.trans q) :=
  Subtype.ext (Finset.map_map p q J.1)

/-- An embedding that fixes every element of `J` fixes `J`. -/
theorem SetIndex.map_eq_self {J : SetIndex T d} {p : T ↪ T} (h : ∀ j ∈ J.1, p j = j) : J.map p = J :=
  Subtype.ext (finset_map_eq_self h)

/-- The identity of `T` induces the identity of the index set. -/
theorem SetIndex.map_refl (J : SetIndex T d) : J.map (.refl T) = J :=
  Subtype.ext Finset.map_refl

/-- A finite set of indices contained in the range of `p` is the image of a finite set of indices
under `p`. -/
theorem SetIndex.exists_map_eq (p : T ↪ T') {J : SetIndex T' d} (h : ∀ j ∈ J.1, j ∈ Set.range p) :
    ∃ K : SetIndex T d, K.map p = J := by
  obtain ⟨K, hK⟩ := exists_finset_map_eq h
  exact ⟨⟨K, by rw [← Finset.card_map p, hK]; exact J.2⟩, Subtype.ext hK⟩

/-- The bijection between the index sets induced by a bijection `T ≃ T'`. -/
def SetIndex.equivMap (e : T ≃ T') : SetIndex T d ≃ SetIndex T' d where
  toFun J := J.map e.toEmbedding
  invFun J := J.map e.symm.toEmbedding
  left_inv _ := (SetIndex.map_map _ _ _).trans (SetIndex.map_eq_self fun j _ ↦ e.symm_apply_apply j)
  right_inv _ := (SetIndex.map_map _ _ _).trans (SetIndex.map_eq_self fun j _ ↦ e.apply_symm_apply j)

/-- The value of `SetIndex.equivMap` on a finite set. -/
theorem SetIndex.equivMap_apply (e : T ≃ T') (J : SetIndex T d) : SetIndex.equivMap e J = J.map e.toEmbedding := rfl

/-- The permutation of the index set induced by a permutation of `T`. -/
def SetIndex.permEquiv (p : Equiv.Perm T) : SetIndex T d ≃ SetIndex T d := SetIndex.equivMap p

/-- The value of `SetIndex.permEquiv` on a finite set. -/
theorem SetIndex.permEquiv_apply (p : Equiv.Perm T) (J : SetIndex T d) : SetIndex.permEquiv p J = J.map p.toEmbedding := rfl

/-! ### Sequences of at most `d` distinct indices -/

/-- Two sequences with the same length and the same components are equal. -/
theorem TupleIndex.ext {k k' : TupleIndex T d} (h : k.length = k'.length)
    (h' : ∀ i, k.toEmbedding i = k'.toEmbedding (Fin.cast h i)) : k = k' := by
  obtain ⟨n, hn, e⟩ := k
  obtain ⟨n', hn', e'⟩ := k'
  obtain rfl : n = n' := h
  exact congrArg (TupleIndex.mk n hn) (Function.Embedding.ext h')

/-- Composition of the maps of the index sets induced by embeddings. -/
theorem TupleIndex.map_map (k : TupleIndex T d) (p : T ↪ T') (q : T' ↪ T'') : (k.map p).map q = k.map (p.trans q) := rfl

/-- An embedding that fixes every component of `k` fixes `k`. -/
theorem TupleIndex.map_eq_self {k : TupleIndex T d} {p : T ↪ T} (h : ∀ i, p (k.toEmbedding i) = k.toEmbedding i) : k.map p = k :=
  TupleIndex.ext rfl h

/-- The identity of `T` induces the identity of the index set. -/
theorem TupleIndex.map_refl (k : TupleIndex T d) : k.map (.refl T) = k := rfl

/-- A sequence with all its components in the range of `p` is the image of a sequence under `p`. -/
theorem TupleIndex.exists_map_eq (p : T ↪ T') {k : TupleIndex T' d} (h : ∀ i, k.toEmbedding i ∈ Set.range p) :
    ∃ l : TupleIndex T d, l.map p = k := by
  choose g hg using h
  refine ⟨⟨k.length, k.length_le, g, fun a b hab ↦ k.toEmbedding.injective ?_⟩, TupleIndex.ext rfl hg⟩
  rw [← hg a, ← hg b, hab]

/-- The bijection between the index sets induced by a bijection `T ≃ T'`. -/
def TupleIndex.equivMap (e : T ≃ T') : TupleIndex T d ≃ TupleIndex T' d where
  toFun k := k.map e.toEmbedding
  invFun k := k.map e.symm.toEmbedding
  left_inv k := TupleIndex.ext rfl fun i ↦ e.symm_apply_apply (k.toEmbedding i)
  right_inv k := TupleIndex.ext rfl fun i ↦ e.apply_symm_apply (k.toEmbedding i)

/-- The value of `TupleIndex.equivMap` on a sequence. -/
theorem TupleIndex.equivMap_apply (e : T ≃ T') (k : TupleIndex T d) : TupleIndex.equivMap e k = k.map e.toEmbedding := rfl

/-- The permutation of the index set induced by a permutation of `T`. -/
def TupleIndex.permEquiv (p : Equiv.Perm T) : TupleIndex T d ≃ TupleIndex T d := TupleIndex.equivMap p

/-- The value of `TupleIndex.permEquiv` on a sequence. -/
theorem TupleIndex.permEquiv_apply (p : Equiv.Perm T) (k : TupleIndex T d) : TupleIndex.permEquiv p k = k.map p.toEmbedding := rfl

/-! ### The set of the components and the increasing enumeration -/

/-- The elements of the set of the components of a sequence. -/
theorem TupleIndex.mem_toSetIndex {k : TupleIndex T d} {t : T} : t ∈ k.toSetIndex.1 ↔ ∃ i, k.toEmbedding i = t := by
  simp [TupleIndex.toSetIndex]

/-- The number of the components of a sequence is its length. -/
theorem TupleIndex.card_toSetIndex (k : TupleIndex T d) : k.toSetIndex.1.card = k.length := by
  simp [TupleIndex.toSetIndex]

/-- The set of the components of the image of a sequence is the image of the set of its components.
-/
theorem TupleIndex.toSetIndex_map (p : T ↪ T') (k : TupleIndex T d) : (k.map p).toSetIndex = k.toSetIndex.map p :=
  Subtype.ext (Finset.map_map _ _ _).symm

/-- The increasing enumeration of the image of a finite set under an order embedding is the image of
its increasing enumeration. -/
theorem SetIndex.toTupleIndex_map [LinearOrder T] [LinearOrder T'] (p : T ↪o T') (J : SetIndex T d) :
    (J.map p.toEmbedding).toTupleIndex = J.toTupleIndex.map p.toEmbedding := by
  have hc : (J.1.map p.toEmbedding).card = J.1.card := Finset.card_map _
  have h := Finset.orderEmbOfFin_unique (s := J.1.map p.toEmbedding) rfl (f := fun i ↦ p (J.1.orderEmbOfFin rfl (Fin.cast hc i)))
    (fun i ↦ Finset.mem_map_of_mem p.toEmbedding (Finset.orderEmbOfFin_mem J.1 rfl _))
    (p.strictMono.comp ((J.1.orderEmbOfFin rfl).strictMono.comp (Fin.cast_strictMono hc)))
  exact TupleIndex.ext hc fun i ↦ (congrFun h i).symm

end Kallenberg.Internal.Exchangeability
