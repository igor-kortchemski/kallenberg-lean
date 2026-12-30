/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Exchangeability.ArrayIndex

/-! # Auxiliary results: checks of the index sets of the slices

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ArraySlices`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace Kallenberg.Internal.Exchangeability

/-- A finite set of natural numbers `k > n` is `J + (n + 1)` for some finite set `J` of natural
numbers. -/
theorem exists_map_addRightEmbedding_eq {K : Finset ℕ} {n : ℕ} (h : ∀ k ∈ K, n < k) :
    ∃ J : Finset ℕ, J.map (addRightEmbedding (n + 1)) = K :=
  exists_finset_map_eq fun k hk ↦ ⟨k - (n + 1), Nat.sub_add_cancel (h k hk)⟩

/-- A finite set of integers `k ≥ 0` is the image of a finite set of natural numbers. -/
theorem exists_map_natCastEmbedding_eq {K : Finset ℤ} (h : ∀ k ∈ K, 0 ≤ k) : ∃ M : Finset ℕ, M.map Nat.castEmbedding = K :=
  exists_finset_map_eq fun k hk ↦ ⟨k.toNat, Int.toNat_of_nonneg (h k hk)⟩

/-- Check of `consShift`: the element `n` is the smallest one of the set `{n} ∪ (J + n)`. -/
theorem isLeast_consShift (n : ℕ) (J : Finset ℕ) : IsLeast (consShift n J : Set ℕ) n := by
  refine ⟨?_, ?_⟩
  · exact Finset.mem_coe.2 (Finset.mem_insert_self n (J.map (addRightEmbedding (n + 1))))
  · intro k hk
    rw [Finset.mem_coe] at hk
    rw [consShift, Finset.mem_insert, Finset.mem_map] at hk
    rcases hk with rfl | ⟨j, _, rfl⟩
    · exact le_rfl
    · rw [addRightEmbedding_apply]
      omega

/-- Check of `consShift`: a finite set of indices `K` is `{n} ∪ (J + n)` for some finite set `J` if
and only if `n ∈ K` and every element of `K` is at least `n`. -/
theorem exists_eq_consShift_iff (K : Finset ℕ) (n : ℕ) :
    (∃ J : Finset ℕ, K = consShift n J) ↔ n ∈ K ∧ ∀ k ∈ K, n ≤ k := by
  constructor
  · rintro ⟨J, rfl⟩
    refine ⟨Finset.mem_insert_self n _, ?_⟩
    intro k hk
    exact (isLeast_consShift n J).2 (by simpa using hk)
  · rintro ⟨hn, hmin⟩
    obtain ⟨J, hJ⟩ := exists_map_addRightEmbedding_eq (K := K.erase n) (n := n) fun k hk ↦
      lt_of_le_of_ne (hmin k (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk).symm
    exact ⟨J, by rw [consShift, hJ, Finset.insert_erase hn]⟩

/-- The map `J ↦ {n} ∪ (J + n)` is injective. -/
theorem consShift_injective (n : ℕ) : Function.Injective (consShift n) := by
  intro J J' h
  have hn (J : Finset ℕ) : n ∉ J.map (addRightEmbedding (n + 1)) := by
    simp only [Finset.mem_map, addRightEmbedding_apply]
    rintro ⟨j, -, hj⟩
    omega
  refine Finset.map_injective (addRightEmbedding (n + 1)) ?_
  rw [← Finset.erase_insert (hn J), ← Finset.erase_insert (hn J')]
  exact congrArg (fun K : Finset ℕ ↦ K.erase n) h

/-- Check of the index sets of [kallenberg2021], Lemma 28.15: a finite set of indices is nonempty if
and only if it is `{n} ∪ (J + n)` for a unique pair `(n, J)`. -/
theorem existsUnique_eq_consShift_iff_nonempty (K : Finset ℕ) :
    (∃! t : ℕ × Finset ℕ, K = consShift t.1 t.2) ↔ K.Nonempty := by
  constructor
  · rintro ⟨⟨n, J⟩, h, _⟩
    rw [h]
    exact ⟨n, Finset.mem_insert_self n _⟩
  · intro hK
    let n := K.min' hK
    have hmin : n ∈ K ∧ ∀ k ∈ K, n ≤ k := by
      refine ⟨Finset.min'_mem K hK, ?_⟩
      intro k hk
      exact Finset.min'_le K k hk
    obtain ⟨J, hJ⟩ := (exists_eq_consShift_iff K n).2 hmin
    refine ⟨(n, J), hJ, ?_⟩
    rintro ⟨n', J'⟩ h'
    have hmin' : n' ∈ K ∧ ∀ k ∈ K, n' ≤ k := (exists_eq_consShift_iff K n').1 ⟨J', h'⟩
    have hleast : IsLeast (K : Set ℕ) n := by
      rw [hJ]
      exact isLeast_consShift n J
    have hleast' : IsLeast (K : Set ℕ) n' := by
      refine ⟨by simpa using hmin'.1, ?_⟩
      intro k hk
      exact hmin'.2 k (by simpa using hk)
    have hnn : n = n' := hleast.unique hleast'
    subst hnn
    have hJJ : J' = J := by
      apply consShift_injective n
      exact h'.symm.trans hJ
    subst hJJ
    rfl

/-- For a nonempty finite set `N` of negative integers and a finite set `M` of naturals, a negative
integer belongs to `N ∪ M.map Nat.castEmbedding` if and only if it belongs to `N`. -/
theorem mem_negativeSet_union_map_natCastEmbedding_and_lt_zero_iff {N : NegativeSet}
    {M : Finset ℕ} {x : ℤ} :
    (x ∈ N.1 ∪ M.map Nat.castEmbedding ∧ x < 0) ↔ x ∈ N.1 := by
  constructor
  · rintro ⟨hx, hxneg⟩
    rcases Finset.mem_union.1 hx with hxN | hxM
    · exact hxN
    · exfalso
      rcases Finset.mem_map.1 hxM with ⟨m, _, rfl⟩
      exact (Nat.cast_nonneg m).not_gt hxneg
  · intro hx
    exact ⟨Finset.mem_union_left _ hx, N.2.2 x hx⟩

/-- For a nonempty finite set `N` of negative integers and a finite set `M` of naturals, a natural
number seen in `ℤ` belongs to `N ∪ M.map Nat.castEmbedding` if and only if it belongs to `M`. -/
theorem natCast_mem_negativeSet_union_map_natCastEmbedding_iff {N : NegativeSet}
    {M : Finset ℕ} {m : ℕ} :
    (m : ℤ) ∈ N.1 ∪ M.map Nat.castEmbedding ↔ m ∈ M := by
  constructor
  · intro hm
    rcases Finset.mem_union.1 hm with hmN | hmM
    · exact ((Nat.cast_nonneg m).not_gt (N.2.2 m hmN)).elim
    · rcases Finset.mem_map.1 hmM with ⟨m', hm', hcast⟩
      rw [Nat.castEmbedding_apply] at hcast
      have : m' = m := by exact_mod_cast hcast
      simpa [this] using hm'
  · intro hm
    refine Finset.mem_union_right _ ?_
    rw [Finset.mem_map]
    exact ⟨m, hm, by rw [Nat.castEmbedding_apply]⟩

/-- Check of the index sets of [kallenberg2021], Lemma 28.15: a finite set of integers contains a
negative integer if and only if it is `N ∪ M.map Nat.castEmbedding` for a unique pair of a nonempty
finite set `N` of negative integers and a finite set `M` of natural numbers. -/
theorem existsUnique_eq_union_iff_exists_lt_zero (K : Finset ℤ) :
    (∃! t : NegativeSet × Finset ℕ, K = t.1.1 ∪ t.2.map Nat.castEmbedding) ↔
      ∃ k ∈ K, k < 0 := by
  constructor
  · rintro ⟨⟨N, M⟩, h, _⟩
    rcases N.2.1 with ⟨k, hkN⟩
    refine ⟨k, ?_, N.2.2 k hkN⟩
    rw [h]
    exact Finset.mem_union_left _ hkN
  · rintro ⟨k₀, hk₀K, hk₀neg⟩
    let N : NegativeSet :=
      ⟨K.filter (· < 0), ⟨k₀, Finset.mem_filter.2 ⟨hk₀K, hk₀neg⟩⟩, fun k hk ↦ (Finset.mem_filter.1 hk).2⟩
    obtain ⟨M, hM⟩ := exists_map_natCastEmbedding_eq (K := K.filter (0 ≤ ·)) fun k hk ↦ (Finset.mem_filter.1 hk).2
    have hK : K = N.1 ∪ M.map Nat.castEmbedding := by
      rw [hM]
      ext k
      simp only [N, Finset.mem_union, Finset.mem_filter, ← and_or_left, lt_or_ge, and_true]
    refine ⟨(N, M), hK, ?_⟩
    rintro ⟨N', M'⟩ h'
    have hNM : N'.1 ∪ M'.map Nat.castEmbedding = N.1 ∪ M.map Nat.castEmbedding := h'.symm.trans hK
    refine Prod.ext (Subtype.ext (Finset.ext fun x ↦ ?_)) (Finset.ext fun x ↦ ?_)
    · have h1 := mem_negativeSet_union_map_natCastEmbedding_and_lt_zero_iff (N := N') (M := M') (x := x)
      rw [hNM] at h1
      exact h1.symm.trans mem_negativeSet_union_map_natCastEmbedding_and_lt_zero_iff
    · have h1 := natCast_mem_negativeSet_union_map_natCastEmbedding_iff (N := N') (M := M') (m := x)
      rw [hNM] at h1
      exact h1.symm.trans natCast_mem_negativeSet_union_map_natCastEmbedding_iff

end Kallenberg.Internal.Exchangeability
