/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.FinitePatternExchangeability

/-! # Auxiliary results: Rotatable arrays: finite patterns and matrices extended by the identity

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.RotationSymmetries`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix

namespace Kallenberg.Internal.Exchangeability

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Check of `extendMatrix`: the extension of the identity matrix is `δ_{ij}`. -/
theorem extendMatrix_one (n i j : ℕ) :
    extendMatrix (1 : Matrix (Fin n) (Fin n) ℝ) i j = if i = j then 1 else 0 := by
  unfold extendMatrix
  by_cases h : i < n ∧ j < n
  · simp only [dite_eq_left h]
    rw [Matrix.one_apply]
    simp [Fin.mk.injEq]
  · simp only [dite_eq_right h]

/-- `extendMatrix` outside the finite block is `δ_{ij}`. -/
private lemma extendMatrix_eq_ite {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) {i j : ℕ}
    (h : ¬ (i < n ∧ j < n)) :
    extendMatrix U i j = if i = j then 1 else 0 := by
  unfold extendMatrix
  simp only [dite_eq_right h]

/-- `extendMatrix` inside the finite block is the entry of `U`. -/
private lemma extendMatrix_of_lt {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) {i j : ℕ}
    (hi : i < n) (hj : j < n) :
    extendMatrix U i j = U ⟨i, hi⟩ ⟨j, hj⟩ := by
  unfold extendMatrix
  rw [dite_eq_left (show i < n ∧ j < n from ⟨hi, hj⟩)]

/-- For a column at or beyond the finite block, `extendMatrix` is the identity entry. -/
private lemma extendMatrix_of_le_right {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) {i j : ℕ}
    (hj : n ≤ j) :
    extendMatrix U i j = if i = j then 1 else 0 :=
  extendMatrix_eq_ite U (fun h => not_lt_of_ge hj h.2)

/-- For a row at or beyond the finite block, `extendMatrix` is the identity entry. -/
private lemma extendMatrix_of_le_left {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) {i j : ℕ}
    (hi : n ≤ i) :
    extendMatrix U i j = if i = j then 1 else 0 :=
  extendMatrix_eq_ite U (fun h => not_lt_of_ge hi h.1)

/-- `extendMatrix` vanishes in the lower-left block. -/
private lemma extendMatrix_eq_zero_of_le_of_lt {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) {i j : ℕ}
    (hi : n ≤ i) (hj : j < n) :
    extendMatrix U i j = 0 := by
  rw [extendMatrix_of_le_left U hi, ite_eq_right (by omega)]

/-- `extendMatrix` vanishes in the upper-right block. -/
private lemma extendMatrix_eq_zero_of_lt_of_le {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) {i j : ℕ}
    (hi : i < n) (hj : n ≤ j) :
    extendMatrix U i j = 0 := by
  rw [extendMatrix_of_le_right U hj, ite_eq_right (by omega)]

/-- The contribution of the first `n` columns to the orthogonality of the extended matrix. -/
private lemma sum_left_extendMatrix_mul {n N : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : U * Uᵀ = 1) {i j : Fin N} (hi : i.val < n) (hj : j.val < n) :
    ∑ b ∈ Finset.range n,
      extendMatrix U i.val b * extendMatrix U j.val b = if i = j then 1 else 0 := by
  have hrew : ∀ b ∈ Finset.range n,
      extendMatrix U i.val b * extendMatrix U j.val b =
        (if hb : b < n then U ⟨i.val, hi⟩ ⟨b, hb⟩ * U ⟨j.val, hj⟩ ⟨b, hb⟩ else 0) := by
    intro b hb
    have hbn : b < n := Finset.mem_range.mp hb
    rw [extendMatrix_of_lt U hi hbn, extendMatrix_of_lt U hj hbn, dite_eq_left hbn]
  rw [Finset.sum_congr rfl hrew]
  rw [← Fin.sum_univ_eq_sum_range (fun b =>
    if hb : b < n then U ⟨i.val, hi⟩ ⟨b, hb⟩ * U ⟨j.val, hj⟩ ⟨b, hb⟩ else 0) n]
  have hto : (∑ b' : Fin n,
      (if hb : b'.val < n then U ⟨i.val, hi⟩ ⟨b'.val, hb⟩ * U ⟨j.val, hj⟩ ⟨b'.val, hb⟩ else 0))
      = ∑ b' : Fin n, U ⟨i.val, hi⟩ b' * U ⟨j.val, hj⟩ b' := by
    refine Finset.sum_congr rfl ?_
    intro b' _
    rw [dite_eq_left b'.isLt]
  rw [hto]
  calc
    ∑ b' : Fin n, U ⟨i.val, hi⟩ b' * U ⟨j.val, hj⟩ b'
        = (U * Uᵀ) ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply]
    _ = (1 : Matrix (Fin n) (Fin n) ℝ) ⟨i.val, hi⟩ ⟨j.val, hj⟩ :=
            congrFun (congrFun hU ⟨i.val, hi⟩) ⟨j.val, hj⟩
    _ = if i = j then 1 else 0 := by
            rw [Matrix.one_apply]
            simp [Fin.ext_iff]

/-- The contribution of the last `N - n` columns to the orthogonality of the extended matrix. -/
private lemma sum_right_extendMatrix_mul {n N : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) {i j : Fin N} (hi : n ≤ i.val) :
    ∑ c ∈ Finset.range (N - n),
      extendMatrix U i.val (n + c) * extendMatrix U j.val (n + c) = if i = j then 1 else 0 := by
  have hrew : ∀ c, extendMatrix U i.val (n + c) * extendMatrix U j.val (n + c) =
      (if i.val = n + c then (1 : ℝ) else 0) * (if j.val = n + c then 1 else 0) := by
    intro c
    rw [extendMatrix_of_le_right U (i := i.val) (j := n + c) (Nat.le_add_right n c),
        extendMatrix_of_le_right U (i := j.val) (j := n + c) (Nat.le_add_right n c)]
  simp_rw [hrew]
  have hin : i.val - n ∈ Finset.range (N - n) := by
    simp only [Finset.mem_range]
    omega
  rw [Finset.sum_eq_single (i.val - n)]
  · have hieq : n + (i.val - n) = i.val := by omega
    rw [hieq]
    simp only [ite_true, one_mul]
    simp [Fin.ext_iff, eq_comm]
  · intro c _ hne
    have hneq : i.val ≠ n + c := by omega
    simp [hneq]
  · intro hnot
    exact absurd hin hnot

/-- The extended matrix on `Fin N` is orthogonal. -/
private lemma sum_extendMatrix_mul_extendMatrix {n N : ℕ} (hn : n ≤ N)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (i j : Fin N) :
    ∑ b : Fin N, extendMatrix (U : Matrix (Fin n) (Fin n) ℝ) i.val b.val *
      extendMatrix (U : Matrix (Fin n) (Fin n) ℝ) j.val b.val = if i = j then 1 else 0 := by
  let M : Matrix (Fin n) (Fin n) ℝ := (U : Matrix (Fin n) (Fin n) ℝ)
  have hM : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp U.2
  rw [Fin.sum_univ_eq_sum_range (fun b =>
    extendMatrix M i.val b * extendMatrix M j.val b) N]
  rw [← Finset.sum_range_add_sum_Ico (fun b =>
    extendMatrix M i.val b * extendMatrix M j.val b) hn]
  rw [Finset.sum_Ico_eq_sum_range (fun b =>
    extendMatrix M i.val b * extendMatrix M j.val b) n N]
  by_cases hi : i.val < n
  · by_cases hj : j.val < n
    · rw [sum_left_extendMatrix_mul M hM hi hj]
      have hzero : (∑ c ∈ Finset.range (N - n),
          extendMatrix M i.val (n + c) * extendMatrix M j.val (n + c)) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro c _
        rw [extendMatrix_eq_zero_of_lt_of_le M hi (Nat.le_add_right n c), zero_mul]
      rw [hzero, add_zero]
    · have hj' : n ≤ j.val := Nat.le_of_not_lt hj
      have hz1 : (∑ b ∈ Finset.range n,
          extendMatrix M i.val b * extendMatrix M j.val b) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro b hb
        have hbn : b < n := Finset.mem_range.mp hb
        rw [extendMatrix_eq_zero_of_le_of_lt M hj' hbn, mul_zero]
      have hz2 : (∑ c ∈ Finset.range (N - n),
          extendMatrix M i.val (n + c) * extendMatrix M j.val (n + c)) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro c _
        rw [extendMatrix_eq_zero_of_lt_of_le M hi (Nat.le_add_right n c), zero_mul]
      rw [hz1, hz2, add_zero]
      have hne : i ≠ j := by
        intro heq
        have hval : i.val = j.val := congrArg Fin.val heq
        omega
      exact (ite_eq_right hne).symm
  · have hi' : n ≤ i.val := Nat.le_of_not_lt hi
    by_cases hj : j.val < n
    · have hz1 : (∑ b ∈ Finset.range n,
          extendMatrix M i.val b * extendMatrix M j.val b) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro b hb
        have hbn : b < n := Finset.mem_range.mp hb
        rw [extendMatrix_eq_zero_of_le_of_lt M hi' hbn, zero_mul]
      have hz2 : (∑ c ∈ Finset.range (N - n),
          extendMatrix M i.val (n + c) * extendMatrix M j.val (n + c)) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro c _
        rw [extendMatrix_eq_zero_of_lt_of_le M hj (Nat.le_add_right n c), mul_zero]
      rw [hz1, hz2, add_zero]
      have hne : i ≠ j := by
        intro heq
        have hval : i.val = j.val := congrArg Fin.val heq
        omega
      exact (ite_eq_right hne).symm
    · have hj' : n ≤ j.val := Nat.le_of_not_lt hj
      have hz1 : (∑ b ∈ Finset.range n,
          extendMatrix M i.val b * extendMatrix M j.val b) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro b hb
        have hbn : b < n := Finset.mem_range.mp hb
        rw [extendMatrix_eq_zero_of_le_of_lt M hi' hbn, zero_mul]
      rw [hz1, zero_add, sum_right_extendMatrix_mul M (i := i) (j := j) hi']

/-- The orthogonal matrix of order `N` obtained by extending `U` by the identity outside `Fin n`,
for `n ≤ N`. -/
noncomputable def padOrthogonal (n N : ℕ) (hn : n ≤ N) (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    Matrix.orthogonalGroup (Fin N) ℝ :=
  ⟨Matrix.of fun i j : Fin N => extendMatrix (U : Matrix (Fin n) (Fin n) ℝ) i.val j.val, by
    rw [Matrix.mem_orthogonalGroup_iff (Fin N) ℝ]
    ext i j
    simpa only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      sum_extendMatrix_mul_extendMatrix hn U i j⟩

/-- The entry of `padOrthogonal` is `extendMatrix`. -/
theorem padOrthogonal_apply {n N : ℕ} (hn : n ≤ N) (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (i j : Fin N) :
    (padOrthogonal n N hn U : Matrix (Fin N) (Fin N) ℝ) i j =
      extendMatrix (U : Matrix (Fin n) (Fin n) ℝ) i.val j.val := rfl

/-- Reindexing an orthogonal matrix by a permutation stays orthogonal. -/
noncomputable def reindexOrthogonal {N : ℕ} (U : Matrix.orthogonalGroup (Fin N) ℝ)
    (s : Equiv.Perm (Fin N)) : Matrix.orthogonalGroup (Fin N) ℝ :=
  ⟨(U : Matrix (Fin N) (Fin N) ℝ).submatrix s.symm s.symm,
    (Matrix.submatrix_equiv_mem_unitary (e₁ := s.symm) (e₂ := s.symm)).2 U.2⟩

/-- The entry of a reindexed orthogonal matrix. -/
theorem reindexOrthogonal_apply {N : ℕ} (U : Matrix.orthogonalGroup (Fin N) ℝ)
    (s : Equiv.Perm (Fin N)) (i j : Fin N) :
    (reindexOrthogonal U s : Matrix (Fin N) (Fin N) ℝ) i j =
      (U : Matrix (Fin N) (Fin N) ℝ) (s.symm i) (s.symm j) := rfl

/-- An embedding `Fin n ↪ ℕ` whose values lie in `Fin N` extends to a permutation of `Fin N`. -/
private lemma exists_perm_extend_embedding {n N : ℕ} (hn : n ≤ N) (k : Fin n ↪ ℕ)
    (hk : ∀ a, k a < N) :
    ∃ s : Equiv.Perm (Fin N), ∀ a : Fin n, s (Fin.castLE hn a) = ⟨k a, hk a⟩ := by
  let kM : Fin n → Fin N := fun a => ⟨k a, hk a⟩
  have hkM : Function.Injective kM := fun a b h => k.injective (congrArg Fin.val h)
  obtain ⟨s, hs⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hn) kM
    (Fin.castLE_injective hn) hkM
  exact ⟨s, hs⟩

/-- The rows of a conjugated padded orthogonal matrix act on the image of the embedding as `U`. -/
private lemma sum_extendMatrix_reindex_pad (n N : ℕ) (hn : n ≤ N)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (s : Equiv.Perm (Fin N))
    (k : Fin n ↪ ℕ) (hk : ∀ a, k a < N)
    (hs : ∀ a : Fin n, s (Fin.castLE hn a) = ⟨k a, hk a⟩)
    (a : Fin n) (Y : ℕ → ℝ) :
    ∑ h ∈ Finset.range (max N (k a + 1)),
      extendMatrix (reindexOrthogonal (padOrthogonal n N hn U) s : Matrix (Fin N) (Fin N) ℝ) (k a) h * Y h
      = ∑ a' : Fin n, (U : Matrix (Fin n) (Fin n) ℝ) a a' * Y (k a') := by
  have hmax : max N (k a + 1) = N := Nat.max_eq_left (Nat.succ_le_of_lt (hk a))
  rw [hmax]
  rw [← Fin.sum_univ_eq_sum_range
    (fun h => extendMatrix (reindexOrthogonal (padOrthogonal n N hn U) s : Matrix (Fin N) (Fin N) ℝ)
      (k a) h * Y h) N]
  have hsymm : s.symm ⟨k a, hk a⟩ = Fin.castLE hn a := by
    rw [← hs a, Equiv.symm_apply_apply]
  have hterm : ∀ h : Fin N,
      extendMatrix (reindexOrthogonal (padOrthogonal n N hn U) s : Matrix (Fin N) (Fin N) ℝ)
        (k a) h.val * Y h.val
      = extendMatrix (U : Matrix (Fin n) (Fin n) ℝ) a.val (s.symm h).val * Y h.val := by
    intro h
    rw [extendMatrix_of_lt _ (hk a) h.isLt, reindexOrthogonal_apply, hsymm, padOrthogonal_apply]
    rfl
  simp_rw [hterm]
  rw [← Equiv.sum_comp s (fun h : Fin N =>
    extendMatrix (U : Matrix (Fin n) (Fin n) ℝ) a.val (s.symm h).val * Y h.val)]
  simp only [Equiv.symm_apply_apply]
  have hfilter : (∑ c ∈ Finset.univ.filter (fun c : Fin N => c.val < n),
        extendMatrix (U : Matrix (Fin n) (Fin n) ℝ) a.val c.val * Y (s c).val)
      = ∑ c : Fin N,
        extendMatrix (U : Matrix (Fin n) (Fin n) ℝ) a.val c.val * Y (s c).val := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro c _ hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hc
    rw [extendMatrix_eq_zero_of_lt_of_le U a.isLt hc, zero_mul]
  rw [← hfilter]
  symm
  refine Finset.sum_bij (fun a' _ => Fin.castLE hn a') ?_ ?_ ?_ ?_
  · intro a' _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE]
    exact a'.isLt
  · intro a₁ _ a₂ _ h
    exact Fin.castLE_injective hn h
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact ⟨⟨c.val, hc⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro a' _
    have hcast : (Fin.castLE hn a').val = a'.val := Fin.val_castLE hn a'
    rw [hcast, extendMatrix_of_lt U a.isLt a'.isLt]
    have hsval : (s (Fin.castLE hn a')).val = k a' := congrArg Fin.val (hs a')
    rw [hsval]

/-- The two-dimensional action of a conjugated padded matrix on the rows and columns of an
embedding. -/
private lemma sum2_extendMatrix_reindex_pad (n n' N : ℕ) (hn : n ≤ N) (hn' : n' ≤ N)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (V : Matrix.orthogonalGroup (Fin n') ℝ)
    (s t : Equiv.Perm (Fin N))
    (k : Fin n ↪ ℕ) (hk : ∀ a, k a < N)
    (l : Fin n' ↪ ℕ) (hl : ∀ b, l b < N)
    (hs : ∀ a : Fin n, s (Fin.castLE hn a) = ⟨k a, hk a⟩)
    (ht : ∀ b : Fin n', t (Fin.castLE hn' b) = ⟨l b, hl b⟩)
    (a : Fin n) (b : Fin n') (X : ℕ → ℕ → ℝ) :
    ∑ h ∈ Finset.range (max N (k a + 1)), ∑ c ∈ Finset.range (max N (l b + 1)),
      extendMatrix (reindexOrthogonal (padOrthogonal n N hn U) s : Matrix (Fin N) (Fin N) ℝ) (k a) h *
        extendMatrix (reindexOrthogonal (padOrthogonal n' N hn' V) t : Matrix (Fin N) (Fin N) ℝ) (l b) c *
        X h c
      = ∑ a' : Fin n, ∑ b' : Fin n', (U : Matrix (Fin n) (Fin n) ℝ) a a' *
          (V : Matrix (Fin n') (Fin n') ℝ) b b' * X (k a') (l b') := by
  have hinner : ∀ h,
      ∑ c ∈ Finset.range (max N (l b + 1)),
        extendMatrix (reindexOrthogonal (padOrthogonal n' N hn' V) t : Matrix (Fin N) (Fin N) ℝ)
          (l b) c * X h c
      = ∑ b' : Fin n', (V : Matrix (Fin n') (Fin n') ℝ) b b' * X h (l b') :=
    fun h => sum_extendMatrix_reindex_pad n' N hn' V t l hl ht b (fun c => X h c)
  calc
    ∑ h ∈ Finset.range (max N (k a + 1)), ∑ c ∈ Finset.range (max N (l b + 1)),
        extendMatrix (reindexOrthogonal (padOrthogonal n N hn U) s : Matrix (Fin N) (Fin N) ℝ)
          (k a) h *
        extendMatrix (reindexOrthogonal (padOrthogonal n' N hn' V) t : Matrix (Fin N) (Fin N) ℝ)
          (l b) c * X h c
      = ∑ h ∈ Finset.range (max N (k a + 1)),
          extendMatrix (reindexOrthogonal (padOrthogonal n N hn U) s : Matrix (Fin N) (Fin N) ℝ)
            (k a) h *
          (∑ c ∈ Finset.range (max N (l b + 1)),
            extendMatrix (reindexOrthogonal (padOrthogonal n' N hn' V) t : Matrix (Fin N) (Fin N) ℝ)
              (l b) c * X h c) := by
          refine Finset.sum_congr rfl ?_
          intro h _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro c _
          ring
    _ = ∑ h ∈ Finset.range (max N (k a + 1)),
          extendMatrix (reindexOrthogonal (padOrthogonal n N hn U) s : Matrix (Fin N) (Fin N) ℝ)
            (k a) h *
          (∑ b' : Fin n', (V : Matrix (Fin n') (Fin n') ℝ) b b' * X h (l b')) := by
          refine Finset.sum_congr rfl ?_
          intro h _
          rw [hinner h]
    _ = ∑ a' : Fin n, (U : Matrix (Fin n) (Fin n) ℝ) a a' *
          (∑ b' : Fin n', (V : Matrix (Fin n') (Fin n') ℝ) b b' * X (k a') (l b')) :=
          sum_extendMatrix_reindex_pad n N hn U s k hk hs a (fun h =>
            ∑ b' : Fin n', (V : Matrix (Fin n') (Fin n') ℝ) b b' * X h (l b'))
    _ = ∑ a' : Fin n, ∑ b' : Fin n', (U : Matrix (Fin n) (Fin n) ℝ) a a' *
          (V : Matrix (Fin n') (Fin n') ℝ) b b' * X (k a') (l b') := by
          refine Finset.sum_congr rfl ?_
          intro a' _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro b' _
          ring

/-- A sum over `range m` equals the sum over `Fin N` when the summand vanishes on `[m, N)`. -/
private lemma sum_range_eq_sum_fin_of_zero {m N : ℕ} (hm : m ≤ N) {f : ℕ → ℝ}
    (hf : ∀ h, m ≤ h → h < N → f h = 0) :
    ∑ h ∈ Finset.range m, f h = ∑ b : Fin N, f b.val := by
  rw [Fin.sum_univ_eq_sum_range f N]
  refine Finset.sum_subset (Finset.range_mono hm) ?_
  intro h hhN hhnot
  simp only [Finset.mem_range, not_lt] at hhnot
  exact hf h hhnot (Finset.mem_range.mp hhN)

/-- The doubly truncated sum defining the action of extended matrices equals the sum over `Fin N`
when `N` bounds the coordinates and the order. -/
private lemma extendMatrix_sum_eq_fin_sum {n N : ℕ} (hn : n ≤ N)
    (U V : Matrix (Fin n) (Fin n) ℝ) (X : ℕ → ℕ → ℝ)
    {i j : ℕ} (hi : i < N) (hj : j < N) :
    (∑ h ∈ Finset.range (max n (i + 1)), ∑ k ∈ Finset.range (max n (j + 1)),
        extendMatrix U i h * extendMatrix V j k * X h k)
      = ∑ a : Fin N, ∑ b : Fin N,
          extendMatrix U i a.val * extendMatrix V j b.val * X a.val b.val := by
  have hiN : max n (i + 1) ≤ N := max_le hn (Nat.succ_le_of_lt hi)
  have hjN : max n (j + 1) ≤ N := max_le hn (Nat.succ_le_of_lt hj)
  rw [sum_range_eq_sum_fin_of_zero (m := max n (i + 1)) (N := N) hiN
    (f := fun h => ∑ k ∈ Finset.range (max n (j + 1)),
      extendMatrix U i h * extendMatrix V j k * X h k) ?_]
  · refine Finset.sum_congr rfl ?_
    intro a _
    refine sum_range_eq_sum_fin_of_zero (m := max n (j + 1)) (N := N) hjN
      (f := fun k => extendMatrix U i a.val * extendMatrix V j k * X a.val k) ?_
    intro k hk_ge _
    have hkge : n ≤ k := le_trans (le_max_left _ _) hk_ge
    have hkne : j ≠ k := by
      have := le_max_right n (j + 1); omega
    rw [extendMatrix_of_le_right V hkge, ite_eq_right hkne]
    simp
  · intro h hh_ge _
    have hhge : n ≤ h := le_trans (le_max_left _ _) hh_ge
    have hhne : i ≠ h := by
      have := le_max_right n (i + 1); omega
    rw [extendMatrix_of_le_right U hhge, ite_eq_right hhne]
    simp

/-- Measurability of the action of extended matrices on a measurable array. -/
private lemma measurable_extendMatrix_sum [MeasurableSpace Ω] {X : ℕ → ℕ → Ω → ℝ}
    (hX : ∀ i j, Measurable (X i j)) (n : ℕ)
    (U V : Matrix.orthogonalGroup (Fin n) ℝ) :
    Measurable (fun ω (t : ℕ × ℕ) =>
      ∑ h ∈ Finset.range (max n (t.1 + 1)), ∑ k ∈ Finset.range (max n (t.2 + 1)),
        extendMatrix (U : Matrix (Fin n) (Fin n) ℝ) t.1 h *
          extendMatrix (V : Matrix (Fin n) (Fin n) ℝ) t.2 k * X h k ω) := by
  rw [measurable_pi_iff]
  intro t
  measurability

/-- Measurability of an array as a family on `ℕ × ℕ`. -/
private lemma measurable_array [MeasurableSpace Ω] {X : ℕ → ℕ → Ω → ℝ}
    (hX : ∀ i j, Measurable (X i j)) :
    Measurable (fun ω (t : ℕ × ℕ) => X t.1 t.2 ω) := by
  rw [measurable_pi_iff]
  intro t
  exact hX t.1 t.2

/-- Check of `IsSeparatelyRotatable`, on `ℕ²`: it is the definition of the book, `(U ⊗ V) X =ᵈ X`
for the orthogonal matrices `U`, `V` of finite order `n`, extended by `δ_{ij}`. In the sum
`∑_{h, k} U_{ih} V_{jk} X_{hk}` only the terms with `h < max n (i + 1)` and `k < max n (j + 1)` can
be different from `0`. -/
theorem isSeparatelyRotatable_iff_forall_extendMatrix [IsProbabilityMeasure P]
    {X : ℕ → ℕ → Ω → ℝ} (hX : ∀ i j, Measurable (X i j)) :
    IsSeparatelyRotatable X P ↔ ∀ (n : ℕ) (U V : Matrix.orthogonalGroup (Fin n) ℝ),
      IdentDistrib
        (fun ω (t : ℕ × ℕ) ↦ ∑ h ∈ Finset.range (max n (t.1 + 1)), ∑ k ∈ Finset.range (max n (t.2 + 1)),
          extendMatrix (U : Matrix (Fin n) (Fin n) ℝ) t.1 h * extendMatrix (V : Matrix (Fin n) (Fin n) ℝ) t.2 k * X h k ω)
        (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) P P := by
  constructor
  · intro hrot n U V
    have hmeasL : AEMeasurable (fun ω (t : ℕ × ℕ) =>
        ∑ h ∈ Finset.range (max n (t.1 + 1)), ∑ k ∈ Finset.range (max n (t.2 + 1)),
          extendMatrix (U : Matrix (Fin n) (Fin n) ℝ) t.1 h *
            extendMatrix (V : Matrix (Fin n) (Fin n) ℝ) t.2 k * X h k ω) P :=
      (measurable_extendMatrix_sum hX n U V).aemeasurable
    have hmeasR : AEMeasurable (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) P :=
      (measurable_array hX).aemeasurable
    refine identDistrib_pi_of_forall_finset hmeasL hmeasR ?_
    intro I
    classical
    let N : ℕ := max n (I.sup (fun t : ℕ × ℕ => max (t.1 + 1) (t.2 + 1)))
    have hnN : n ≤ N := le_max_left _ _
    have hlt : ∀ t ∈ I, t.1 < N ∧ t.2 < N := by
      intro t ht
      have hle : max (t.1 + 1) (t.2 + 1) ≤ N :=
        le_trans (Finset.le_sup (f := fun s : ℕ × ℕ => max (s.1 + 1) (s.2 + 1)) ht)
          (le_max_right _ _)
      exact ⟨by have := le_max_left (t.1 + 1) (t.2 + 1); omega,
             by have := le_max_right (t.1 + 1) (t.2 + 1); omega⟩
    let Upad := padOrthogonal n N hnN U
    let Vpad := padOrthogonal n N hnN V
    have hdistN := hrot N N ((Fin.valEmbedding (n := N))) ((Fin.valEmbedding (n := N))) Upad Vpad
    let g : I → Fin N × Fin N := fun t => (⟨t.1.1, (hlt t.1 t.2).1⟩, ⟨t.1.2, (hlt t.1 t.2).2⟩)
    have hproj : Measurable (fun f : Fin N × Fin N → ℝ => fun i : I => f (g i)) :=
      Measurable.of_eval fun i => measurable_pi_apply (g i)
    have hcomp := hdistN.comp hproj
    have hfuneq : (fun ω (i : I) =>
        (fun (t : Fin N × Fin N) =>
          ∑ a : Fin N, ∑ b : Fin N,
            (Upad : Matrix (Fin N) (Fin N) ℝ) t.1 a * (Vpad : Matrix (Fin N) (Fin N) ℝ) t.2 b *
              X a.val b.val ω) (g i))
        = (fun ω (i : I) =>
          ∑ h ∈ Finset.range (max n (i.1.1 + 1)), ∑ k ∈ Finset.range (max n (i.1.2 + 1)),
            extendMatrix (U : Matrix (Fin n) (Fin n) ℝ) i.1.1 h *
              extendMatrix (V : Matrix (Fin n) (Fin n) ℝ) i.1.2 k * X h k ω) := by
      funext ω i
      have h := extendMatrix_sum_eq_fin_sum hnN (U : Matrix (Fin n) (Fin n) ℝ)
        (V : Matrix (Fin n) (Fin n) ℝ) (fun h k => X h k ω) (hlt i.1 i.2).1 (hlt i.1 i.2).2
      simpa [Upad, Vpad, g, padOrthogonal_apply, Fin.valEmbedding] using h.symm
    have hfuneq' : (fun ω (i : I) =>
        (fun (t : Fin N × Fin N) => X ((Fin.valEmbedding (n := N)) t.1) ((Fin.valEmbedding (n := N)) t.2) ω) (g i))
        = (fun ω (i : I) => X i.1.1 i.1.2 ω) := by
      funext ω i
      rfl
    rw [← hfuneq, ← hfuneq']
    exact hcomp
  · intro hmat n n' k l U V
    classical
    let N : ℕ := max (n + n') (max (Finset.univ.sup (fun a : Fin n => k a + 1))
      (Finset.univ.sup (fun b : Fin n' => l b + 1)))
    have hnN : n ≤ N := le_trans (Nat.le_add_right n n') (le_max_left _ _)
    have hn'N : n' ≤ N := le_trans (Nat.le_add_left n' n) (le_max_left _ _)
    have hkN : ∀ a : Fin n, k a < N := by
      intro a
      have hle : k a + 1 ≤ N := le_trans (Finset.le_sup (f := fun a : Fin n => k a + 1)
        (Finset.mem_univ a)) (le_trans (le_max_left _ _) (le_max_right _ _))
      omega
    have hlN : ∀ b : Fin n', l b < N := by
      intro b
      have hle : l b + 1 ≤ N := le_trans (Finset.le_sup (f := fun b : Fin n' => l b + 1)
        (Finset.mem_univ b)) (le_trans (le_max_right _ _) (le_max_right _ _))
      omega
    obtain ⟨s, hs⟩ := exists_perm_extend_embedding hnN k hkN
    obtain ⟨t, ht⟩ := exists_perm_extend_embedding hn'N l hlN
    let U'' := reindexOrthogonal (padOrthogonal n N hnN U) s
    let V'' := reindexOrthogonal (padOrthogonal n' N hn'N V) t
    have hdist := hmat N U'' V''
    have hproj : Measurable (fun f : ℕ × ℕ → ℝ => fun p : Fin n × Fin n' => f (k p.1, l p.2)) :=
      Measurable.of_eval fun p => measurable_pi_apply (k p.1, l p.2)
    have hcomp := hdist.comp hproj
    have hfuneq : (fun ω (p : Fin n × Fin n') =>
        (fun (t : ℕ × ℕ) =>
          ∑ h ∈ Finset.range (max N (t.1 + 1)), ∑ c ∈ Finset.range (max N (t.2 + 1)),
            extendMatrix (U'' : Matrix (Fin N) (Fin N) ℝ) t.1 h *
              extendMatrix (V'' : Matrix (Fin N) (Fin N) ℝ) t.2 c * X h c ω) (k p.1, l p.2))
        = (fun ω (p : Fin n × Fin n') =>
          ∑ a : Fin n, ∑ b : Fin n',
            (U : Matrix (Fin n) (Fin n) ℝ) p.1 a * (V : Matrix (Fin n') (Fin n') ℝ) p.2 b *
              X (k a) (l b) ω) := by
      funext ω p
      simpa [U'', V''] using
        sum2_extendMatrix_reindex_pad n n' N hnN hn'N U V s t k hkN l hlN hs ht p.1 p.2
          (fun h c => X h c ω)
    have hfuneq' : (fun ω (p : Fin n × Fin n') =>
        (fun (t : ℕ × ℕ) => X t.1 t.2 ω) (k p.1, l p.2))
        = (fun ω (p : Fin n × Fin n') => X (k p.1) (l p.2) ω) := by
      funext ω p
      rfl
    rw [← hfuneq, ← hfuneq']
    exact hcomp

/-- Check of `IsJointlyRotatable`, on `ℕ²`: it is the definition of the book, `(U ⊗ U) X =ᵈ X`. -/
theorem isJointlyRotatable_iff_forall_extendMatrix [IsProbabilityMeasure P]
    {X : ℕ → ℕ → Ω → ℝ} (hX : ∀ i j, Measurable (X i j)) :
    IsJointlyRotatable X P ↔ ∀ (n : ℕ) (U : Matrix.orthogonalGroup (Fin n) ℝ),
      IdentDistrib
        (fun ω (t : ℕ × ℕ) ↦ ∑ h ∈ Finset.range (max n (t.1 + 1)), ∑ k ∈ Finset.range (max n (t.2 + 1)),
          extendMatrix (U : Matrix (Fin n) (Fin n) ℝ) t.1 h * extendMatrix (U : Matrix (Fin n) (Fin n) ℝ) t.2 k * X h k ω)
        (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) P P := by
  constructor
  · intro hrot n U
    have hmeasL : AEMeasurable (fun ω (t : ℕ × ℕ) =>
        ∑ h ∈ Finset.range (max n (t.1 + 1)), ∑ k ∈ Finset.range (max n (t.2 + 1)),
          extendMatrix (U : Matrix (Fin n) (Fin n) ℝ) t.1 h *
            extendMatrix (U : Matrix (Fin n) (Fin n) ℝ) t.2 k * X h k ω) P :=
      (measurable_extendMatrix_sum hX n U U).aemeasurable
    have hmeasR : AEMeasurable (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) P :=
      (measurable_array hX).aemeasurable
    refine identDistrib_pi_of_forall_finset hmeasL hmeasR ?_
    intro I
    classical
    let N : ℕ := max n (I.sup (fun t : ℕ × ℕ => max (t.1 + 1) (t.2 + 1)))
    have hnN : n ≤ N := le_max_left _ _
    have hlt : ∀ t ∈ I, t.1 < N ∧ t.2 < N := by
      intro t ht
      have hle : max (t.1 + 1) (t.2 + 1) ≤ N :=
        le_trans (Finset.le_sup (f := fun s : ℕ × ℕ => max (s.1 + 1) (s.2 + 1)) ht)
          (le_max_right _ _)
      exact ⟨by have := le_max_left (t.1 + 1) (t.2 + 1); omega,
             by have := le_max_right (t.1 + 1) (t.2 + 1); omega⟩
    let Upad := padOrthogonal n N hnN U
    have hdistN := hrot N (Fin.valEmbedding (n := N)) Upad
    let g : I → Fin N × Fin N := fun t => (⟨t.1.1, (hlt t.1 t.2).1⟩, ⟨t.1.2, (hlt t.1 t.2).2⟩)
    have hproj : Measurable (fun f : Fin N × Fin N → ℝ => fun i : I => f (g i)) :=
      Measurable.of_eval fun i => measurable_pi_apply (g i)
    have hcomp := hdistN.comp hproj
    have hfuneq : (fun ω (i : I) =>
        (fun (t : Fin N × Fin N) =>
          ∑ a : Fin N, ∑ b : Fin N,
            (Upad : Matrix (Fin N) (Fin N) ℝ) t.1 a * (Upad : Matrix (Fin N) (Fin N) ℝ) t.2 b *
              X (Fin.valEmbedding (n := N) a) (Fin.valEmbedding (n := N) b) ω) (g i))
        = (fun ω (i : I) =>
          ∑ h ∈ Finset.range (max n (i.1.1 + 1)), ∑ k ∈ Finset.range (max n (i.1.2 + 1)),
            extendMatrix (U : Matrix (Fin n) (Fin n) ℝ) i.1.1 h *
              extendMatrix (U : Matrix (Fin n) (Fin n) ℝ) i.1.2 k * X h k ω) := by
      funext ω i
      have h := extendMatrix_sum_eq_fin_sum hnN (U : Matrix (Fin n) (Fin n) ℝ)
        (U : Matrix (Fin n) (Fin n) ℝ) (fun h k => X h k ω)
        (hlt i.1 i.2).1 (hlt i.1 i.2).2
      simpa [Upad, g, padOrthogonal_apply] using h.symm
    have hfuneq' : (fun ω (i : I) =>
        (fun (t : Fin N × Fin N) =>
          X (Fin.valEmbedding (n := N) t.1) (Fin.valEmbedding (n := N) t.2) ω) (g i))
        = (fun ω (i : I) => X i.1.1 i.1.2 ω) := by
      funext ω i
      rfl
    rw [← hfuneq, ← hfuneq']
    exact hcomp
  · intro hmat n k U
    classical
    let N : ℕ := max n (Finset.univ.sup (fun a : Fin n => k a + 1))
    have hnN : n ≤ N := le_max_left _ _
    have hkN : ∀ a : Fin n, k a < N := by
      intro a
      have hle : k a + 1 ≤ N := le_trans (Finset.le_sup (f := fun a : Fin n => k a + 1)
        (Finset.mem_univ a)) (le_max_right _ _)
      omega
    obtain ⟨s, hs⟩ := exists_perm_extend_embedding hnN k hkN
    let U'' := reindexOrthogonal (padOrthogonal n N hnN U) s
    have hdist := hmat N U''
    have hproj : Measurable (fun f : ℕ × ℕ → ℝ => fun p : Fin n × Fin n => f (k p.1, k p.2)) :=
      Measurable.of_eval fun p => measurable_pi_apply (k p.1, k p.2)
    have hcomp := hdist.comp hproj
    have hfuneq : (fun ω (p : Fin n × Fin n) =>
        (fun (t : ℕ × ℕ) =>
          ∑ h ∈ Finset.range (max N (t.1 + 1)), ∑ c ∈ Finset.range (max N (t.2 + 1)),
            extendMatrix (U'' : Matrix (Fin N) (Fin N) ℝ) t.1 h *
              extendMatrix (U'' : Matrix (Fin N) (Fin N) ℝ) t.2 c * X h c ω) (k p.1, k p.2))
        = (fun ω (p : Fin n × Fin n) =>
          ∑ a : Fin n, ∑ b : Fin n,
            (U : Matrix (Fin n) (Fin n) ℝ) p.1 a * (U : Matrix (Fin n) (Fin n) ℝ) p.2 b *
              X (k a) (k b) ω) := by
      funext ω p
      simpa [U''] using
        sum2_extendMatrix_reindex_pad n n N hnN hnN U U s s k hkN k hkN hs hs p.1 p.2
          (fun h c => X h c ω)
    have hfuneq' : (fun ω (p : Fin n × Fin n) =>
        (fun (t : ℕ × ℕ) => X t.1 t.2 ω) (k p.1, k p.2))
        = (fun ω (p : Fin n × Fin n) => X (k p.1) (k p.2) ω) := by
      funext ω p
      rfl
    rw [← hfuneq, ← hfuneq']
    exact hcomp

/-- Comparison of `IsSeparatelyRotatable` with `IsRotatable`: the rows of a separately rotatable
array, as random elements of the space of the sequences, form a rotatable sequence. -/
theorem isRotatable_rows_of_isSeparatelyRotatable [IsProbabilityMeasure P]
    {X : ℕ → ℕ → Ω → ℝ} (hX : ∀ i j, Measurable (X i j))
    (hrot : IsSeparatelyRotatable X P) :
    IsRotatable (fun (i : ℕ) (ω : Ω) (j : ℕ) ↦ X i j ω) P := by
  intro n k U
  let L : Ω → (Fin n × ℕ → ℝ) := fun ω p =>
    ∑ a : Fin n, (U : Matrix (Fin n) (Fin n) ℝ) p.1 a * X (k a) p.2 ω
  let R : Ω → (Fin n × ℕ → ℝ) := fun ω p => X (k p.1) p.2 ω
  have hLm : Measurable L := by
    rw [measurable_pi_iff]
    intro p
    simp only [L]
    measurability
  have hRm : Measurable R := by
    rw [measurable_pi_iff]
    intro p
    exact hX (k p.1) p.2
  have hprod : IdentDistrib L R P P := by
    refine identDistrib_pi_of_forall_finset hLm.aemeasurable hRm.aemeasurable ?_
    intro I
    classical
    let m : ℕ := I.sup (fun p : Fin n × ℕ => p.2 + 1)
    have hlt : ∀ p ∈ I, p.2 < m := by
      intro p hp
      have hle : p.2 + 1 ≤ m := Finset.le_sup (f := fun p : Fin n × ℕ => p.2 + 1) hp
      omega
    have hdist := hrot n m k (Fin.valEmbedding (n := m)) U (1 : Matrix.orthogonalGroup (Fin m) ℝ)
    let g : I → Fin n × Fin m := fun p => (p.1.1, ⟨p.1.2, hlt p.1 p.2⟩)
    have hproj : Measurable (fun f : Fin n × Fin m → ℝ => fun p : I => f (g p)) :=
      Measurable.of_eval fun p => measurable_pi_apply (g p)
    have hcomp := hdist.comp hproj
    have hfuneq : (fun ω (p : I) =>
        (fun (t : Fin n × Fin m) =>
          ∑ a : Fin n, ∑ b : Fin m,
            (U : Matrix (Fin n) (Fin n) ℝ) t.1 a *
              (1 : Matrix (Fin m) (Fin m) ℝ) t.2 b * X (k a) (b.val) ω) (g p))
        = (fun ω (p : I) => L ω p.1) := by
      funext ω p
      have hinner : ∀ a : Fin n,
          (∑ b : Fin m, (U : Matrix (Fin n) (Fin n) ℝ) p.1.1 a *
            (1 : Matrix (Fin m) (Fin m) ℝ) ⟨p.1.2, hlt p.1 p.2⟩ b * X (k a) b.val ω)
          = (U : Matrix (Fin n) (Fin n) ℝ) p.1.1 a * X (k a) p.1.2 ω := by
        intro a
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum]
        congr 1
        exact congrFun (Matrix.one_mulVec fun b : Fin m => X (k a) b.val ω) ⟨p.1.2, hlt p.1 p.2⟩
      simp only [g, L]
      exact Finset.sum_congr rfl (fun a _ => hinner a)
    have hfuneq' : (fun ω (p : I) =>
        (fun (t : Fin n × Fin m) => X (k t.1) t.2.val ω) (g p))
        = (fun ω (p : I) => R ω p.1) := by
      funext ω p
      rfl
    rw [← hfuneq, ← hfuneq']
    exact hcomp
  have hcurried := hprod.comp (MeasurableEquiv.curry (Fin n) ℕ ℝ).measurable
  have hfin : IdentDistrib (fun ω (i : Fin n) (j : ℕ) =>
      ∑ a : Fin n, (U : Matrix (Fin n) (Fin n) ℝ) i a * X (k a) j ω)
      (fun ω (i : Fin n) (j : ℕ) => X (k i) j ω) P P := by
    convert hcurried using 1
    · funext ω i j
      rfl
    · funext ω i j
      rfl
  convert hfin using 1
  funext ω i
  ext j
  simp [Pi.smul_apply, smul_eq_mul]

end Kallenberg.Internal.Exchangeability
