/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.UnitInterval

/-! # Partitions of the interval `[0, 1]`

Telescoping sums over the intervals of a partition, the lengths `bridgeWeight` of these intervals,
and the partitions of `[0, 1]` that contain given times. The lengths of the intervals are weights of
sum `1`; the averages of numbers `exp (i x)` for such weights are bounded by `1`. -/

@[expose] public section

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-! ### Telescoping sums -/

section Telescoping

variable {V : Type*} [AddCommGroup V]

/-- The sum of the increments of a finite sequence is the difference of its last and first terms. -/
theorem sum_succ_sub_castSucc : ∀ {K : ℕ} (F : Fin (K + 1) → V), ∑ k : Fin K, (F k.succ - F k.castSucc) = F (Fin.last K) - F 0
  | 0, F => by simp
  | K + 1, F => by
    rw [Fin.sum_univ_castSucc]
    have h := sum_succ_sub_castSucc fun k : Fin (K + 1) ↦ F k.castSucc
    simp only [← Fin.succ_castSucc] at h
    rw [h, Fin.castSucc_zero, Fin.succ_last]
    abel

/-- The sum of the increments of a finite sequence between the indices `a` and `b` is the difference
of the terms of index `b` and `a`. -/
theorem sum_ite_succ_sub_castSucc {K : ℕ} (F : Fin (K + 1) → V) {a b : Fin (K + 1)} (hab : a ≤ b) :
    ∑ k : Fin K, (if a ≤ k.castSucc ∧ k.succ ≤ b then F k.succ - F k.castSucc else 0) = F b - F a := by
  have h := sum_succ_sub_castSucc fun k ↦ F (max a (min k b))
  have h0 : max a (min (0 : Fin (K + 1)) b) = a := by rw [min_eq_left (Fin.zero_le b), max_eq_left (Fin.zero_le a)]
  have h1 : max a (min (Fin.last K) b) = b := by rw [min_eq_right (Fin.le_last b), max_eq_right hab]
  simp only [h0, h1] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk' : k.castSucc ≤ k.succ := Fin.castSucc_le_succ k
  split_ifs with hk
  · rw [min_eq_left hk.2, max_eq_right (hk.1.trans hk'), min_eq_left (hk'.trans hk.2), max_eq_right hk.1]
  · have h2 : max a (min k.succ b) = max a (min k.castSucc b) := by
      rcases not_and_or.1 hk with h3 | h3
      · have h4 : k.succ ≤ a := Fin.castSucc_lt_iff_succ_le.1 (not_le.1 h3)
        rw [max_eq_left ((min_le_left _ _).trans h4), max_eq_left ((min_le_left _ _).trans (hk'.trans h4))]
      · have h4 : b ≤ k.castSucc := Fin.le_castSucc_iff.2 (not_le.1 h3)
        rw [min_eq_right (h4.trans hk'), min_eq_right h4]
    rw [h2, sub_self]

/-- The sum of the increments of a finite sequence up to the index `b` is the difference of the
terms of index `b` and `0`. -/
theorem sum_ite_succ_le {K : ℕ} (F : Fin (K + 1) → V) (b : Fin (K + 1)) :
    ∑ k : Fin K, (if k.succ ≤ b then F k.succ - F k.castSucc else 0) = F b - F 0 := by
  simpa only [Fin.zero_le, true_and] using sum_ite_succ_sub_castSucc F (Fin.zero_le b)

end Telescoping

/-! ### Partitions -/

/-- Finitely many times are among the points of a partition of `[0, 1]`. -/
theorem exists_strictMono_partition {ι : Type*} [Finite ι] (t : ι → I) :
    ∃ (K : ℕ) (r : Fin (K + 1) → I) (a : ι → Fin (K + 1)), StrictMono r ∧ r 0 = 0 ∧ r (Fin.last K) = 1 ∧ ∀ i, r (a i) = t i := by
  classical
  have := Fintype.ofFinite ι
  let S : Finset I := insert 0 (insert 1 (Finset.univ.image t))
  obtain ⟨K, hK⟩ : ∃ K, S.card = K + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem (Finset.mem_insert_self 0 _))
  have hr (x : I) (hx : x ∈ S) : ∃ k, S.orderEmbOfFin hK k = x := by
    have h : x ∈ Set.range (S.orderEmbOfFin hK) := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact h
  have h0 : (0 : I) ∈ S := by simp [S]
  have h1 : (1 : I) ∈ S := by simp [S]
  have ht (i : ι) : t i ∈ S := by simp [S]
  choose a ha using fun i ↦ hr _ (ht i)
  refine ⟨K, S.orderEmbOfFin hK, a, (S.orderEmbOfFin hK).strictMono, ?_, ?_, ha⟩
  · obtain ⟨k, hk⟩ := hr 0 h0
    refine le_antisymm ?_ unitInterval.nonneg'
    rw [← hk]
    exact (S.orderEmbOfFin hK).monotone (Fin.zero_le k)
  · obtain ⟨k, hk⟩ := hr 1 h1
    refine le_antisymm unitInterval.le_one' ?_
    rw [← hk]
    exact (S.orderEmbOfFin hK).monotone (Fin.le_last k)

/-- The length of the interval `(t k, t (k + 1)]` of a monotone family of times
`t : Fin (K + 1) → I`. -/
noncomputable def bridgeWeight {K : ℕ} (t : Fin (K + 1) → I) (k : Fin K) : ℝ :=
  (t k.succ : ℝ) - (t k.castSucc : ℝ)

/-- The lengths of the intervals of a partition are nonnegative. -/
theorem bridgeWeight_nonneg {K : ℕ} {t : Fin (K + 1) → I} (ht : Monotone t) (k : Fin K) : 0 ≤ bridgeWeight t k :=
  sub_nonneg.2 (ht (Fin.castSucc_le_succ k))

/-- The lengths of the intervals of a partition of `[0, 1]` have the sum `1`. -/
theorem sum_bridgeWeight {K : ℕ} {t : Fin (K + 1) → I} (ht0 : t 0 = 0) (htK : t (Fin.last K) = 1) :
    ∑ k, bridgeWeight t k = 1 := by
  have h := sum_succ_sub_castSucc fun k ↦ (t k : ℝ)
  simp only [ht0, htK, Set.Icc.coe_one, Set.Icc.coe_zero, sub_zero] at h
  exact h

/-- For weights of sum `1`, the average of numbers `exp (i x)` is bounded by `1`. -/
theorem norm_sum_mul_exp_le_one {κ : Type*} [Fintype κ] {p : κ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) (f : κ → ℝ) :
    ‖∑ k, (p k : ℂ) * Complex.exp (Complex.I * (f k : ℂ))‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  rw [← hp1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp0 k), Complex.norm_exp_I_mul_ofReal, mul_one]

end Kallenberg.Internal.Exchangeability
