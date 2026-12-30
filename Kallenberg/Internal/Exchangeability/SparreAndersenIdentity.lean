/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.RandomWalk.FirstMaximum
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsSequence

/-! # Auxiliary results: Sparre Andersen's identity

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.PredictableSampling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Exchangeability

/-! ### Finite sums of increments and first maximum times -/

private noncomputable def partialSumWalk {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if (i : ℕ) < k then x i else 0

private noncomputable def positivePartialSumCount (n : ℕ) (w : ℕ → ℝ) : ℕ :=
  ∑ k ∈ Finset.range n, if 0 < w (k + 1) then 1 else 0

private noncomputable def firstArgMax : ℕ → (ℕ → ℝ) → ℕ
  | 0, _ => 0
  | n + 1, w => if w (firstArgMax n w) < w (n + 1) then n + 1 else firstArgMax n w

private lemma positivePartialSumCount_succ (n : ℕ) (w : ℕ → ℝ) :
    positivePartialSumCount (n + 1) w =
      positivePartialSumCount n w + if 0 < w (n + 1) then 1 else 0 :=
  Finset.sum_range_succ _ _

private lemma positivePartialSumCount_congr {n : ℕ} {w w' : ℕ → ℝ}
    (h : ∀ k ≤ n, w k = w' k) : positivePartialSumCount n w = positivePartialSumCount n w' :=
  Finset.sum_congr rfl fun k hk ↦ by rw [h (k + 1) (Finset.mem_range.1 hk)]

private lemma firstArgMax_spec (n : ℕ) (w : ℕ → ℝ) :
    firstArgMax n w ≤ n ∧ (∀ j < firstArgMax n w, w j < w (firstArgMax n w)) ∧
      ∀ j ≤ n, w j ≤ w (firstArgMax n w) := by
  induction n with
  | zero => simp [firstArgMax]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [firstArgMax]
    split_ifs with h
    · refine ⟨le_rfl, fun j hj ↦ (h3 j (by omega)).trans_lt h, fun j hj ↦ ?_⟩
      rcases Nat.le_succ_iff.1 hj with hj | rfl
      · exact ((h3 j hj).trans_lt h).le
      · exact le_rfl
    · refine ⟨h1.trans n.le_succ, h2, fun j hj ↦ ?_⟩
      rcases Nat.le_succ_iff.1 hj with hj | rfl
      · exact h3 j hj
      · exact not_lt.1 h

private lemma firstArgMax_eq {n m : ℕ} {w : ℕ → ℝ} (h1 : m ≤ n)
    (h2 : ∀ j < m, w j < w m) (h3 : ∀ j ≤ n, w j ≤ w m) : firstArgMax n w = m := by
  obtain ⟨g1, g2, g3⟩ := firstArgMax_spec n w
  rcases lt_trichotomy (firstArgMax n w) m with h | h | h
  · exact absurd (h2 _ h) (not_lt.2 (g3 m h1))
  · exact h
  · exact absurd (g2 _ h) (not_lt.2 (h3 _ g1))

private lemma firstArgMax_congr {n : ℕ} {w w' : ℕ → ℝ}
    (h : ∀ k ≤ n, w k = w' k) : firstArgMax n w = firstArgMax n w' := by
  obtain ⟨g1, g2, g3⟩ := firstArgMax_spec n w'
  refine firstArgMax_eq g1 (fun j hj ↦ ?_) fun j hj ↦ ?_
  · rw [h j (hj.le.trans g1), h _ g1]
    exact g2 j hj
  · rw [h j hj, h _ g1]
    exact g3 j hj

private lemma measurable_positivePartialSumCount (n : ℕ) :
    Measurable (positivePartialSumCount n) :=
  Finset.measurable_fun_sum _ fun _ _ ↦ Measurable.ite
    (measurableSet_lt measurable_const (measurable_pi_apply _)) measurable_const measurable_const

private lemma measurable_firstArgMax (n : ℕ) : Measurable (firstArgMax n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h : Measurable fun w : ℕ → ℝ ↦ w (firstArgMax n w) :=
      (measurable_from_prod_countable_right (f := fun p : ℕ × (ℕ → ℝ) ↦ p.2 p.1)
        fun k ↦ measurable_pi_apply k).comp (ih.prodMk measurable_id)
    exact Measurable.ite (measurableSet_lt h (measurable_pi_apply _)) measurable_const ih

private lemma measurable_partialSumWalk (n : ℕ) : Measurable (partialSumWalk (n := n)) := by
  refine measurable_pi_iff.2 fun k ↦ Finset.measurable_fun_sum _ fun i _ ↦ ?_
  by_cases h : (i : ℕ) < k
  · simpa only [h, ite_true] using measurable_pi_apply i
  · simp only [h, ite_false, measurable_const]

private lemma partialSumWalk_zero {n : ℕ} (x : Fin n → ℝ) : partialSumWalk x 0 = 0 := by
  simp [partialSumWalk]

private lemma partialSumWalk_self {n : ℕ} (x : Fin n → ℝ) :
    partialSumWalk x n = ∑ i, x i := by simp [partialSumWalk]

private lemma partialSumWalk_init {n : ℕ} (x : Fin (n + 1) → ℝ) {k : ℕ} (hk : k ≤ n) :
    partialSumWalk x k = partialSumWalk (fun i ↦ x i.castSucc) k := by
  simp [partialSumWalk, Fin.sum_univ_castSucc, not_lt.2 hk]

private lemma partialSumWalk_succ {n : ℕ} (x : Fin (n + 1) → ℝ) (k : ℕ) :
    partialSumWalk x (k + 1) = x 0 + partialSumWalk (fun i ↦ x i.succ) k := by
  simp [partialSumWalk, Fin.sum_univ_succ]

private lemma firstArgMax_walk_of_nonpos {n : ℕ} (x : Fin (n + 1) → ℝ)
    (h : ∑ i, x i ≤ 0) :
    firstArgMax (n + 1) (partialSumWalk x) =
      firstArgMax n (partialSumWalk fun i ↦ x i.castSucc) := by
  have h1 : firstArgMax n (partialSumWalk x) =
      firstArgMax n (partialSumWalk fun i ↦ x i.castSucc) :=
    firstArgMax_congr fun k hk ↦ partialSumWalk_init x hk
  have h2 := (firstArgMax_spec n (partialSumWalk x)).2.2 0 n.zero_le
  rw [partialSumWalk_zero] at h2
  rw [firstArgMax, ite_eq_right (by rw [partialSumWalk_self]; exact not_lt.2 (h.trans h2)), h1]

private lemma firstArgMax_walk_of_pos {n : ℕ} (x : Fin (n + 1) → ℝ)
    (h : 0 < ∑ i, x i) :
    firstArgMax (n + 1) (partialSumWalk x) =
      firstArgMax n (partialSumWalk fun i ↦ x i.succ) + 1 := by
  obtain ⟨g1, g2, g3⟩ := firstArgMax_spec n (partialSumWalk fun i ↦ x i.succ)
  have h0 : partialSumWalk x 0 <
      partialSumWalk x (firstArgMax n (partialSumWalk fun i ↦ x i.succ) + 1) := by
    rw [partialSumWalk_zero]
    refine h.trans_le ?_
    rw [← partialSumWalk_self, partialSumWalk_succ, partialSumWalk_succ]
    exact add_le_add_right (g3 n le_rfl) _
  refine firstArgMax_eq (by omega) (fun j hj ↦ ?_) fun j hj ↦ ?_
  · cases j with
    | zero => exact h0
    | succ j =>
      rw [partialSumWalk_succ, partialSumWalk_succ]
      exact add_lt_add_right (g2 j (by omega)) _
  · cases j with
    | zero => exact h0.le
    | succ j =>
      rw [partialSumWalk_succ, partialSumWalk_succ]
      exact add_le_add_right (g3 j (by omega)) _

private lemma positivePartialSumCount_walk {n : ℕ} (x : Fin (n + 1) → ℝ) :
    positivePartialSumCount (n + 1) (partialSumWalk x) =
      positivePartialSumCount n (partialSumWalk fun i ↦ x i.castSucc) +
        if 0 < ∑ i, x i then 1 else 0 := by
  rw [positivePartialSumCount_succ, positivePartialSumCount_congr fun k hk ↦ partialSumWalk_init x hk,
    partialSumWalk_self]

private lemma firstMaxTime_eq_firstArgMax (x : ℕ → ℝ) (n : ℕ) :
    firstMaxTime x n = firstArgMax n x := by
  obtain ⟨h1, h2, h3⟩ := Kallenberg.Internal.RandomWalk.firstMaxTime_spec x n
  exact (firstArgMax_eq h1 h3 h2).symm

/-! ### Permutations of a finite sequence -/

private def permuteFin {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ x (σ i)

private def initPerm {n : ℕ} (x : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1))) : Fin n → ℝ :=
  fun i ↦ x (σ i.castSucc)

private def tailPerm {n : ℕ} (x : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1))) : Fin n → ℝ :=
  fun i ↦ x (σ i.succ)

private def chooseTail {n : ℕ} (x : Fin (n + 1) → ℝ) (p : Fin (n + 1)) : Fin n → ℝ :=
  fun i ↦ x ((Equiv.swap (0 : Fin (n + 1)) p) i.succ)

private lemma measurable_permuteFin {n : ℕ} (σ : Equiv.Perm (Fin n)) : Measurable (permuteFin σ) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  simpa [permuteFin] using measurable_pi_apply (σ i)

private lemma sum_init_eq_sum_tail {M : Type*} [AddCommMonoid M] (n : ℕ)
    (x : Fin (n + 1) → ℝ) (f : (Fin n → ℝ) → M) :
    (∑ σ : Equiv.Perm (Fin (n + 1)), f (initPerm x σ)) =
      ∑ σ : Equiv.Perm (Fin (n + 1)), f (tailPerm x σ) := by
  calc
    (∑ σ : Equiv.Perm (Fin (n + 1)), f (initPerm x σ)) =
        ∑ σ : Equiv.Perm (Fin (n + 1)),
          f (initPerm x (σ * finRotate (n + 1))) :=
      (Equiv.sum_comp (Equiv.mulRight (finRotate (n + 1)))
        (fun τ : Equiv.Perm (Fin (n + 1)) ↦ f (initPerm x τ))).symm
    _ = ∑ σ : Equiv.Perm (Fin (n + 1)), f (tailPerm x σ) := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 1
      funext i
      simp [initPerm, tailPerm, Equiv.Perm.mul_apply]

private lemma sum_tail_perm {M : Type*} [AddCommMonoid M] (n : ℕ)
    (x : Fin (n + 1) → ℝ) (f : (Fin n → ℝ) → M) :
    (∑ σ : Equiv.Perm (Fin (n + 1)), f (tailPerm x σ)) =
      ∑ p : Fin (n + 1), ∑ e : Equiv.Perm (Fin n), f (permuteFin e (chooseTail x p)) := by
  let g : Equiv.Perm (Fin (n + 1)) → M := fun σ ↦ f (tailPerm x σ)
  calc
    (∑ σ : Equiv.Perm (Fin (n + 1)), f (tailPerm x σ)) =
        ∑ pe : Fin (n + 1) × Equiv.Perm (Fin n), g (Equiv.Perm.decomposeFin.symm pe) :=
      (Equiv.sum_comp Equiv.Perm.decomposeFin.symm g).symm
    _ = ∑ p : Fin (n + 1), ∑ e : Equiv.Perm (Fin n),
        g (Equiv.Perm.decomposeFin.symm (p, e)) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ p : Fin (n + 1), ∑ e : Equiv.Perm (Fin n), f (permuteFin e (chooseTail x p)) := by
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      change f (tailPerm x (Equiv.Perm.decomposeFin.symm (p, e))) =
        f (permuteFin e (chooseTail x p))
      congr 1
      funext i
      simp [tailPerm, chooseTail, permuteFin, Equiv.Perm.decomposeFin_symm_apply_succ]

private lemma sum_tail_eq_of_forall_p {M : Type*} [AddCommMonoid M] (n : ℕ)
    (x : Fin (n + 1) → ℝ) (f g : (Fin n → ℝ) → M)
    (h : ∀ p : Fin (n + 1),
      (∑ e : Equiv.Perm (Fin n), f (permuteFin e (chooseTail x p))) =
        ∑ e : Equiv.Perm (Fin n), g (permuteFin e (chooseTail x p))) :
    (∑ σ : Equiv.Perm (Fin (n + 1)), f (tailPerm x σ)) =
      ∑ σ : Equiv.Perm (Fin (n + 1)), g (tailPerm x σ) := by
  rw [sum_tail_perm n x f, sum_tail_perm n x g]
  exact Finset.sum_congr rfl fun p _ ↦ h p

private lemma positivePartialSumCount_walk_perm {n : ℕ} (x : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    positivePartialSumCount (n + 1) (partialSumWalk (permuteFin σ x)) =
      positivePartialSumCount n (partialSumWalk (initPerm x σ)) +
        if 0 < ∑ i : Fin (n + 1), x i then 1 else 0 := by
  have h := positivePartialSumCount_walk (x := permuteFin σ x)
  have hsum : ∑ i : Fin (n + 1), permuteFin σ x i = ∑ i : Fin (n + 1), x i := by
    simpa [permuteFin] using Equiv.sum_comp σ x
  rw [h, hsum]
  rfl

private lemma firstArgMax_walk_perm_of_nonpos {n : ℕ} (x : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (h : ∑ i : Fin (n + 1), x i ≤ 0) :
    firstArgMax (n + 1) (partialSumWalk (permuteFin σ x)) =
      firstArgMax n (partialSumWalk (initPerm x σ)) := by
  have hsum : ∑ i : Fin (n + 1), permuteFin σ x i = ∑ i : Fin (n + 1), x i := by
    simpa [permuteFin] using Equiv.sum_comp σ x
  have h' : ∑ i : Fin (n + 1), permuteFin σ x i ≤ 0 := by rwa [hsum]
  have hgen := firstArgMax_walk_of_nonpos (x := permuteFin σ x) h'
  exact hgen

private lemma firstArgMax_walk_perm_of_pos {n : ℕ} (x : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (h : 0 < ∑ i : Fin (n + 1), x i) :
    firstArgMax (n + 1) (partialSumWalk (permuteFin σ x)) =
      firstArgMax n (partialSumWalk (tailPerm x σ)) + 1 := by
  have hsum : ∑ i : Fin (n + 1), permuteFin σ x i = ∑ i : Fin (n + 1), x i := by
    simpa [permuteFin] using Equiv.sum_comp σ x
  have h' : 0 < ∑ i : Fin (n + 1), permuteFin σ x i := by rwa [hsum]
  have hgen := firstArgMax_walk_of_pos (x := permuteFin σ x) h'
  exact hgen

private lemma sum_indicator_posCount_perm_eq_sum_indicator_argMax_perm (n : ℕ)
    (x : Fin n → ℝ) (j : ℕ) :
    (∑ σ : Equiv.Perm (Fin n),
      if positivePartialSumCount n (partialSumWalk (permuteFin σ x)) = j then (1 : ℝ≥0∞) else 0) =
      ∑ σ : Equiv.Perm (Fin n),
        if firstArgMax n (partialSumWalk (permuteFin σ x)) = j then (1 : ℝ≥0∞) else 0 := by
  classical
  induction n generalizing j with
  | zero =>
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hpc : positivePartialSumCount 0 (partialSumWalk (permuteFin σ x)) = 0 := by
      simp [positivePartialSumCount]
    have hfm : firstArgMax 0 (partialSumWalk (permuteFin σ x)) = 0 := rfl
    rw [hpc, hfm]
  | succ n ih =>
    by_cases hs : ∑ i : Fin (n + 1), x i ≤ 0
    · have hN : (∑ σ : Equiv.Perm (Fin (n + 1)),
          if positivePartialSumCount (n + 1) (partialSumWalk (permuteFin σ x)) = j then
            (1 : ℝ≥0∞) else 0) =
          ∑ σ : Equiv.Perm (Fin (n + 1)),
            if positivePartialSumCount n (partialSumWalk (initPerm x σ)) = j then
              (1 : ℝ≥0∞) else 0 := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [positivePartialSumCount_walk_perm x σ, ite_eq_right (not_lt.mpr hs), add_zero]
      have hM : (∑ σ : Equiv.Perm (Fin (n + 1)),
          if firstArgMax (n + 1) (partialSumWalk (permuteFin σ x)) = j then
            (1 : ℝ≥0∞) else 0) =
          ∑ σ : Equiv.Perm (Fin (n + 1)),
            if firstArgMax n (partialSumWalk (initPerm x σ)) = j then
              (1 : ℝ≥0∞) else 0 := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [firstArgMax_walk_perm_of_nonpos x σ hs]
      rw [hN, hM]
      rw [sum_init_eq_sum_tail n x
            (fun y ↦ if positivePartialSumCount n (partialSumWalk y) = j then (1 : ℝ≥0∞) else 0),
          sum_init_eq_sum_tail n x
            (fun y ↦ if firstArgMax n (partialSumWalk y) = j then (1 : ℝ≥0∞) else 0)]
      exact sum_tail_eq_of_forall_p n x
        (fun y ↦ if positivePartialSumCount n (partialSumWalk y) = j then (1 : ℝ≥0∞) else 0)
        (fun y ↦ if firstArgMax n (partialSumWalk y) = j then (1 : ℝ≥0∞) else 0)
        fun p ↦ ih (chooseTail x p) j
    · have hpos : 0 < ∑ i : Fin (n + 1), x i := lt_of_not_ge hs
      cases j with
      | zero =>
        have hN0 : ∀ σ : Equiv.Perm (Fin (n + 1)),
            positivePartialSumCount (n + 1) (partialSumWalk (permuteFin σ x)) ≠ 0 := by
          intro σ
          rw [positivePartialSumCount_walk_perm x σ, ite_eq_left hpos]
          omega
        have hM0 : ∀ σ : Equiv.Perm (Fin (n + 1)),
            firstArgMax (n + 1) (partialSumWalk (permuteFin σ x)) ≠ 0 := by
          intro σ
          rw [firstArgMax_walk_perm_of_pos x σ hpos]
          omega
        simp [hN0, hM0]
      | succ k =>
        have hN : (∑ σ : Equiv.Perm (Fin (n + 1)),
            if positivePartialSumCount (n + 1) (partialSumWalk (permuteFin σ x)) = k + 1 then
              (1 : ℝ≥0∞) else 0) =
            ∑ σ : Equiv.Perm (Fin (n + 1)),
              if positivePartialSumCount n (partialSumWalk (initPerm x σ)) = k then
                (1 : ℝ≥0∞) else 0 := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [positivePartialSumCount_walk_perm x σ, ite_eq_left hpos]
          simp
        have hM : (∑ σ : Equiv.Perm (Fin (n + 1)),
            if firstArgMax (n + 1) (partialSumWalk (permuteFin σ x)) = k + 1 then
              (1 : ℝ≥0∞) else 0) =
            ∑ σ : Equiv.Perm (Fin (n + 1)),
              if firstArgMax n (partialSumWalk (tailPerm x σ)) = k then
                (1 : ℝ≥0∞) else 0 := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [firstArgMax_walk_perm_of_pos x σ hpos]
          simp
        rw [hN, hM]
        rw [sum_init_eq_sum_tail n x
          (fun y ↦ if positivePartialSumCount n (partialSumWalk y) = k then (1 : ℝ≥0∞) else 0)]
        exact sum_tail_eq_of_forall_p n x
          (fun y ↦ if positivePartialSumCount n (partialSumWalk y) = k then (1 : ℝ≥0∞) else 0)
          (fun y ↦ if firstArgMax n (partialSumWalk y) = k then (1 : ℝ≥0∞) else 0)
          fun p ↦ ih (chooseTail x p) k

private lemma positivePartialSumCount_le (n : ℕ) (w : ℕ → ℝ) :
    positivePartialSumCount n w ≤ n := by
  unfold positivePartialSumCount
  calc
    (∑ k ∈ Finset.range n, if 0 < w (k + 1) then 1 else 0) ≤
        ∑ _k ∈ Finset.range n, 1 := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      split_ifs <;> simp
    _ = n := by simp

private lemma firstArgMax_le (n : ℕ) (w : ℕ → ℝ) : firstArgMax n w ≤ n :=
  (firstArgMax_spec n w).1

private lemma sum_indicator_eq_of_fiber {n : ℕ} {α : Type*} [Fintype α]
    {s : ℝ} {D : Set (ℝ × ℕ)} {f g : α → ℕ}
    (hf : ∀ a, f a ≤ n) (hg : ∀ a, g a ≤ n)
    (hfib : ∀ j ∈ Finset.range (n + 1),
      (∑ a, if f a = j then (1 : ℝ≥0∞) else 0) =
        ∑ a, if g a = j then (1 : ℝ≥0∞) else 0) :
    (∑ a, ({a | (s, f a) ∈ D}.indicator (fun _ : α ↦ (1 : ℝ≥0∞)) a)) =
      ∑ a, ({a | (s, g a) ∈ D}.indicator (fun _ : α ↦ (1 : ℝ≥0∞)) a) := by
  classical
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have hexpand : ∀ (h : α → ℕ), (∀ a, h a ≤ n) →
      (∑ a, if (s, h a) ∈ D then (1 : ℝ≥0∞) else 0) =
        ∑ j ∈ Finset.range (n + 1),
          if (s, j) ∈ D then (∑ a, if h a = j then (1 : ℝ≥0∞) else 0) else 0 := by
    intro h hle
    calc
      (∑ a, if (s, h a) ∈ D then (1 : ℝ≥0∞) else 0) =
          ∑ a, ∑ j ∈ Finset.range (n + 1),
            if h a = j ∧ (s, j) ∈ D then (1 : ℝ≥0∞) else 0 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hmem : h a ∈ Finset.range (n + 1) :=
          Finset.mem_range.2 (Nat.lt_succ_of_le (hle a))
        rw [Finset.sum_eq_single (h a)]
        · by_cases hD : (s, h a) ∈ D <;> simp [hD]
        · intro j _ hne
          have hne' : h a ≠ j := Ne.symm hne
          simp [hne']
        · intro hnot
          exact (hnot hmem).elim
      _ = ∑ j ∈ Finset.range (n + 1), ∑ a,
            if h a = j ∧ (s, j) ∈ D then (1 : ℝ≥0∞) else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ j ∈ Finset.range (n + 1),
            if (s, j) ∈ D then (∑ a, if h a = j then (1 : ℝ≥0∞) else 0) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hD : (s, j) ∈ D <;> simp [hD]
  rw [hexpand f hf, hexpand g hg]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hfib j hj]

private theorem measure_map_pair_eq_of_sum_perm_counts (n : ℕ) {L : Measure (Fin n → ℝ)}
    (hLinv : ∀ σ : Equiv.Perm (Fin n), L.map (permuteFin σ) = L) :
    L.map (fun x : Fin n → ℝ ↦ (∑ i, x i, positivePartialSumCount n (partialSumWalk x))) =
      L.map (fun x : Fin n → ℝ ↦ (∑ i, x i, firstArgMax n (partialSumWalk x))) := by
  classical
  let uN : (Fin n → ℝ) → ℝ × ℕ :=
    fun x ↦ (∑ i, x i, positivePartialSumCount n (partialSumWalk x))
  let uM : (Fin n → ℝ) → ℝ × ℕ :=
    fun x ↦ (∑ i, x i, firstArgMax n (partialSumWalk x))
  have hsumMeas : Measurable fun x : Fin n → ℝ ↦ ∑ i, x i :=
    Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i
  have hNmeas : Measurable uN :=
    hsumMeas.prodMk ((measurable_positivePartialSumCount n).comp (measurable_partialSumWalk n))
  have hMmeas : Measurable uM :=
    hsumMeas.prodMk ((measurable_firstArgMax n).comp (measurable_partialSumWalk n))
  refine Measure.ext fun D hD ↦ ?_
  rw [Measure.map_apply hNmeas hD, Measure.map_apply hMmeas hD]
  have hinvN (σ : Equiv.Perm (Fin n)) :
      L (uN ⁻¹' D) = L ((uN ∘ permuteFin σ) ⁻¹' D) := by
    have h := congrArg (fun μ : Measure (Fin n → ℝ) ↦ μ (uN ⁻¹' D)) (hLinv σ)
    rw [Measure.map_apply (measurable_permuteFin σ) (hNmeas hD)] at h
    exact h.symm
  have hinvM (σ : Equiv.Perm (Fin n)) :
      L (uM ⁻¹' D) = L ((uM ∘ permuteFin σ) ⁻¹' D) := by
    have h := congrArg (fun μ : Measure (Fin n → ℝ) ↦ μ (uM ⁻¹' D)) (hLinv σ)
    rw [Measure.map_apply (measurable_permuteFin σ) (hMmeas hD)] at h
    exact h.symm
  have hNchain :
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) * L (uN ⁻¹' D) =
        ∫⁻ x, ∑ σ : Equiv.Perm (Fin n),
          if uN (permuteFin σ x) ∈ D then (1 : ℝ≥0∞) else 0 ∂L := by
    calc
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) * L (uN ⁻¹' D) =
          ∑ σ : Equiv.Perm (Fin n), L (uN ⁻¹' D) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ σ : Equiv.Perm (Fin n), L ((uN ∘ permuteFin σ) ⁻¹' D) := by
        exact Finset.sum_congr rfl fun σ _ ↦ hinvN σ
      _ = ∑ σ : Equiv.Perm (Fin n), ∫⁻ x,
            ((uN ∘ permuteFin σ) ⁻¹' D).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) x ∂L := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        exact (lintegral_indicator_one (μ := L) ((hNmeas.comp (measurable_permuteFin σ)) hD)).symm
      _ = ∫⁻ x, ∑ σ : Equiv.Perm (Fin n),
            ((uN ∘ permuteFin σ) ⁻¹' D).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) x ∂L := by
        simpa using (lintegral_finsetSum Finset.univ
          (f := fun σ x ↦ ((uN ∘ permuteFin σ) ⁻¹' D).indicator
            (1 : (Fin n → ℝ) → ℝ≥0∞) x)
          (fun σ _ ↦ (measurable_const : Measurable fun _ : Fin n → ℝ ↦ (1 : ℝ≥0∞)).indicator
            ((hNmeas.comp (measurable_permuteFin σ)) hD))).symm
      _ = ∫⁻ x, ∑ σ : Equiv.Perm (Fin n),
            if uN (permuteFin σ x) ∈ D then (1 : ℝ≥0∞) else 0 ∂L := by
        refine lintegral_congr fun x ↦ ?_
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        by_cases hmem : uN (permuteFin σ x) ∈ D <;> simp [Set.indicator, hmem]
  have hMchain :
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) * L (uM ⁻¹' D) =
        ∫⁻ x, ∑ σ : Equiv.Perm (Fin n),
          if uM (permuteFin σ x) ∈ D then (1 : ℝ≥0∞) else 0 ∂L := by
    calc
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) * L (uM ⁻¹' D) =
          ∑ σ : Equiv.Perm (Fin n), L (uM ⁻¹' D) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ σ : Equiv.Perm (Fin n), L ((uM ∘ permuteFin σ) ⁻¹' D) := by
        exact Finset.sum_congr rfl fun σ _ ↦ hinvM σ
      _ = ∑ σ : Equiv.Perm (Fin n), ∫⁻ x,
            ((uM ∘ permuteFin σ) ⁻¹' D).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) x ∂L := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        exact (lintegral_indicator_one (μ := L) ((hMmeas.comp (measurable_permuteFin σ)) hD)).symm
      _ = ∫⁻ x, ∑ σ : Equiv.Perm (Fin n),
            ((uM ∘ permuteFin σ) ⁻¹' D).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) x ∂L := by
        simpa using (lintegral_finsetSum Finset.univ
          (f := fun σ x ↦ ((uM ∘ permuteFin σ) ⁻¹' D).indicator
            (1 : (Fin n → ℝ) → ℝ≥0∞) x)
          (fun σ _ ↦ (measurable_const : Measurable fun _ : Fin n → ℝ ↦ (1 : ℝ≥0∞)).indicator
            ((hMmeas.comp (measurable_permuteFin σ)) hD))).symm
      _ = ∫⁻ x, ∑ σ : Equiv.Perm (Fin n),
            if uM (permuteFin σ x) ∈ D then (1 : ℝ≥0∞) else 0 ∂L := by
        refine lintegral_congr fun x ↦ ?_
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        by_cases hmem : uM (permuteFin σ x) ∈ D <;> simp [Set.indicator, hmem]
  have hpoint (x : Fin n → ℝ) :
      (∑ σ : Equiv.Perm (Fin n),
        if uN (permuteFin σ x) ∈ D then (1 : ℝ≥0∞) else 0) =
        ∑ σ : Equiv.Perm (Fin n),
          if uM (permuteFin σ x) ∈ D then (1 : ℝ≥0∞) else 0 := by
    have hsumσ (σ : Equiv.Perm (Fin n)) :
        ∑ i : Fin n, permuteFin σ x i = ∑ i : Fin n, x i := by
      simpa [permuteFin] using Equiv.sum_comp σ x
    have h := sum_indicator_eq_of_fiber (n := n) (α := Equiv.Perm (Fin n))
      (s := ∑ i : Fin n, x i) (D := D)
      (f := fun σ ↦ positivePartialSumCount n (partialSumWalk (permuteFin σ x)))
      (g := fun σ ↦ firstArgMax n (partialSumWalk (permuteFin σ x)))
      (fun σ ↦ positivePartialSumCount_le n _) (fun σ ↦ firstArgMax_le n _)
      (fun j _ ↦ sum_indicator_posCount_perm_eq_sum_indicator_argMax_perm n x j)
    simpa [uN, uM, hsumσ, Set.indicator_apply] using h
  have hcardpos : 0 < Fintype.card (Equiv.Perm (Fin n)) :=
    Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩
  have hc0 : (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (ne_of_gt hcardpos)
  have hctop : (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  refine (ENNReal.mul_right_inj hc0 hctop).mp ?_
  calc
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) * L (uN ⁻¹' D) =
        ∫⁻ x, ∑ σ : Equiv.Perm (Fin n),
          if uN (permuteFin σ x) ∈ D then (1 : ℝ≥0∞) else 0 ∂L := hNchain
    _ = ∫⁻ x, ∑ σ : Equiv.Perm (Fin n),
          if uM (permuteFin σ x) ∈ D then (1 : ℝ≥0∞) else 0 ∂L :=
      lintegral_congr fun x ↦ hpoint x
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) * L (uM ⁻¹' D) := hMchain.symm

private lemma card_filter_Icc_eq_positivePartialSumCount (n : ℕ) (w : ℕ → ℝ) :
    ((Finset.Icc 1 n).filter fun k ↦ 0 < w k).card = positivePartialSumCount n w := by
  rw [Finset.card_filter, positivePartialSumCount, Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k ↦ if 0 < w k then 1 else 0) 0 n 1]
  exact Finset.sum_congr (by ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega) fun _ _ ↦ rfl

private lemma partialSumWalk_eq_sum_range_of_eq {n : ℕ} {x : Fin n → ℝ} {a : ℕ → ℝ}
    (hxa : ∀ i : Fin n, x i = a i) {k : ℕ} (hk : k ≤ n) :
    partialSumWalk x k = ∑ i ∈ Finset.range k, a i := by
  let f : ℕ → ℝ := fun i ↦ if h : i < n then (if i < k then x ⟨i, h⟩ else 0) else 0
  have hfin1 : (∑ i : Fin n, if (i : ℕ) < k then x i else 0) =
      ∑ i : Fin n, f i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlt := i.isLt
    simp [f, hlt]
  have hfin2 : (∑ i : Fin n, f i) = ∑ i ∈ Finset.range n, f i := by
    simpa using Fin.sum_univ_eq_sum_range f n
  have hfin : (∑ i : Fin n, if (i : ℕ) < k then x i else 0) =
      ∑ i ∈ Finset.range n, f i := hfin1.trans hfin2
  have hsub : Finset.range k ⊆ Finset.range n := by
    intro i hi
    exact Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hi) hk)
  have hsum : (∑ i ∈ Finset.range k, f i) = ∑ i ∈ Finset.range n, f i := by
    refine Finset.sum_subset hsub fun i hi hni ↦ ?_
    have hik : ¬ i < k := fun h ↦ hni (Finset.mem_range.2 h)
    have hin : i < n := Finset.mem_range.1 hi
    simp [f, hin, hik]
  rw [partialSumWalk, hfin, ← hsum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i < k := Finset.mem_range.1 hi
  have hin : i < n := lt_of_lt_of_le hik hk
  simp [f, hin, hik, hxa ⟨i, hin⟩]

private lemma firstMaxTime_congr {x y : ℕ → ℝ} {n : ℕ} (h : ∀ k ≤ n, x k = y k) :
    firstMaxTime x n = firstMaxTime y n := by
  rw [firstMaxTime_eq_firstArgMax, firstMaxTime_eq_firstArgMax]
  exact firstArgMax_congr h

section Sojourns

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

private lemma aemeasurable_fin_family_of_isExchangeable {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : IsExchangeable X P) : AEMeasurable (fun ω i ↦ X i ω) P := by
  have h := hX (fun i ↦ i) ⟨Equiv.refl _, rfl⟩ (fun i ↦ i) ⟨Equiv.refl _, rfl⟩
  simpa using h.aemeasurable_fst

private lemma measurable_sum_positivePartialSumCount (n : ℕ) :
    Measurable fun x : Fin n → ℝ ↦
      (∑ i, x i, positivePartialSumCount n (partialSumWalk x)) :=
  have hsum : Measurable fun x : Fin n → ℝ ↦ ∑ i, x i :=
    Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i
  hsum.prodMk ((measurable_positivePartialSumCount n).comp (measurable_partialSumWalk n))

private lemma measurable_sum_firstMaxTime (n : ℕ) :
    Measurable fun x : Fin n → ℝ ↦ (∑ i, x i, firstMaxTime (partialSumWalk x) n) :=
  have hsum : Measurable fun x : Fin n → ℝ ↦ ∑ i, x i :=
    Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i
  hsum.prodMk ((Kallenberg.Internal.RandomWalk.measurable_firstMaxTime n).comp (measurable_partialSumWalk n))

/-- [kallenberg2021], Corollary 27.8, in a stronger form: the two laws agree jointly with the final
value `S_n`. -/
theorem identDistrib_sum_card_pos_firstMaxTime_of_isExchangeable {ξ : ℕ → Ω → ℝ} {n : ℕ}
    (hξ : IsExchangeable (fun i : Fin n ↦ ξ i) P) :
    IdentDistrib
      (fun ω ↦ (∑ i ∈ Finset.range n, ξ i ω,
        ((Finset.Icc 1 n).filter fun k ↦ 0 < ∑ i ∈ Finset.range k, ξ i ω).card))
      (fun ω ↦ (∑ i ∈ Finset.range n, ξ i ω,
        firstMaxTime (fun k ↦ ∑ i ∈ Finset.range k, ξ i ω) n)) P P := by
  classical
  let X : Ω → (Fin n → ℝ) := fun ω i ↦ ξ i ω
  let L : Measure (Fin n → ℝ) := P.map X
  let uN : (Fin n → ℝ) → ℝ × ℕ :=
    fun x ↦ (∑ i, x i, positivePartialSumCount n (partialSumWalk x))
  let uM : (Fin n → ℝ) → ℝ × ℕ :=
    fun x ↦ (∑ i, x i, firstMaxTime (partialSumWalk x) n)
  let uM0 : (Fin n → ℝ) → ℝ × ℕ :=
    fun x ↦ (∑ i, x i, firstArgMax n (partialSumWalk x))
  have hX : AEMeasurable X P := by
    have h := aemeasurable_fin_family_of_isExchangeable (X := fun i : Fin n ↦ ξ i) hξ
    simpa [X] using h
  have hLinv : ∀ σ : Equiv.Perm (Fin n), L.map (permuteFin σ) = L := by
    intro σ
    have hdist : IdentDistrib (fun ω i ↦ ξ (σ i) ω) (fun ω i ↦ ξ i ω) P P :=
      (hξ (fun i ↦ i) ⟨Equiv.refl _, rfl⟩ (fun i ↦ σ i) ⟨σ, rfl⟩).symm
    calc
      L.map (permuteFin σ) = P.map (permuteFin σ ∘ X) := by
        simpa [L] using (AEMeasurable.map_map_of_aemeasurable
          (measurable_permuteFin σ).aemeasurable hX)
      _ = P.map (fun ω i ↦ ξ (σ i) ω) := rfl
      _ = P.map X := hdist.map_eq
      _ = L := rfl
  have hpair0 : L.map uN = L.map uM0 := by
    simpa [uN, uM0] using measure_map_pair_eq_of_sum_perm_counts n (L := L) hLinv
  have huM_eq : uM = uM0 := by
    funext x
    simp only [uM, uM0]
    rw [firstMaxTime_eq_firstArgMax]
  have hmeasN : Measurable uN := by
    simpa [uN] using measurable_sum_positivePartialSumCount n
  have hmeasM : Measurable uM := by
    simpa [uM] using measurable_sum_firstMaxTime n
  have hsumFin (ω : Ω) :
      (∑ i ∈ Finset.range n, ξ i ω) = ∑ i : Fin n, X ω i := by
    symm
    simpa [X] using Fin.sum_univ_eq_sum_range (fun i ↦ ξ i ω) n
  have hwalk (ω : Ω) (k : ℕ) (hk : k ≤ n) :
      (∑ i ∈ Finset.range k, ξ i ω) = partialSumWalk (X ω) k :=
    (partialSumWalk_eq_sum_range_of_eq (x := X ω) (a := fun i ↦ ξ i ω) (fun _ ↦ rfl) hk).symm
  have hFN : (fun ω ↦ (∑ i ∈ Finset.range n, ξ i ω,
      ((Finset.Icc 1 n).filter fun k ↦ 0 < ∑ i ∈ Finset.range k, ξ i ω).card)) =
      uN ∘ X := by
    funext ω
    have hcard : ((Finset.Icc 1 n).filter fun k ↦ 0 < ∑ i ∈ Finset.range k, ξ i ω).card =
        positivePartialSumCount n (partialSumWalk (X ω)) := by
      rw [card_filter_Icc_eq_positivePartialSumCount]
      exact positivePartialSumCount_congr fun k hk ↦ hwalk ω k hk
    simp only [Function.comp_apply, uN]
    rw [hsumFin ω, hcard]
  have hFM : (fun ω ↦ (∑ i ∈ Finset.range n, ξ i ω,
      firstMaxTime (fun k ↦ ∑ i ∈ Finset.range k, ξ i ω) n)) = uM ∘ X := by
    funext ω
    have htime : firstMaxTime (fun k ↦ ∑ i ∈ Finset.range k, ξ i ω) n =
        firstMaxTime (partialSumWalk (X ω)) n :=
      firstMaxTime_congr fun k hk ↦ hwalk ω k hk
    simp only [Function.comp_apply, uM]
    rw [hsumFin ω, htime]
  have haeN : AEMeasurable (fun ω ↦ (∑ i ∈ Finset.range n, ξ i ω,
      ((Finset.Icc 1 n).filter fun k ↦ 0 < ∑ i ∈ Finset.range k, ξ i ω).card)) P := by
    rw [hFN]
    exact hmeasN.comp_aemeasurable hX
  have haeM : AEMeasurable (fun ω ↦ (∑ i ∈ Finset.range n, ξ i ω,
      firstMaxTime (fun k ↦ ∑ i ∈ Finset.range k, ξ i ω) n)) P := by
    rw [hFM]
    exact hmeasM.comp_aemeasurable hX
  have hmapN : P.map (fun ω ↦ (∑ i ∈ Finset.range n, ξ i ω,
      ((Finset.Icc 1 n).filter fun k ↦ 0 < ∑ i ∈ Finset.range k, ξ i ω).card)) =
      L.map uN := by
    rw [hFN]
    simpa [L] using (AEMeasurable.map_map_of_aemeasurable hmeasN.aemeasurable hX).symm
  have hmapM : P.map (fun ω ↦ (∑ i ∈ Finset.range n, ξ i ω,
      firstMaxTime (fun k ↦ ∑ i ∈ Finset.range k, ξ i ω) n)) =
      L.map uM := by
    rw [hFM]
    simpa [L] using (AEMeasurable.map_map_of_aemeasurable hmeasM.aemeasurable hX).symm
  refine ⟨haeN, haeM, ?_⟩
  rw [hmapN, hmapM, huM_eq]
  exact hpair0

/-- [kallenberg2021], Corollary 27.8 (Sparre Andersen): let `ξ_1, …, ξ_n` be exchangeable random
variables, and `S_k = ξ_1 + ⋯ + ξ_k`, with `S_0 = 0`. The number of the `k ≤ n` with `S_k > 0` has
the law of the first index `k ≥ 0` at which `S_k` is the largest of `S_0, …, S_n`. Only the first
`n` terms of `ξ` are used. The measure `P` need not be a probability measure. -/
theorem identDistrib_card_pos_firstMaxTime_of_isExchangeable {ξ : ℕ → Ω → ℝ} {n : ℕ}
    (hξ : IsExchangeable (fun i : Fin n ↦ ξ i) P) :
    IdentDistrib (fun ω ↦ ((Finset.Icc 1 n).filter fun k ↦ 0 < ∑ i ∈ Finset.range k, ξ i ω).card)
      (fun ω ↦ firstMaxTime (fun k ↦ ∑ i ∈ Finset.range k, ξ i ω) n) P P := by
  have h := identDistrib_sum_card_pos_firstMaxTime_of_isExchangeable (P := P) hξ
  simpa [Function.comp_def] using h.comp measurable_snd
