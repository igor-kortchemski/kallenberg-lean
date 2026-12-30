/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DirectingPairs
public import Kallenberg.FunctionalConvergence.SkorohodSpace
public import Kallenberg.Internal.StochasticIntegrators.PredictableGridAllocation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Nat

/-! # Auxiliary results: Initial maximum from deterministic tails

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ExchangeableLimits`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Kallenberg.Internal.StochasticIntegrators
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Exchangeability.GridMaximal

/-- The number of indices `j : Fin N` in `[a, b)` is `b - a`, for `b ≤ N`. -/
theorem ncard_val_Ico {N a b : ℕ} (hb : b ≤ N) :
    {j : Fin N | a ≤ j.val ∧ j.val < b}.ncard = b - a := by
  have hset : Fin.val '' {j : Fin N | a ≤ j.val ∧ j.val < b} = Set.Ico a b := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2.trans_le hb⟩, ⟨h1, h2⟩, rfl⟩
  rw [← Set.InjOn.ncard_image (s := {j : Fin N | a ≤ j.val ∧ j.val < b}) Fin.val_injective.injOn, hset,
    Set.ncard_Ico_nat]

section Helpers

variable {Ω : Type*} {m : MeasurableSpace Ω}

open Classical in
private noncomputable def firstHit (N K : ℕ) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)) (r : ℝ) (ω : Ω) : ℕ :=
  if h : ∃ i ≤ K, 2 * r < ‖Y (gridTime 1 N i) ω - Y 0 ω‖ then Nat.find h else K

private lemma firstHit_le (N K : ℕ) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)) (r : ℝ) (ω : Ω) :
    firstHit N K Y r ω ≤ K := by
  classical
  unfold firstHit
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

private lemma firstHit_lt_of_exists {N K : ℕ} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {r : ℝ} {ω : Ω}
    (h : ∃ i ≤ K, 2 * r < ‖Y (gridTime 1 N i) ω - Y 0 ω‖) :
    2 * r < ‖Y (gridTime 1 N (firstHit N K Y r ω)) ω - Y 0 ω‖ := by
  classical
  unfold firstHit
  rw [dite_eq_left h]
  exact (Nat.find_spec h).2

private lemma firstHit_le_iff_of_lt {N K : ℕ} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {r : ℝ} {ω : Ω} {j : ℕ}
    (hj : j < K) :
    firstHit N K Y r ω ≤ j ↔ ∃ i ≤ j, 2 * r < ‖Y (gridTime 1 N i) ω - Y 0 ω‖ := by
  classical
  unfold firstHit
  split_ifs with h
  · rw [Nat.find_le_iff h]
    constructor
    · rintro ⟨i, hi, _, hgt⟩
      exact ⟨i, hi, hgt⟩
    · rintro ⟨i, hi, hgt⟩
      exact ⟨i, hi, (hi.trans_lt hj).le, hgt⟩
  · constructor
    · intro hle
      omega
    · rintro ⟨i, hi, hgt⟩
      exact absurd ⟨i, (hi.trans_lt hj).le, hgt⟩ h

attribute [irreducible] firstHit

private lemma measurable_norm_diff {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} (hY : IsFiltrationExchangeableUpTo 𝓕 Y 1 P)
    (N : ℕ) (i : ℕ) :
    Measurable fun ω => ‖Y (gridTime 1 N i) ω - Y 0 ω‖ :=
  ((hY.measurable (gridTime 1 N i)).sub (hY.measurable 0)).norm

private lemma measurableSet_gt_two_mul {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} (hY : IsFiltrationExchangeableUpTo 𝓕 Y 1 P)
    (N i : ℕ) (r : ℝ) :
    MeasurableSet[𝓕 (gridTime 1 N i)] {ω | 2 * r < ‖Y (gridTime 1 N i) ω - Y 0 ω‖} := by
  have hYi : Measurable[𝓕 (gridTime 1 N i)] (Y (gridTime 1 N i)) := hY.adapted _
  have hY0 : Measurable[𝓕 (gridTime 1 N i)] (Y 0) :=
    (hY.adapted 0).mono (𝓕.mono (show (0 : ℝ≥0) ≤ gridTime 1 N i from zero_le)) le_rfl
  have hm : Measurable[𝓕 (gridTime 1 N i)] (fun ω => ‖Y (gridTime 1 N i) ω - Y 0 ω‖) :=
    (continuous_norm.measurable).comp (hYi.sub hY0)
  exact hm measurableSet_Ioi

private lemma measurableSet_firstHit_le {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} (hY : IsFiltrationExchangeableUpTo 𝓕 Y 1 P)
    {N K : ℕ} {r : ℝ} (j : ℕ) :
    MeasurableSet[𝓕 (gridTime 1 N j)] {ω | firstHit N K Y r ω ≤ j} := by
  classical
  by_cases hj : K ≤ j
  · have hset : {ω | firstHit N K Y r ω ≤ j} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (firstHit_le N K Y r ω).trans hj
    rw [hset]
    exact MeasurableSet.univ
  · have hj' : j < K := Nat.lt_of_not_ge hj
    have hset : {ω | firstHit N K Y r ω ≤ j} =
        ⋃ i ∈ Finset.range (j + 1), {ω | 2 * r < ‖Y (gridTime 1 N i) ω - Y 0 ω‖} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
      rw [firstHit_le_iff_of_lt (ω := ω) hj']
      constructor
      · rintro ⟨i, hi, hgt⟩
        exact ⟨i, Nat.lt_succ_of_le hi, hgt⟩
      · rintro ⟨i, hi, hgt⟩
        exact ⟨i, Nat.le_of_lt_succ hi, hgt⟩
    rw [hset]
    refine Finset.measurableSet_biUnion _ fun i hi => ?_
    have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    exact 𝓕.mono (monotone_gridTime 1 N hij) _ (measurableSet_gt_two_mul hY N i r)

private lemma measurableSet_firstHit_eq {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} (hY : IsFiltrationExchangeableUpTo 𝓕 Y 1 P)
    {N K : ℕ} {r : ℝ} (i : ℕ) :
    MeasurableSet {ω | firstHit N K Y r ω = i} := by
  by_cases hi : i = 0
  · subst hi
    have hset : {ω | firstHit N K Y r ω = 0} = {ω | firstHit N K Y r ω ≤ 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h; omega
      · intro h; omega
    rw [hset]
    exact 𝓕.le (gridTime 1 N 0) _ (measurableSet_firstHit_le hY 0)
  · have hset : {ω | firstHit N K Y r ω = i} =
        {ω | firstHit N K Y r ω ≤ i} \ {ω | firstHit N K Y r ω ≤ i - 1} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · intro h; exact ⟨by omega, by omega⟩
      · rintro ⟨h1, h2⟩; omega
    rw [hset]
    exact (𝓕.le (gridTime 1 N i) _ (measurableSet_firstHit_le hY i)).diff
      (𝓕.le (gridTime 1 N (i - 1)) _ (measurableSet_firstHit_le hY (i - 1)))

private lemma measurableSet_select {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} (hY : IsFiltrationExchangeableUpTo 𝓕 Y 1 P)
    {N K l : ℕ} {r : ℝ} (j : Fin N) :
    MeasurableSet[𝓕 (gridTime 1 N j)] {ω | firstHit N K Y r ω ≤ j.val ∧ j.val < firstHit N K Y r ω + l} := by
  by_cases hj : j.val < l
  · have hset : {ω | firstHit N K Y r ω ≤ j.val ∧ j.val < firstHit N K Y r ω + l} =
        {ω | firstHit N K Y r ω ≤ j.val} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, ?_⟩
        omega
    rw [hset]
    exact measurableSet_firstHit_le hY j.val
  · have hj' : l ≤ j.val := le_of_not_gt hj
    have hset : {ω | firstHit N K Y r ω ≤ j.val ∧ j.val < firstHit N K Y r ω + l} =
        {ω | firstHit N K Y r ω ≤ j.val} \ {ω | firstHit N K Y r ω ≤ j.val - l} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by omega⟩
    rw [hset]
    exact (measurableSet_firstHit_le hY j.val).diff
      (𝓕.mono (monotone_gridTime 1 N (Nat.sub_le j.val l)) _ (measurableSet_firstHit_le hY (j.val - l)))

end Helpers

/-- Step for [kallenberg2021], Theorem 27.12: if an exchangeable process on `[0, 1]` has
deterministic tail probabilities at most `q` up to time `2 K / N`, then the probability that it
moves from its initial value by more than `2 r` at some grid time up to `K / N` is at most `3 q`. -/
theorem bound_of_tail_probabilities {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hY : IsFiltrationExchangeableUpTo 𝓕 Y 1 P)
    {N K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    {r : ℝ} {q : ℝ≥0∞}
    (hq : ∀ i ≤ 2 * K, P {ω | r < ‖Y (gridTime 1 N i) ω - Y 0 ω‖} ≤ q) :
    P {ω | ∃ i ≤ K, 2 * r < ‖Y (gridTime 1 N i) ω - Y 0 ω‖} ≤ 3 * q := by
  classical
  let H : Set Ω := {ω | ∃ i ≤ K, 2 * r < ‖Y (gridTime 1 N i) ω - Y 0 ω‖}
  let D : ℕ → Set Ω := fun l =>
    {ω | r < ‖Y (gridTime 1 N (firstHit N K Y r ω + l)) ω - Y (gridTime 1 N (firstHit N K Y r ω)) ω‖}
  let E : ℕ → Set Ω := fun l =>
    {ω | r < ‖Y (gridTime 1 N (firstHit N K Y r ω + l)) ω - Y 0 ω‖}
  let F : ℕ → Set Ω := fun i => {ω | r < ‖Y (gridTime 1 N i) ω - Y 0 ω‖}
  have hHmeas : MeasurableSet H := by
    have hset : H = ⋃ i ∈ Finset.Icc 0 K, {ω | 2 * r < ‖Y (gridTime 1 N i) ω - Y 0 ω‖} := by
      ext ω
      simp only [H, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
      constructor
      · rintro ⟨i, hiK, hgt⟩
        exact ⟨i, ⟨Nat.zero_le i, hiK⟩, hgt⟩
      · rintro ⟨i, ⟨_, hiK⟩, hgt⟩
        exact ⟨i, hiK, hgt⟩
    rw [hset]
    refine Finset.measurableSet_biUnion _ fun i _ => ?_
    exact measurableSet_lt measurable_const (measurable_norm_diff hY N i)
  have hFmeas (i : ℕ) : MeasurableSet (F i) :=
    measurableSet_lt measurable_const (measurable_norm_diff hY N i)
  have hDmeas (l : ℕ) : MeasurableSet (D l) := by
    have hset : D l = ⋃ i ∈ Finset.range (K + 1),
        ({ω | firstHit N K Y r ω = i} ∩
          {ω | r < ‖Y (gridTime 1 N (i + l)) ω - Y (gridTime 1 N i) ω‖}) := by
      ext ω
      simp only [D, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, exists_prop]
      constructor
      · intro h
        exact ⟨firstHit N K Y r ω, by have := firstHit_le N K Y r ω; omega, rfl, h⟩
      · rintro ⟨i, _, hEq, h⟩
        rw [hEq]
        exact h
    rw [hset]
    refine Finset.measurableSet_biUnion _ fun i _ => ?_
    exact (measurableSet_firstHit_eq hY i).inter
      (measurableSet_lt measurable_const (((hY.measurable _).sub (hY.measurable _)).norm))
  have hdiff_le : ∀ l ∈ Finset.Icc 1 K, P (D l) ≤ q := by
    intro l hl
    have hl1 : 1 ≤ l := (Finset.mem_Icc.1 hl).1
    have hlK : l ≤ K := (Finset.mem_Icc.1 hl).2
    let a : Fin N → Set Ω := fun j =>
      {ω | firstHit N K Y r ω ≤ j.val ∧ j.val < firstHit N K Y r ω + l}
    have ha : ∀ j : Fin N, MeasurableSet[𝓕 (gridTime 1 N j)] (a j) := fun j =>
      measurableSet_select hY j
    have hcard : ∀ ω : Ω, {j : Fin N | ω ∈ a j}.ncard = l := by
      intro ω
      have hJle : firstHit N K Y r ω ≤ K := firstHit_le N K Y r ω
      have hb : firstHit N K Y r ω + l ≤ N := by omega
      have := ncard_val_Ico (N := N) (a := firstHit N K Y r ω) (b := firstHit N K Y r ω + l) hb
      change {j : Fin N | firstHit N K Y r ω ≤ j.val ∧ j.val < firstHit N K Y r ω + l}.ncard = l
      rw [this]
      omega
    have hsum : ∀ ω : Ω,
        ∑ j, (a j).indicator (gridIncrement Y 1 N j) ω =
          Y (gridTime 1 N (firstHit N K Y r ω + l)) ω - Y (gridTime 1 N (firstHit N K Y r ω)) ω := by
      intro ω
      have hle : firstHit N K Y r ω ≤ firstHit N K Y r ω + l := Nat.le_add_right _ _
      have hb : firstHit N K Y r ω + l ≤ N := by
        have := firstHit_le N K Y r ω; omega
      have h := sum_gridIncrement_Ico Y 1 hle hb ω
      rw [← h]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_filter, a]
    have hm := measure_ncard_mem_and_lt_norm_sum_gridIncrement_le hY ha ({l} : Set ℕ) r
    have hleft : {ω | {j : Fin N | ω ∈ a j}.ncard ∈ ({l} : Set ℕ) ∧
        r < ‖∑ j, (a j).indicator (gridIncrement Y 1 N j) ω‖} = D l := by
      ext ω
      simp only [D, Set.mem_ofPred_eq, Set.mem_singleton_iff, hcard ω, hsum ω, true_and]
    rw [hleft] at hm
    have hright : {ω | ∃ i ≤ N, i ∈ ({l} : Set ℕ) ∧ r < ‖Y (gridTime 1 N i) ω - Y 0 ω‖} = F l := by
      ext ω
      simp only [F, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, _, rfl, h⟩; exact h
      · intro h; exact ⟨l, by omega, rfl, h⟩
    rw [hright] at hm
    exact hm.trans (hq l (by omega))
  have hpoint : ∀ ω : Ω,
      (K : ℝ≥0∞) * H.indicator (1 : Ω → ℝ≥0∞) ω ≤
        (∑ l ∈ Finset.Icc 1 K, (D l).indicator (1 : Ω → ℝ≥0∞) ω) +
          ∑ i ∈ Finset.Icc 1 (2 * K), (F i).indicator (1 : Ω → ℝ≥0∞) ω := by
    intro ω
    have hstep1 : (K : ℝ≥0∞) * H.indicator (1 : Ω → ℝ≥0∞) ω ≤
        ∑ l ∈ Finset.Icc 1 K, ((D l).indicator (1 : Ω → ℝ≥0∞) ω +
          (E l).indicator (1 : Ω → ℝ≥0∞) ω) := by
      by_cases hH : ω ∈ H
      · have h2r : 2 * r < ‖Y (gridTime 1 N (firstHit N K Y r ω)) ω - Y 0 ω‖ := by
          have hH' : ∃ i ≤ K, 2 * r < ‖Y (gridTime 1 N i) ω - Y 0 ω‖ := hH
          exact firstHit_lt_of_exists hH'
        have hHind : H.indicator (1 : Ω → ℝ≥0∞) ω = 1 :=
          Set.indicator_of_mem hH 1
        rw [hHind, mul_one]
        have hterm : ∀ l ∈ Finset.Icc 1 K, (1 : ℝ≥0∞) ≤
            (D l).indicator (1 : Ω → ℝ≥0∞) ω + (E l).indicator (1 : Ω → ℝ≥0∞) ω := by
          intro l hl
          have htri : ‖Y (gridTime 1 N (firstHit N K Y r ω)) ω - Y 0 ω‖ ≤
              ‖Y (gridTime 1 N (firstHit N K Y r ω + l)) ω - Y (gridTime 1 N (firstHit N K Y r ω)) ω‖ +
                ‖Y (gridTime 1 N (firstHit N K Y r ω + l)) ω - Y 0 ω‖ := by
            have h1 : Y (gridTime 1 N (firstHit N K Y r ω)) ω - Y 0 ω =
                (Y (gridTime 1 N (firstHit N K Y r ω)) ω -
                    Y (gridTime 1 N (firstHit N K Y r ω + l)) ω) +
                  (Y (gridTime 1 N (firstHit N K Y r ω + l)) ω - Y 0 ω) := by abel
            calc ‖Y (gridTime 1 N (firstHit N K Y r ω)) ω - Y 0 ω‖
                = ‖(Y (gridTime 1 N (firstHit N K Y r ω)) ω -
                      Y (gridTime 1 N (firstHit N K Y r ω + l)) ω) +
                    (Y (gridTime 1 N (firstHit N K Y r ω + l)) ω - Y 0 ω)‖ := by rw [h1]
              _ ≤ ‖Y (gridTime 1 N (firstHit N K Y r ω)) ω -
                      Y (gridTime 1 N (firstHit N K Y r ω + l)) ω‖ +
                    ‖Y (gridTime 1 N (firstHit N K Y r ω + l)) ω - Y 0 ω‖ := norm_add_le _ _
              _ = ‖Y (gridTime 1 N (firstHit N K Y r ω + l)) ω -
                      Y (gridTime 1 N (firstHit N K Y r ω)) ω‖ +
                    ‖Y (gridTime 1 N (firstHit N K Y r ω + l)) ω - Y 0 ω‖ := by
                    rw [norm_sub_rev]
          have hor : r < ‖Y (gridTime 1 N (firstHit N K Y r ω + l)) ω -
                Y (gridTime 1 N (firstHit N K Y r ω)) ω‖ ∨
              r < ‖Y (gridTime 1 N (firstHit N K Y r ω + l)) ω - Y 0 ω‖ := by
            by_contra h
            push Not at h
            linarith
          rcases hor with h | h
          · have hmem : ω ∈ D l := h
            rw [Set.indicator_of_mem hmem (1 : Ω → ℝ≥0∞)]
            exact le_add_right le_rfl
          · have hmem : ω ∈ E l := h
            rw [Set.indicator_of_mem hmem (1 : Ω → ℝ≥0∞)]
            exact le_add_left le_rfl
        calc (K : ℝ≥0∞) = ∑ l ∈ Finset.Icc 1 K, (1 : ℝ≥0∞) := by
              rw [Finset.sum_const, Nat.card_Icc]
              simp
          _ ≤ ∑ l ∈ Finset.Icc 1 K, ((D l).indicator (1 : Ω → ℝ≥0∞) ω +
                (E l).indicator (1 : Ω → ℝ≥0∞) ω) := Finset.sum_le_sum hterm
      · rw [Set.indicator_of_notMem hH]
        simp
    have hstep2 : ∑ l ∈ Finset.Icc 1 K, (E l).indicator (1 : Ω → ℝ≥0∞) ω ≤
        ∑ i ∈ Finset.Icc 1 (2 * K), (F i).indicator (1 : Ω → ℝ≥0∞) ω := by
      have hE_ind : ∀ l : ℕ, (E l).indicator (1 : Ω → ℝ≥0∞) ω =
          (F (firstHit N K Y r ω + l)).indicator (1 : Ω → ℝ≥0∞) ω := by
        intro l
        by_cases h : r < ‖Y (gridTime 1 N (firstHit N K Y r ω + l)) ω - Y 0 ω‖
        · have h1 : ω ∈ E l := h
          have h2 : ω ∈ F (firstHit N K Y r ω + l) := h
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        · have h1 : ω ∉ E l := h
          have h2 : ω ∉ F (firstHit N K Y r ω + l) := h
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      let h : ℕ → ℝ≥0∞ := fun i => (F i).indicator (1 : Ω → ℝ≥0∞) ω
      have hEq : ∑ l ∈ Finset.Icc 1 K, (E l).indicator (1 : Ω → ℝ≥0∞) ω =
          ∑ l ∈ Finset.Icc 1 K, h (firstHit N K Y r ω + l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hE_ind l]
      rw [hEq]
      have hinj : Set.InjOn (fun l => firstHit N K Y r ω + l) (Finset.Icc 1 K : Set ℕ) := by
        intro a _ b _ hab
        exact add_left_cancel hab
      rw [← Finset.sum_image hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro i hi
        rw [Finset.mem_image] at hi
        obtain ⟨l, hl, rfl⟩ := hi
        rw [Finset.mem_Icc] at hl ⊢
        have hJle := firstHit_le N K Y r ω
        omega
      · intro i _ _
        exact zero_le (a := h i)
    calc (K : ℝ≥0∞) * H.indicator (1 : Ω → ℝ≥0∞) ω
        ≤ ∑ l ∈ Finset.Icc 1 K, ((D l).indicator (1 : Ω → ℝ≥0∞) ω +
            (E l).indicator (1 : Ω → ℝ≥0∞) ω) := hstep1
      _ = (∑ l ∈ Finset.Icc 1 K, (D l).indicator (1 : Ω → ℝ≥0∞) ω) +
            ∑ l ∈ Finset.Icc 1 K, (E l).indicator (1 : Ω → ℝ≥0∞) ω := Finset.sum_add_distrib
      _ ≤ (∑ l ∈ Finset.Icc 1 K, (D l).indicator (1 : Ω → ℝ≥0∞) ω) +
            ∑ i ∈ Finset.Icc 1 (2 * K), (F i).indicator (1 : Ω → ℝ≥0∞) ω :=
          add_le_add_right hstep2 _
  have hAmeas : Measurable (fun ω : Ω => ∑ l ∈ Finset.Icc 1 K, (D l).indicator (1 : Ω → ℝ≥0∞) ω) :=
    Finset.measurable_fun_sum _ fun l _ => measurable_const.indicator (hDmeas l)
  have hBmeas : Measurable (fun ω : Ω => ∑ i ∈ Finset.Icc 1 (2 * K),
      (F i).indicator (1 : Ω → ℝ≥0∞) ω) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (hFmeas i)
  have hlint : ∫⁻ ω, (K : ℝ≥0∞) * H.indicator (1 : Ω → ℝ≥0∞) ω ∂P ≤
      ∫⁻ ω, ((∑ l ∈ Finset.Icc 1 K, (D l).indicator (1 : Ω → ℝ≥0∞) ω) +
        ∑ i ∈ Finset.Icc 1 (2 * K), (F i).indicator (1 : Ω → ℝ≥0∞) ω) ∂P :=
    lintegral_mono hpoint
  have hLHS : ∫⁻ ω, (K : ℝ≥0∞) * H.indicator (1 : Ω → ℝ≥0∞) ω ∂P = (K : ℝ≥0∞) * P H := by
    rw [lintegral_const_mul]
    · rw [lintegral_indicator_one hHmeas]
    · exact measurable_const.indicator hHmeas
  have hRHS : ∫⁻ ω, ((∑ l ∈ Finset.Icc 1 K, (D l).indicator (1 : Ω → ℝ≥0∞) ω) +
        ∑ i ∈ Finset.Icc 1 (2 * K), (F i).indicator (1 : Ω → ℝ≥0∞) ω) ∂P =
      (∑ l ∈ Finset.Icc 1 K, P (D l)) + ∑ i ∈ Finset.Icc 1 (2 * K), P (F i) := by
    rw [lintegral_add_left hAmeas]
    rw [lintegral_finsetSum (s := Finset.Icc 1 K)
      (f := fun l => (D l).indicator (1 : Ω → ℝ≥0∞))
      (fun l _ => measurable_const.indicator (hDmeas l))]
    rw [lintegral_finsetSum (s := Finset.Icc 1 (2 * K))
      (f := fun i => (F i).indicator (1 : Ω → ℝ≥0∞))
      (fun i _ => measurable_const.indicator (hFmeas i))]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => ?_
      exact lintegral_indicator_one (hDmeas l)
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact lintegral_indicator_one (hFmeas i)
  have hDle : ∑ l ∈ Finset.Icc 1 K, P (D l) ≤ (K : ℝ≥0∞) * q := by
    calc ∑ l ∈ Finset.Icc 1 K, P (D l) ≤ ∑ l ∈ Finset.Icc 1 K, q :=
          Finset.sum_le_sum fun l hl => hdiff_le l hl
      _ = (K : ℝ≥0∞) * q := by
          rw [Finset.sum_const, Nat.card_Icc]
          simp
  have hFle : ∑ i ∈ Finset.Icc 1 (2 * K), P (F i) ≤ ((2 * K : ℕ) : ℝ≥0∞) * q := by
    calc ∑ i ∈ Finset.Icc 1 (2 * K), P (F i) ≤ ∑ i ∈ Finset.Icc 1 (2 * K), q :=
          Finset.sum_le_sum fun i hi => hq i (Finset.mem_Icc.1 hi).2
      _ = ((2 * K : ℕ) : ℝ≥0∞) * q := by
          rw [Finset.sum_const, Nat.card_Icc]
          simp
  have hfinal : (K : ℝ≥0∞) * P H ≤ (K : ℝ≥0∞) * (3 * q) := by
    rw [← hLHS]
    refine hlint.trans ?_
    rw [hRHS]
    calc (∑ l ∈ Finset.Icc 1 K, P (D l)) + ∑ i ∈ Finset.Icc 1 (2 * K), P (F i)
        ≤ (K : ℝ≥0∞) * q + ((2 * K : ℕ) : ℝ≥0∞) * q := add_le_add hDle hFle
      _ = (K : ℝ≥0∞) * (3 * q) := by
          push_cast
          ring
  have hKpos : (K : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hK.ne'
  have hKtop : (K : ℝ≥0∞) ≠ ⊤ := by simp
  exact (ENNReal.mul_le_mul_iff_right hKpos hKtop).1 hfinal

end Kallenberg.Internal.Exchangeability.GridMaximal
