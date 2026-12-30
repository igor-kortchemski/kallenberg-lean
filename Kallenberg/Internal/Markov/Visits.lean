/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Markov.ChainDefinitions
public import Kallenberg.Markov.Definitions

/-! # Auxiliary results: the visits of a sequence to a state

The hitting time, its iterates and the occupation time of [kallenberg2021], before Lemma 11.16, are
described by the number of visits up to time `n`; the excursions before Lemma 11.19 and the total
variation distance before Theorem 11.22 follow. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Kallenberg.Internal.Markov

section Visits

variable {S : Type*}

/-! ### The hitting time -/

/-- The hitting time is at most `n` iff there is a visit at one of the times `1, …, n`. -/
theorem hitTime_le_coe_iff (y : S) (x : ℕ → S) (n : ℕ) :
    hitTime y x ≤ n ↔ ∃ j, 1 ≤ j ∧ j ≤ n ∧ x j = y := by
  refine (hittingAfter_le_iff (u := fun (n : ℕ) (x : ℕ → S) ↦ x n) (s := {y}) (n := 1) (i := n)
    (ω := x)).trans ?_
  simp [Set.mem_Icc, and_assoc]

/-- The hitting time is at least `1`. -/
theorem one_le_hitTime (y : S) (x : ℕ → S) : 1 ≤ hitTime y x :=
  le_hittingAfter (u := fun (n : ℕ) (x : ℕ → S) ↦ x n) (s := {y}) (n := 1) x

/-- The hitting time is `n` iff `n ≥ 1` is a visit and there is none at the times `1, …, n - 1`. -/
theorem hitTime_eq_coe_iff (y : S) (x : ℕ → S) (n : ℕ) :
    hitTime y x = n ↔ 1 ≤ n ∧ x n = y ∧ ∀ j, 1 ≤ j → j < n → x j ≠ y := by
  constructor
  · intro h
    obtain ⟨j, h1, hj, hxj⟩ := (hitTime_le_coe_iff y x n).1 h.le
    have hmin : ∀ i, 1 ≤ i → i < n → x i ≠ y := by
      intro i hi hin hxi
      have := (hitTime_le_coe_iff y x i).2 ⟨i, hi, le_rfl, hxi⟩
      rw [h] at this
      exact absurd (by exact_mod_cast this : n ≤ i) (by omega)
    obtain rfl : j = n := by
      by_contra hne
      exact hmin j h1 (by omega) hxj
    exact ⟨h1, hxj, hmin⟩
  · rintro ⟨h1, hxn, hmin⟩
    refine le_antisymm ((hitTime_le_coe_iff y x n).2 ⟨n, h1, le_rfl, hxn⟩) ?_
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hlt.ne_top
    obtain ⟨j, h1j, hjm, hxj⟩ := (hitTime_le_coe_iff y x m).1 hm.ge
    rw [← hm] at hlt
    exact hmin j h1j (lt_of_le_of_lt hjm (by exact_mod_cast hlt)) hxj

/-- The hitting time is the infimum of the `n ≥ 1` with `x n = y`. -/
theorem hitTime_eq_iInf (y : S) (x : ℕ → S) :
    hitTime y x = ⨅ n : ℕ, ⨅ _ : 1 ≤ n ∧ x n = y, (n : ℕ∞) := by
  refine le_antisymm (le_iInf₂ fun n hn ↦
    (hitTime_le_coe_iff y x n).2 ⟨n, hn.1, le_rfl, hn.2⟩) ?_
  rcases eq_or_ne (hitTime y x) ⊤ with h | h
  · rw [h]; exact le_top
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
    have h' := (hitTime_eq_coe_iff y x n).1 hn.symm
    rw [← hn]
    exact iInf₂_le n ⟨h'.1, h'.2.1⟩

/-! ### The iterates of the hitting time -/

/-- The next iterate is infinite after an infinite one. -/
theorem hitTimeIter_succ_of_eq_top {y : S} {k : ℕ} {x : ℕ → S} (h : hitTimeIter y k x = ⊤) :
    hitTimeIter y (k + 1) x = ⊤ := by
  rw [hitTimeIter, h]; rfl

/-- The next iterate after a finite one, `t`, is `t` plus the hitting time of the path shifted by
`t`. -/
theorem hitTimeIter_succ_of_eq_coe {y : S} {k : ℕ} {x : ℕ → S} {t : ℕ}
    (h : hitTimeIter y k x = t) :
    hitTimeIter y (k + 1) x = t + hitTime y (shiftPath t x) := by
  rw [hitTimeIter, h]; rfl

/-- The recursion for `τ_y^k`, in the two cases, and `τ_y^1 = τ_y`. -/
theorem hitTimeIter_succ (y : S) (k : ℕ) (x : ℕ → S) :
    (hitTimeIter y k x = ⊤ → hitTimeIter y (k + 1) x = ⊤) ∧
      (∀ t : ℕ, hitTimeIter y k x = t →
        hitTimeIter y (k + 1) x = t + hitTime y (shiftPath t x)) ∧
      hitTimeIter y 1 x = hitTime y x := by
  refine ⟨hitTimeIter_succ_of_eq_top, fun t ↦ hitTimeIter_succ_of_eq_coe, ?_⟩
  have h0 : hitTimeIter y 0 x = (0 : ℕ) := by simp [hitTimeIter]
  have hs : shiftPath 0 x = x := rfl
  rw [hitTimeIter_succ_of_eq_coe h0, hs]
  simp

/-! ### The number of visits up to a time -/

open scoped Classical in
/-- The number of visits of `x` to `y` at the times `1, …, n`. -/
noncomputable def visitCount (y : S) (x : ℕ → S) : ℕ → ℕ
  | 0 => 0
  | n + 1 => visitCount y x n + if x (n + 1) = y then 1 else 0

/-- A visit increases the number of visits by one. -/
theorem visitCount_succ_of_eq {y : S} {x : ℕ → S} {n : ℕ} (h : x (n + 1) = y) :
    visitCount y x (n + 1) = visitCount y x n + 1 := by
  simp [visitCount, h]

/-- The number of visits is constant between visits. -/
theorem visitCount_succ_of_ne {y : S} {x : ℕ → S} {n : ℕ} (h : x (n + 1) ≠ y) :
    visitCount y x (n + 1) = visitCount y x n := by
  simp [visitCount, h]

private theorem visitCount_eq_of_forall_ne {y : S} {x : ℕ → S} {t m : ℕ} (htm : t ≤ m)
    (h : ∀ j, t < j → j ≤ m → x j ≠ y) : visitCount y x m = visitCount y x t := by
  induction m, htm using Nat.le_induction with
  | base => rfl
  | succ m htm ih =>
    rw [visitCount_succ_of_ne (h _ (by omega) le_rfl), ih fun j h1 h2 ↦ h j h1 (by omega)]

private theorem exists_last_visit (y : S) (x : ℕ → S) (m : ℕ) :
    ∃ t ≤ m, (t = 0 ∨ x t = y) ∧ visitCount y x t = visitCount y x m ∧
      ∀ j, t < j → j ≤ m → x j ≠ y := by
  induction m with
  | zero => exact ⟨0, le_rfl, .inl rfl, rfl, fun j h1 h2 ↦ by omega⟩
  | succ m ih =>
    by_cases h : x (m + 1) = y
    · exact ⟨m + 1, le_rfl, .inr h, rfl, fun j h1 h2 ↦ by omega⟩
    · obtain ⟨t, htm, ht, hc, hn⟩ := ih
      refine ⟨t, by omega, ht, by rw [visitCount_succ_of_ne h, hc], fun j h1 h2 ↦ ?_⟩
      rcases Nat.lt_or_ge m j with hj | hj
      · obtain rfl : j = m + 1 := by omega
        exact h
      · exact hn j h1 hj

/-- The `k`-th visit occurs at the finite time `n` iff `n` is `0` or a visit, and there are exactly
`k` visits at the times `1, …, n`. -/
theorem hitTimeIter_eq_coe_iff (y : S) (k : ℕ) (x : ℕ → S) (n : ℕ) :
    hitTimeIter y k x = n ↔ (n = 0 ∨ x n = y) ∧ visitCount y x n = k := by
  induction k generalizing n with
  | zero =>
    have h0 : hitTimeIter y 0 x = 0 := rfl
    rw [h0]
    constructor
    · intro h
      obtain rfl : n = 0 := by exact_mod_cast h.symm
      exact ⟨.inl rfl, rfl⟩
    · rintro ⟨h | h, hc⟩
      · simp [h]
      · cases n with
        | zero => simp
        | succ n => rw [visitCount_succ_of_eq h] at hc; omega
  | succ k ih =>
    constructor
    · intro h
      have hne : hitTimeIter y k x ≠ ⊤ := fun h' ↦ by
        rw [hitTimeIter_succ_of_eq_top h'] at h
        exact ENat.top_ne_natCast n h
      obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.1 hne
      rw [hitTimeIter_succ_of_eq_coe ht.symm] at h
      have hne' : hitTime y (shiftPath t x) ≠ ⊤ := fun h' ↦ by
        rw [h', add_top] at h
        exact ENat.top_ne_natCast n h
      obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.1 hne'
      rw [← hs] at h
      obtain rfl : t + s = n := by exact_mod_cast h
      obtain ⟨h1, hv, hmin⟩ := (hitTime_eq_coe_iff y _ s).1 hs.symm
      obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
      have hv' : x (t + r + 1) = y := by
        have : r + 1 + t = t + r + 1 := by omega
        rw [← this]; exact hv
      refine ⟨.inr hv', ?_⟩
      rw [← add_assoc, visitCount_succ_of_eq hv', ← ((ih t).1 ht.symm).2,
        visitCount_eq_of_forall_ne (t := t) (by omega)]
      intro j h1 h2
      have := hmin (j - t) (by omega) (by omega)
      rwa [shiftPath, Nat.sub_add_cancel h1.le] at this
    · rintro ⟨h, hc⟩
      cases n with
      | zero => simp [visitCount] at hc
      | succ m =>
        have hv : x (m + 1) = y := h.resolve_left (by omega)
        rw [visitCount_succ_of_eq hv] at hc
        obtain ⟨t, htm, ht, hct, hn⟩ := exists_last_visit y x m
        rw [hitTimeIter_succ_of_eq_coe ((ih t).2 ⟨ht, by omega⟩),
          (hitTime_eq_coe_iff y _ (m + 1 - t)).2 ⟨by omega, ?_, ?_⟩]
        · rw [← Nat.cast_add]; congr 1; omega
        · rw [shiftPath, Nat.sub_add_cancel (by omega)]; exact hv
        · intro j h1 h2
          exact hn (j + t) (by omega) (by omega)

/-- The number of visits up to `n` is the cardinality of the set of these visits. -/
theorem coe_visitCount (y : S) (x : ℕ → S) (n : ℕ) :
    (visitCount y x n : ℕ∞) = {j : ℕ | (1 ≤ j ∧ x j = y) ∧ j ≤ n}.encard := by
  induction n with
  | zero =>
    have : {j : ℕ | (1 ≤ j ∧ x j = y) ∧ j ≤ 0} = ∅ := by
      ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega
    rw [this]; simp [visitCount]
  | succ n ih =>
    by_cases h : x (n + 1) = y
    · have : {j : ℕ | (1 ≤ j ∧ x j = y) ∧ j ≤ n + 1} =
          insert (n + 1) {j : ℕ | (1 ≤ j ∧ x j = y) ∧ j ≤ n} := by
        ext j
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_or_ge n j with hj | hj
          · exact .inl (by omega)
          · exact .inr ⟨h1, hj⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨⟨by omega, h⟩, le_rfl⟩
          · exact ⟨h1, by omega⟩
      rw [this, Set.encard_insert_of_notMem (by simp), ← ih, visitCount_succ_of_eq h]
      simp
    · have : {j : ℕ | (1 ≤ j ∧ x j = y) ∧ j ≤ n + 1} =
          {j : ℕ | (1 ≤ j ∧ x j = y) ∧ j ≤ n} := by
        ext j
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_or_ge n j with hj | hj
          · obtain rfl : j = n + 1 := by omega
            exact absurd h1.2 h
          · exact ⟨h1, hj⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, by omega⟩
      rw [this, ← ih, visitCount_succ_of_ne h]

/-! ### The occupation time -/

/-- [kallenberg2021], in the proof of Lemma 11.16: there are at least `k` visits iff the `k`-th one
occurs at a finite time. -/
theorem le_occupation_iff (y : S) (k : ℕ) (x : ℕ → S) :
    (k : ℕ∞) ≤ occupation y x ↔ hitTimeIter y k x < ⊤ := by
  constructor
  · intro h
    obtain ⟨F, hF, hcard⟩ := Set.exists_subset_encard_eq h
    have hfin : F.Finite := Set.finite_of_encard_eq_coe hcard
    obtain ⟨N, hN⟩ := hfin.bddAbove
    have hex : ∃ n, k ≤ visitCount y x n := by
      refine ⟨N, ?_⟩
      have : (k : ℕ∞) ≤ visitCount y x N := by
        rw [coe_visitCount, ← hcard]
        exact Set.encard_le_encard fun j hj ↦ ⟨hF hj, hN hj⟩
      exact_mod_cast this
    classical
    obtain ⟨n, hn, hmin⟩ : ∃ n, k ≤ visitCount y x n ∧ ∀ m < n, ¬ k ≤ visitCount y x m :=
      ⟨Nat.find hex, Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩
    have key : hitTimeIter y k x = n := by
      rw [hitTimeIter_eq_coe_iff]
      cases n with
      | zero => exact ⟨.inl rfl, by simp only [visitCount] at hn ⊢; omega⟩
      | succ n =>
        have h1 := hmin n (by omega)
        by_cases hv : x (n + 1) = y
        · rw [visitCount_succ_of_eq hv] at hn ⊢
          exact ⟨.inr hv, by omega⟩
        · rw [visitCount_succ_of_ne hv] at hn
          exact absurd hn h1
    rw [key]
    exact ENat.natCast_lt_top n
  · intro h
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h.ne
    rw [← ((hitTimeIter_eq_coe_iff y k x n).1 hn.symm).2, coe_visitCount]
    exact Set.encard_le_encard fun j hj ↦ hj.1

private theorem encard_eq_tsum_indicator (s : Set ℕ) :
    s.encard = ∑' n : ℕ, (s.indicator 1 n : ℕ∞) := by
  classical
  have hsum : ∀ F : Finset ℕ, ∑ n ∈ F, (s.indicator 1 n : ℕ∞) = ((F.filter (· ∈ s)).card : ℕ∞) := by
    intro F
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun n _ ↦ by simp [Set.indicator_apply]
  refine (HasSum.tsum_eq (hasSum_of_isLUB _ ⟨?_, ?_⟩)).symm
  · rintro _ ⟨F, rfl⟩
    simp only [hsum]
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact Set.encard_le_encard fun n hn ↦ by simpa using (Finset.mem_filter.1 hn).2
  · intro b hb
    refine ENat.forall_natCast_le_iff_le.1 fun k hk ↦ ?_
    obtain ⟨F, hF, hcard⟩ := Set.exists_subset_encard_eq hk
    have hfin : F.Finite := Set.finite_of_encard_eq_coe hcard
    have h1 := hb ⟨hfin.toFinset, rfl⟩
    simp only [hsum] at h1
    refine le_trans ?_ h1
    rw [← hcard, ← Set.encard_coe_eq_coe_finsetCard]
    exact Set.encard_le_encard fun n hn ↦ by simp [hn, hF hn]

/-- [kallenberg2021], before Lemma 11.16: the two formulas for the occupation time,
`κ_y = sup {k ; τ_y^k < ∞} = ∑_{n ≥ 1} 1{x n = y}`. -/
theorem occupation_eq (y : S) (x : ℕ → S) :
    occupation y x = (⨆ k : ℕ, ⨆ _ : hitTimeIter y k x < ⊤, (k : ℕ∞)) ∧
      occupation y x = ∑' n : ℕ, ({n : ℕ | x (n + 1) = y}.indicator 1 n : ℕ∞) := by
  constructor
  · refine le_antisymm (ENat.forall_natCast_le_iff_le.1 fun k hk ↦ ?_)
      (iSup₂_le fun k hk ↦ (le_occupation_iff y k x).2 hk)
    exact le_iSup₂ (f := fun (k : ℕ) (_ : hitTimeIter y k x < ⊤) ↦ (k : ℕ∞)) k
      ((le_occupation_iff y k x).1 hk)
  · rw [← encard_eq_tsum_indicator, ← (Nat.succ_injective).encard_image, occupation]
    congr 1
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨j - 1, by rwa [Nat.sub_add_cancel h1], by omega⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨by omega, hn⟩

/-! ### The excursions -/

/-- The stopped path follows `x` up to the hitting time and equals `y` afterwards. It has the same
hitting time. -/
theorem firstExcursion_apply (y : S) (x : ℕ → S) :
    (∀ n : ℕ, (n : ℕ∞) ≤ hitTime y x → firstExcursion y x n = x n) ∧
      (∀ n : ℕ, hitTime y x < n → firstExcursion y x n = y) ∧
      hitTime y (firstExcursion y x) = hitTime y x := by
  have h1 : ∀ n : ℕ, (n : ℕ∞) ≤ hitTime y x → firstExcursion y x n = x n := fun n hn ↦
    stoppedProcess_eq_of_le (u := fun (n : ℕ) (x : ℕ → S) ↦ x n) (τ := hitTime y) hn
  refine ⟨h1, fun n hn ↦ ?_, ?_⟩
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hn.ne_top
    have h2 : firstExcursion y x n = x (hitTime y x).untopA :=
      stoppedProcess_eq_of_ge (u := fun (n : ℕ) (x : ℕ → S) ↦ x n) (τ := hitTime y) hn.le
    rw [h2, ← hm]
    exact ((hitTime_eq_coe_iff y x m).1 hm.symm).2.1
  · rcases eq_or_ne (hitTime y x) ⊤ with h | h
    · congr 1
      funext n
      exact h1 n (h ▸ le_top)
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h
      obtain ⟨hm1, hv, hmin⟩ := (hitTime_eq_coe_iff y x m).1 hm.symm
      rw [← hm, hitTime_eq_coe_iff]
      refine ⟨hm1, by rw [h1 m hm.le, hv], fun j hj hjm ↦ ?_⟩
      rw [h1 j (hm ▸ by exact_mod_cast hjm.le)]
      exact hmin j hj hjm

/-- The recursion for the starting times of the excursions. -/
theorem excursionStart_succ (y : S) (Y : ℕ → ℕ → S) (n : ℕ) :
    excursionStart y Y (n + 1) = excursionStart y Y n + hitTime y (Y n) :=
  Finset.sum_range_succ _ _

/-- The starting times of the excursions increase. -/
theorem monotone_excursionStart (y : S) (Y : ℕ → ℕ → S) : Monotone (excursionStart y Y) :=
  monotone_nat_of_le_succ fun n ↦ by rw [excursionStart_succ]; exact le_self_add

/-- The `n`-th excursion starts at time `n` or later. -/
theorem coe_le_excursionStart (y : S) (Y : ℕ → ℕ → S) (n : ℕ) :
    (n : ℕ∞) ≤ excursionStart y Y n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [excursionStart_succ, Nat.cast_add, Nat.cast_one]
    exact add_le_add ih (one_le_hitTime y _)

/-- The intervals `[τ_n, τ_{n+1})` of formula (17) partition the times, so that (16) and (17)
determine a path. -/
theorem existsUnique_excursionStart (y : S) (Y : ℕ → ℕ → S) (t : ℕ) :
    ∃! n : ℕ, excursionStart y Y n ≤ t ∧ (t : ℕ∞) < excursionStart y Y (n + 1) := by
  classical
  have hex : ∃ n, (t : ℕ∞) < excursionStart y Y (n + 1) :=
    ⟨t, lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self t) (coe_le_excursionStart y Y (t + 1))⟩
  refine ⟨Nat.find hex, ⟨?_, Nat.find_spec hex⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]; simp [excursionStart]
    · have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      rwa [not_lt, Nat.sub_add_cancel h] at this
  · rintro m ⟨h1, h2⟩
    refine le_antisymm ?_ (Nat.find_min' hex h2)
    by_contra hlt
    rw [not_le] at hlt
    exact absurd ((Nat.find_spec hex).trans_le (monotone_excursionStart y Y hlt)) (not_lt.2 h1)

/-- [kallenberg2021], before Lemma 11.19: a path `x` is recovered by (16) and (17) from its
excursions `Y n = X^{τ_y} ∘ θ_{τ_y^n}`, whatever the paths `Y n` are when `τ_y^n = ∞`. -/
theorem hitTimeIter_eq_excursionStart (y : S) (x : ℕ → S) (Y : ℕ → ℕ → S)
    (hY : ∀ n s : ℕ, hitTimeIter y n x = s → Y n = firstExcursion y (shiftPath s x)) :
    (∀ n, hitTimeIter y n x = excursionStart y Y n) ∧
      ∀ n s t : ℕ, excursionStart y Y n = s → s ≤ t → (t : ℕ∞) < excursionStart y Y (n + 1) →
        x t = Y n (t - s) := by
  have h : ∀ n, hitTimeIter y n x = excursionStart y Y n := by
    intro n
    induction n with
    | zero => simp [hitTimeIter, excursionStart]
    | succ n ih =>
      rw [excursionStart_succ, ← ih]
      rcases eq_or_ne (hitTimeIter y n x) ⊤ with h | h
      · rw [hitTimeIter_succ_of_eq_top h, h, top_add]
      · obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.1 h
        rw [hitTimeIter_succ_of_eq_coe hs.symm, hY n s hs.symm, (firstExcursion_apply y _).2.2, hs]
  refine ⟨h, fun n s t hs hst ht ↦ ?_⟩
  have hYn := hY n s ((h n).trans hs)
  rw [excursionStart_succ, hs, hYn, (firstExcursion_apply y _).2.2] at ht
  rw [hYn, (firstExcursion_apply y _).1, shiftPath, Nat.sub_add_cancel hst]
  by_contra hlt
  rw [not_le] at hlt
  refine absurd ht (not_lt.2 ?_)
  calc (s : ℕ∞) + hitTime y (shiftPath s x) ≤ s + (t - s : ℕ) := by gcongr
    _ = t := by rw [← Nat.cast_add]; congr 1; omega

/-! ### Measurability -/

private theorem measurableSet_eval_eq [MeasurableSpace S] {y : S} (hy : MeasurableSet {y})
    {n i : ℕ} (hni : n ≤ i) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) i] {x : ℕ → S | x n = y} :=
  have h : MeasurableSet ((fun z : Set.Iic i → S ↦ z ⟨n, hni⟩) ⁻¹' {y}) :=
    measurable_pi_apply (⟨n, hni⟩ : Set.Iic i) hy
  ⟨_, h, rfl⟩

private theorem measurableSet_visitCount_eq [MeasurableSpace S] {y : S} (hy : MeasurableSet {y})
    {i : ℕ} (n : ℕ) (hni : n ≤ i) (k : ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) i] {x : ℕ → S | visitCount y x n = k} := by
  induction n generalizing k with
  | zero => exact MeasurableSet.const (0 = k)
  | succ n ih =>
    have hv := measurableSet_eval_eq hy hni
    have hset : {x : ℕ → S | visitCount y x (n + 1) = k} =
        ({x : ℕ → S | x (n + 1) = y} ∩ {x | 1 ≤ k ∧ visitCount y x n = k - 1}) ∪
          ({x : ℕ → S | x (n + 1) = y}ᶜ ∩ {x | visitCount y x n = k}) := by
      ext x
      by_cases h : x (n + 1) = y
      · simp only [Set.mem_ofPred_eq, visitCount_succ_of_eq h, Set.mem_union, Set.mem_inter_iff,
          Set.mem_compl_iff, h, true_and, not_true, false_and, or_false]
        omega
      · simp [visitCount_succ_of_ne h, h]
    rw [hset]
    exact (hv.inter ((MeasurableSet.const (1 ≤ k)).inter (ih (by omega) (k - 1)))).union
      (hv.compl.inter (ih (by omega) k))

/-- The hitting time of `y` and its iterates are optional times for the filtration induced by the
coordinates. -/
theorem isStoppingTime_hitTimeIter [MeasurableSpace S] {y : S} (hy : MeasurableSet {y}) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) (hitTime y) ∧
      ∀ k, IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) (hitTimeIter y k) := by
  have h : ∀ k, IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) (hitTimeIter y k) := by
    intro k
    refine isStoppingTime_of_measurableSet_eq fun n ↦ ?_
    have hset : {x : ℕ → S | hitTimeIter y k x = (n : ℕ∞)} =
        ({x | n = 0} ∪ {x | x n = y}) ∩ {x | visitCount y x n = k} := by
      ext x
      exact hitTimeIter_eq_coe_iff y k x n
    exact hset ▸ ((MeasurableSet.const (n = 0)).union (measurableSet_eval_eq hy le_rfl)).inter
      (measurableSet_visitCount_eq hy n le_rfl k)
  refine ⟨?_, h⟩
  have h1 : hitTimeIter y 1 = hitTime y := funext fun x ↦ (hitTimeIter_succ y 0 x).2.2
  exact h1 ▸ h 1

end Visits

/-! ### The total variation distance -/

/-- [kallenberg2021], before Theorem 11.22: for probability measures, Mathlib's total variation
distance is the norm of the difference, twice the supremum of `|P A - Q A|` over all measurable sets
`A`. So convergence in this distance is uniform convergence over the measurable sets. -/
theorem etvDist_eq_two_mul_iSup {E : Type*} [MeasurableSpace E] (P Q : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    etvDist P Q = 2 * ⨆ A : Set E, ⨆ _ : MeasurableSet A, ENNReal.ofReal |P.real A - Q.real A| := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition P Q
  have hsm := hs.measurableSet
  have hle : ∀ B, MeasurableSet B → B ⊆ s → P.real B ≤ Q.real B := fun B hB hBs ↦ by
    have := hs.le_on B
    rw [Measure.restrict_apply hB, Measure.restrict_apply hB, Set.inter_eq_left.2 hBs] at this
    exact ENNReal.toReal_mono (measure_ne_top _ _) this
  have hge : ∀ B, MeasurableSet B → B ⊆ sᶜ → Q.real B ≤ P.real B := fun B hB hBs ↦ by
    have := hs.ge_on_compl B
    rw [Measure.restrict_apply hB, Measure.restrict_apply hB, Set.inter_eq_left.2 hBs] at this
    exact ENNReal.toReal_mono (measure_ne_top _ _) this
  have hPc := probReal_compl_eq_one_sub (μ := P) hsm
  have hQc := probReal_compl_eq_one_sub (μ := Q) hsm
  have hsup : (⨆ A : Set E, ⨆ _ : MeasurableSet A, ENNReal.ofReal |P.real A - Q.real A|) =
      ENNReal.ofReal (Q.real s - P.real s) := by
    refine le_antisymm (iSup₂_le fun A hA ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · have a1 := measureReal_inter_add_sdiff (μ := P) (s := A) hsm
      have a2 := measureReal_inter_add_sdiff (μ := Q) (s := A) hsm
      have a3 := measureReal_inter_add_sdiff (μ := P) (s := s) hA
      have a4 := measureReal_inter_add_sdiff (μ := Q) (s := s) hA
      have a5 := measureReal_inter_add_sdiff (μ := P) (s := sᶜ) hA
      have a6 := measureReal_inter_add_sdiff (μ := Q) (s := sᶜ) hA
      have e1 : A \ s = sᶜ ∩ A := by rw [Set.sdiff_eq, Set.inter_comm]
      rw [Set.inter_comm A s, e1] at a1 a2
      have b1 := hle (s ∩ A) (hsm.inter hA) Set.inter_subset_left
      have b2 := hle (s \ A) (hsm.diff hA) Set.sdiff_subset
      have b3 := hge (sᶜ ∩ A) (hsm.compl.inter hA) Set.inter_subset_left
      have b4 := hge (sᶜ \ A) (hsm.compl.diff hA) Set.sdiff_subset
      rw [abs_le]
      constructor <;> linarith
    · refine le_trans ?_ (le_iSup₂ (f := fun (A : Set E) (_ : MeasurableSet A) ↦
        ENNReal.ofReal |P.real A - Q.real A|) s hsm)
      rw [abs_sub_comm]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  rw [hsup, ← ofReal_tvDist, hs.tvDist_eq, hPc, hQc,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

end Kallenberg.Internal.Markov
