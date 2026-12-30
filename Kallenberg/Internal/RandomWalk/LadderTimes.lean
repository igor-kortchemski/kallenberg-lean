/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Process.Independence
public import Kallenberg.Brownian.BridgeDefinitions
public import Kallenberg.RandomWalk.LadderDefinitions
public import Kallenberg.Internal.RandomWalk.Returns

/-! # Auxiliary results: the ladder times and 12.13

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.LadderTimes`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.RandomWalk

/-! ### Deterministic facts on the ladder times -/

section Deterministic

variable {S : Type*}

/-- The infimum in `ℕ∞` of the integers with a property is `k` iff `k` is the first integer with
this property. -/
private theorem iInf_coe_eq_coe_iff (p : ℕ → Prop) (k : ℕ) :
    (⨅ (i : ℕ) (_ : p i), (i : ℕ∞)) = k ↔ p k ∧ ∀ i < k, ¬ p i := by
  classical
  constructor
  · intro h
    by_cases hp : ∃ i, p i
    · have e : (⨅ (i : ℕ) (_ : p i), (i : ℕ∞)) = (Nat.find hp : ℕ) :=
        le_antisymm (iInf₂_le _ (Nat.find_spec hp))
          (le_iInf₂ fun i hi ↦ Nat.cast_le.2 (Nat.find_min' hp hi))
      have e' : Nat.find hp = k := Nat.cast_injective (R := ℕ∞) (e.symm.trans h)
      rw [← e']
      exact ⟨Nat.find_spec hp, fun i hi ↦ Nat.find_min hp hi⟩
    · have e : (⨅ (i : ℕ) (_ : p i), (i : ℕ∞)) = ⊤ :=
        top_le_iff.1 (le_iInf₂ fun i hi ↦ (hp ⟨i, hi⟩).elim)
      exact (ENat.natCast_ne_top k (h.symm.trans e)).elim
  · rintro ⟨hk, h⟩
    exact le_antisymm (iInf₂_le k hk)
      (le_iInf₂ fun i hi ↦ Nat.cast_le.2 (not_lt.1 fun hik ↦ h i hik hi))

/-- Check of `ladderTime`: the time `T (n + 1)` is the integer `k` iff `T n` is an integer `j < k`,
the relation holds between `x j` and `x k`, and it fails between `x j` and every term strictly
between them. So the finite ladder times are strictly increasing, and `T n = ⊤` implies
`T (n + 1) = ⊤`. -/
theorem ladderTime_succ_eq_coe_iff {S : Type*} (r : S → S → Prop) (x : ℕ → S) (n k : ℕ) :
    ladderTime r x (n + 1) = k ↔ ∃ j : ℕ, ladderTime r x n = j ∧ j < k ∧ r (x j) (x k) ∧
      ∀ i, j < i → i < k → ¬ r (x j) (x i) := by
  rw [ladderTime, iInf_coe_eq_coe_iff]
  obtain h | ⟨j, hj⟩ := (eq_or_ne (ladderTime r x n) ⊤).imp_right ENat.ne_top_iff_exists.1
  · constructor
    · rintro ⟨⟨h1, -⟩, -⟩
      rw [h] at h1
      exact (not_top_lt h1).elim
    · rintro ⟨j, hj, -⟩
      exact (ENat.natCast_ne_top j (hj.symm.trans h)).elim
  · rw [← hj]
    simp only [ENat.toNat_natCast, Nat.cast_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨j, rfl, h1, h2, fun i hi hik hr ↦ h3 i hik ⟨hi, hr⟩⟩
    · rintro ⟨j', hj', h1, h2, h3⟩
      obtain rfl : j = j' := Nat.cast_injective (R := ℕ∞) hj'
      exact ⟨⟨h1, h2⟩, fun i hik hi ↦ h3 i hi.1 hik hi.2⟩

/-- The ladder time of order `0` is `0`. -/
theorem ladderTime_zero_eq_coe_iff (r : S → S → Prop) (x : ℕ → S) (k : ℕ) :
    ladderTime r x 0 = k ↔ k = 0 := by
  rw [ladderTime, eq_comm]
  exact Nat.cast_eq_zero

/-- The first ladder time is `k` iff `k ≥ 1` is the first index whose term is in relation with
`x 0`. -/
theorem ladderTime_one_eq_coe_iff (r : S → S → Prop) (x : ℕ → S) (k : ℕ) :
    ladderTime r x 1 = k ↔ 0 < k ∧ r (x 0) (x k) ∧ ∀ i, 0 < i → i < k → ¬ r (x 0) (x i) := by
  rw [← zero_add 1, ladderTime_succ_eq_coe_iff]
  constructor
  · rintro ⟨j, hj, h⟩
    obtain rfl := (ladderTime_zero_eq_coe_iff r x j).1 hj
    exact h
  · exact fun h ↦ ⟨0, (ladderTime_zero_eq_coe_iff r x 0).2 rfl, h⟩

/-- The first ladder time is after `n` iff no term of index `1, …, n` is in relation with `x 0`. -/
theorem lt_ladderTime_one_iff (r : S → S → Prop) (x : ℕ → S) (n : ℕ) :
    n < ladderTime r x 1 ↔ ∀ k, 0 < k → k ≤ n → ¬ r (x 0) (x k) := by
  classical
  constructor
  · intro h k hk hkn hr
    have hex : ∃ i, 0 < i ∧ r (x 0) (x i) := ⟨k, hk, hr⟩
    have h1 : ladderTime r x 1 = (Nat.find hex : ℕ) :=
      (ladderTime_one_eq_coe_iff r x _).2 ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2,
        fun i hi hik hr' ↦ Nat.find_min hex hik ⟨hi, hr'⟩⟩
    rw [h1, Nat.cast_lt] at h
    have h2 := Nat.find_min' hex ⟨hk, hr⟩
    omega
  · intro h
    by_contra hn
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n) (not_lt.1 hn))
    rw [← hk, Nat.cast_lt, not_lt] at hn
    obtain ⟨h1, h2, -⟩ := (ladderTime_one_eq_coe_iff r x k).1 hk.symm
    exact h k h1 hn h2

/-- The ladder times before a finite ladder time are smaller. -/
theorem exists_ladderTime_eq_lt_of_lt (r : S → S → Prop) (x : ℕ → S) {l n k : ℕ} (hln : l < n)
    (hn : ladderTime r x n = k) : ∃ j : ℕ, ladderTime r x l = j ∧ j < k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    obtain ⟨j, hj, hjk, -⟩ := (ladderTime_succ_eq_coe_iff r x n k).1 hn
    obtain h | rfl := Nat.lt_succ_iff_lt_or_eq.1 hln
    · obtain ⟨i, hi, hij⟩ := ih h hj
      exact ⟨i, hi, hij.trans hjk⟩
    · exact ⟨j, hj, hjk⟩

/-- The finite ladder times are distinct. -/
theorem eq_of_ladderTime_eq_coe (r : S → S → Prop) (x : ℕ → S) {l n k : ℕ}
    (hl : ladderTime r x l = k) (hn : ladderTime r x n = k) : l = n := by
  obtain h | h | h := lt_trichotomy l n
  · obtain ⟨j, hj, hjk⟩ := exists_ladderTime_eq_lt_of_lt r x h hn
    exact (hjk.ne (Nat.cast_injective (R := ℕ∞) (hj.symm.trans hl))).elim
  · exact h
  · obtain ⟨j, hj, hjk⟩ := exists_ladderTime_eq_lt_of_lt r x h hl
    exact (hjk.ne (Nat.cast_injective (R := ℕ∞) (hj.symm.trans hn))).elim

/-- An index is a ladder time if its term is in relation with all terms before it. The converse
holds for a transitive relation such that `r b c` holds when `r a c` holds and `r a b` fails. -/
theorem exists_ladderTime_eq_coe_iff_forall {r : S → S → Prop} (htrans : ∀ a b c, r a b → r b c → r a c)
    (hneg : ∀ a b c, ¬ r a b → r a c → r b c) (x : ℕ → S) (k : ℕ) :
    (∃ n, ladderTime r x n = k) ↔ ∀ j < k, r (x j) (x k) := by
  classical
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing k with
    | zero =>
      obtain rfl := (ladderTime_zero_eq_coe_iff r x k).1 hn
      exact fun j hj ↦ (Nat.not_lt_zero j hj).elim
    | succ n ih =>
      obtain ⟨j, hj, hjk, hr, h⟩ := (ladderTime_succ_eq_coe_iff r x n k).1 hn
      intro i hi
      obtain h' | rfl | h' := lt_trichotomy i j
      · exact htrans _ _ _ (ih j hj i h') hr
      · exact hr
      · exact hneg _ _ _ (h i h' hi) hr
  · intro h
    obtain rfl | hk := Nat.eq_zero_or_pos k
    · exact ⟨0, (ladderTime_zero_eq_coe_iff r x 0).2 rfl⟩
    -- the last ladder time `j` before `k`
    let p : ℕ → Prop := fun j ↦ j < k ∧ ∃ n, ladderTime r x n = j
    have hp0 : p 0 := ⟨hk, 0, (ladderTime_zero_eq_coe_iff r x 0).2 rfl⟩
    obtain ⟨hj, n, hn⟩ : p (Nat.findGreatest p k) := Nat.findGreatest_spec (Nat.zero_le k) hp0
    refine ⟨n + 1, (ladderTime_succ_eq_coe_iff r x n k).2 ⟨_, hn, hj, h _ hj, fun i hi hik hr ↦ ?_⟩⟩
    have hex : ∃ i, Nat.findGreatest p k < i ∧ r (x (Nat.findGreatest p k)) (x i) := ⟨i, hi, hr⟩
    have hle := Nat.find_min' hex ⟨hi, hr⟩
    have h1 : p (Nat.find hex) := by
      refine ⟨hle.trans_lt hik, n + 1, (ladderTime_succ_eq_coe_iff r x n _).2 ⟨_, hn,
        (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun l hl hl' hr' ↦ Nat.find_min hex hl' ⟨hl, hr'⟩⟩⟩
    exact absurd (Nat.le_findGreatest (hle.trans hik.le) h1) (not_le.2 (Nat.find_spec hex).1)

/-- Check of `ladderTime`: the finite strict ascending ladder times are the indices of the terms
larger than all terms before them, and the finite weak ones are the indices of the terms at least as
large as all terms before them. The index `0` is the ladder time of order `0`. -/
theorem exists_ladderTime_eq_iff (x : ℕ → ℝ) (k : ℕ) :
    ((∃ n, ladderTime (· < ·) x n = k) ↔ ∀ j < k, x j < x k) ∧
      ((∃ n, ladderTime (· ≤ ·) x n = k) ↔ ∀ j < k, x j ≤ x k) :=
  ⟨exists_ladderTime_eq_coe_iff_forall (r := (· < ·)) (fun _ _ _ ↦ lt_trans)
      (fun _ _ _ h h' ↦ (not_lt.1 h).trans_lt h') x k,
    exists_ladderTime_eq_coe_iff_forall (r := (· ≤ ·)) (fun _ _ _ ↦ le_trans)
      (fun _ _ _ h h' ↦ (not_le.1 h).le.trans h') x k⟩

/-- The ladder times depend only on the relation between the terms. -/
theorem ladderTime_congr {S' : Type*} {r : S → S → Prop} {r' : S' → S' → Prop} {x : ℕ → S} {x' : ℕ → S'}
    (h : ∀ i j, r (x i) (x j) ↔ r' (x' i) (x' j)) (n : ℕ) : ladderTime r x n = ladderTime r' x' n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ladderTime, ih, h]

/-- Check of the descending ladder times: they are the ascending ladder times of `-X`. -/
theorem descTime_eq_ascTime_neg {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    strictDescTime X n ω = strictAscTime (fun k ω ↦ -X k ω) n ω ∧
      weakDescTime X n ω = weakAscTime (fun k ω ↦ -X k ω) n ω :=
  ⟨ladderTime_congr (r := (· > ·)) (r' := (· < ·)) (x := fun k ↦ X k ω) (x' := fun k ↦ -X k ω)
      (fun _ _ ↦ neg_lt_neg_iff.symm) n,
    ladderTime_congr (r := (· ≥ ·)) (r' := (· ≤ ·)) (x := fun k ↦ X k ω) (x' := fun k ↦ -X k ω)
      (fun _ _ ↦ neg_le_neg_iff.symm) n⟩

/-- The mass of `B` for a sum of Dirac masses over a set of indices. -/
private theorem sum_dirac_apply [MeasurableSpace S] (s : Set ℕ) (f : ℕ → S) {B : Set S}
    (hB : MeasurableSet B) :
    Measure.sum (fun n : s ↦ Measure.dirac (f n)) B = ({n : ℕ | n ∈ s ∧ f n ∈ B}.encard : ℝ≥0∞) := by
  rw [Measure.sum_apply _ hB, ← ENNReal.tsum_set_one, tsum_subtype s fun n ↦ Measure.dirac (f n) B,
    tsum_subtype {n : ℕ | n ∈ s ∧ f n ∈ B} fun _ ↦ (1 : ℝ≥0∞)]
  refine tsum_congr fun n ↦ ?_
  by_cases h1 : n ∈ s <;> by_cases h2 : f n ∈ B <;> simp [Set.indicator, Measure.dirac_apply' _ hB, h1, h2]

/-- Check of `ladderOccupation` and `occupationBefore`: the mass of `B` is the number of indices
whose term is in `B`, finite or infinite. -/
theorem occupation_apply {S : Type*} [MeasurableSpace S] (r : S → S → Prop) (x : ℕ → S) (T : ℕ∞) {B : Set S}
    (hB : MeasurableSet B) :
    ladderOccupation r x B =
        ({n : ℕ | ladderTime r x n < ⊤ ∧ x (ladderTime r x n).toNat ∈ B}.encard : ℝ≥0∞) ∧
      occupationBefore x T B = ({n : ℕ | (n : ℕ∞) < T ∧ x n ∈ B}.encard : ℝ≥0∞) :=
  ⟨sum_dirac_apply {n | ladderTime r x n < ⊤} (fun n ↦ x (ladderTime r x n).toNat) hB,
    sum_dirac_apply {n : ℕ | (n : ℕ∞) < T} x hB⟩

/-- For a relation invariant under translations, the ladder time after `T n = j` is `j` plus the
first ladder time of the sequence `x (j + i) - x j`. -/
private theorem ladderTime_succ_eq_add_iff {r : ℝ → ℝ → Prop} (hr_add : ∀ a b c, r (a + c) (b + c) ↔ r a b)
    {x : ℕ → ℝ} {n j : ℕ} (hj : ladderTime r x n = j) (k : ℕ) :
    ladderTime r x (n + 1) = (j + k : ℕ) ↔ ladderTime r (fun i ↦ x (j + i) - x j) 1 = k := by
  have hr (i : ℕ) : r (x (j + 0) - x j) (x (j + i) - x j) ↔ r (x j) (x (j + i)) := by
    rw [← hr_add _ _ (x j), sub_add_cancel, sub_add_cancel, add_zero]
  rw [ladderTime_succ_eq_coe_iff, ladderTime_one_eq_coe_iff]
  simp only [hr]
  constructor
  · rintro ⟨j', hj', h1, h2, h3⟩
    obtain rfl : j = j' := Nat.cast_injective (R := ℕ∞) (hj.symm.trans hj')
    exact ⟨by omega, h2, fun i hi hik ↦ h3 (j + i) (by omega) (by omega)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨j, hj, by omega, h2, fun i hi hik ↦ ?_⟩
    have h := h3 (i - j) (by omega) (by omega)
    rwa [Nat.add_sub_cancel' hi.le] at h

end Deterministic

/-! ### The ladder times are optional -/

section LadderTimes

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- The event that a ladder time of an adapted process is `k` belongs to the σ-field at time `k`. -/
private theorem measurableSet_ladderTime_eq {S : Type*} [MeasurableSpace S] {Y : ℕ → Ω → S}
    {𝓕 : Filtration ℕ m} (hY : Adapted 𝓕 Y) {r : S → S → Prop}
    (hr : MeasurableSet {p : S × S | r p.1 p.2}) (n k : ℕ) :
    MeasurableSet[𝓕 k] {ω | ladderTime r (fun k ↦ Y k ω) n = k} := by
  induction n generalizing k with
  | zero => exact MeasurableSet.const ((0 : ℕ∞) = k)
  | succ n ih =>
    have hrm {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) : MeasurableSet[𝓕 k] {ω | r (Y i ω) (Y j ω)} :=
      (((hY i).mono (𝓕.mono hi) le_rfl).prodMk ((hY j).mono (𝓕.mono hj) le_rfl)) hr
    have e : {ω | ladderTime r (fun k ↦ Y k ω) (n + 1) = k} =
        ⋃ (j : ℕ) (_ : j < k), {ω | ladderTime r (fun k ↦ Y k ω) n = j} ∩ ({ω | r (Y j ω) (Y k ω)} ∩
          ⋂ (i : ℕ) (_ : j < i) (_ : i < k), {ω | r (Y j ω) (Y i ω)}ᶜ) := by
      ext ω
      simp only [Set.mem_ofPred_eq, ladderTime_succ_eq_coe_iff, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_iInter, Set.mem_compl_iff, exists_prop]
      exact exists_congr fun j ↦ by tauto
    rw [e]
    exact .iUnion fun j ↦ .iUnion fun hj ↦ (𝓕.mono hj.le _ (ih j)).inter ((hrm hj.le le_rfl).inter
      (.iInter fun i ↦ .iInter fun _ ↦ .iInter fun hi ↦ (hrm hj.le hi.le).compl))

/-- [kallenberg2021], before Lemma 12.13: the ladder times of an adapted process are optional, for
any measurable relation. -/
theorem isStoppingTime_ladderTime {S : Type*} [MeasurableSpace S] {Y : ℕ → Ω → S} {𝓕 : Filtration ℕ m}
    (hY : Adapted 𝓕 Y) {r : S → S → Prop} (hr : MeasurableSet {p : S × S | r p.1 p.2}) (n : ℕ) :
    IsStoppingTime 𝓕 fun ω ↦ ladderTime r (fun k ↦ Y k ω) n :=
  isStoppingTime_of_measurableSet_eq fun k ↦ measurableSet_ladderTime_eq hY hr n k

/-- [kallenberg2021], before Lemma 12.13: the four sequences of ladder times of an adapted real
process are optional. -/
theorem isStoppingTime_ladderTimes {𝓕 : Filtration ℕ m} (hX : Adapted 𝓕 X) (n : ℕ) :
    IsStoppingTime 𝓕 (strictAscTime X n) ∧ IsStoppingTime 𝓕 (weakAscTime X n) ∧
      IsStoppingTime 𝓕 (strictDescTime X n) ∧ IsStoppingTime 𝓕 (weakDescTime X n) :=
  ⟨isStoppingTime_ladderTime (r := (· < ·)) hX measurableSet_lt' n,
    isStoppingTime_ladderTime (r := (· ≤ ·)) hX measurableSet_le' n,
    isStoppingTime_ladderTime (r := (· > ·)) hX (measurableSet_lt measurable_snd measurable_fst) n,
    isStoppingTime_ladderTime (r := (· ≥ ·)) hX (measurableSet_le measurable_snd measurable_fst) n⟩

/-- In the space of sequences, the event that a ladder time is `k` is measurable. -/
private theorem measurableSet_setOf_ladderTime_eq {S : Type*} [MeasurableSpace S] {r : S → S → Prop}
    (hr : MeasurableSet {p : S × S | r p.1 p.2}) (n k : ℕ) :
    MeasurableSet {x : ℕ → S | ladderTime r x n = k} :=
  measurableSet_ladderTime_eq (𝓕 := ⟨fun _ ↦ MeasurableSpace.pi, monotone_const, fun _ ↦ le_rfl⟩)
    (Y := fun k x ↦ x k) (fun k ↦ measurable_pi_apply k) hr n k

/-! ### The renewal property -/

/-- The process `X (j + i) - X j` after the time `j` is measurable for any σ-field that makes the
steps after `j` measurable. -/
private theorem measurable_shift_of_steps {Ω : Type*} {m₀ : MeasurableSpace Ω} {X : ℕ → Ω → ℝ} (j : ℕ)
    (h : ∀ k, Measurable fun ω ↦ X (j + k + 1) ω - X (j + k) ω) :
    Measurable fun ω (i : ℕ) ↦ X (j + i) ω - X j ω := by
  refine Measurable.of_eval fun i ↦ ?_
  have e : (fun ω ↦ X (j + i) ω - X j ω) =
      fun ω ↦ ∑ k ∈ Finset.range i, (X (j + k + 1) ω - X (j + k) ω) :=
    funext fun ω ↦ (Finset.sum_range_sub (fun k ↦ X (j + k) ω) i).symm
  rw [e]
  exact Finset.measurable_fun_sum _ fun k _ ↦ h k

/-- For an `𝓕`-random walk, the walk `X (j + i) - X j` after the time `j` is independent of `𝓕 j`.
-/
theorem indep_shift_of_isRandomWalkFor {𝓕 : Filtration ℕ m} (hX : IsRandomWalkFor X 𝓕 P) (j : ℕ) :
    Indep (𝓕 j) (MeasurableSpace.comap (fun ω (i : ℕ) ↦ X (j + i) ω - X j ω) inferInstance) P := by
  have hs (k : ℕ) : Measurable[𝓕 (k + 1)] fun ω ↦ X (k + 1) ω - X k ω :=
    (hX.adapted (k + 1)).sub ((hX.adapted k).mono (𝓕.mono k.le_succ) le_rfl)
  -- the σ-field `𝓕 j`, then those of the steps after `j`
  let M : ℕ → MeasurableSpace Ω := fun
    | 0 => 𝓕 j
    | k + 1 => MeasurableSpace.comap (fun ω ↦ X (j + k + 1) ω - X (j + k) ω) inferInstance
  have hM (k : ℕ) : M k ≤ 𝓕 (j + k) := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact (hs (j + k)).comap_le
  have hi : iIndep M P := by
    refine iIndep_of_indep_initialSegments fun n ↦ ?_
    exact indep_of_indep_of_le_left (hX.indep_step (j + n))
      (iSup₂_le fun k hk ↦ (hM k).trans (𝓕.mono (Nat.add_le_add_left hk j)))
  have h := indep_iSup_of_disjoint (fun k ↦ (hM k).trans (𝓕.le _)) hi
    (S := {0}) (T := {k | 0 < k}) (by simp)
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h ?_) ?_
  · refine Measurable.comap_le (measurable_shift_of_steps j fun k ↦ ?_)
    exact Measurable.mono (comap_measurable _)
      (le_iSup₂ (f := fun k (_ : k ∈ {k | 0 < k}) ↦ M k) (k + 1) k.succ_pos) le_rfl
  · exact le_iSup₂ (f := fun k (_ : k ∈ ({0} : Set ℕ)) ↦ M k) 0 rfl

/-- [kallenberg2021], before Lemma 12.13: the pairs (ladder time, ladder height) form a random walk
that may terminate. Let `T n` be the ladder times of an `𝓕`-random walk for a measurable relation
invariant under translations, such as `<`, `≤`, `>`, `≥`. On the event `T n < ⊤`, the pair of
`T (n + 1) - T n` and `X (T (n + 1)) - X (T n)` is independent of the σ-field at time `T n`, and it
has the law of the first pair `(T 1, X (T 1))`. This law has total mass `P(T 1 < ⊤)`, which can be
less than `1`. All pairs are looked at only where the times are finite. -/
theorem measure_inter_ladder_step_mem {𝓕 : Filtration ℕ m} (hX : IsRandomWalkFor X 𝓕 P) {r : ℝ → ℝ → Prop}
    (hr : MeasurableSet {p : ℝ × ℝ | r p.1 p.2}) (hr_add : ∀ a b c, r (a + c) (b + c) ↔ r a b) (n : ℕ)
    {T : ℕ → Ω → ℕ∞} (hT : ∀ n ω, T n ω = ladderTime r (fun k ↦ X k ω) n)
    (hTn : IsStoppingTime 𝓕 (T n)) {G : Set Ω} (hG : MeasurableSet[hTn.ambientSpace] G)
    {A : Set (ℕ × ℝ)} (hA : MeasurableSet A) :
    P (G ∩ {ω | T (n + 1) ω < ⊤ ∧
        ((T (n + 1) ω).toNat - (T n ω).toNat, X (T (n + 1) ω).toNat ω - X (T n ω).toNat ω) ∈ A}) =
      P (G ∩ {ω | T n ω < ⊤}) * P {ω | T 1 ω < ⊤ ∧ ((T 1 ω).toNat, X (T 1 ω).toNat ω) ∈ A} := by
  -- the sequences whose first ladder time and height give a point of `A`
  let C : Set (ℕ → ℝ) := ⋃ k : ℕ, {x | ladderTime r x 1 = k} ∩ (fun x ↦ (k, x k)) ⁻¹' A
  have hC : MeasurableSet C := .iUnion fun k ↦ (measurableSet_setOf_ladderTime_eq hr 1 k).inter
    ((measurable_const.prodMk (measurable_pi_apply k)) hA)
  have hCm (x : ℕ → ℝ) : x ∈ C ↔ ∃ k : ℕ, ladderTime r x 1 = k ∧ (k, x k) ∈ A := by
    simp [C]
  have hfin {t : ℕ∞} (ht : t < ⊤) : ∃ k : ℕ, t = k :=
    (ENat.ne_top_iff_exists.1 ht.ne).imp fun _ h ↦ h.symm
  have e1 : {ω | T 1 ω < ⊤ ∧ ((T 1 ω).toNat, X (T 1 ω).toNat ω) ∈ A} = (fun ω k ↦ X k ω) ⁻¹' C := by
    ext ω
    rw [Set.mem_preimage, hCm, ← hT 1 ω]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨k, hk⟩ := hfin h1
      rw [hk, ENat.toNat_natCast] at h2
      exact ⟨k, hk, h2⟩
    · rintro ⟨k, hk, h⟩
      change T 1 ω < ⊤ ∧ ((T 1 ω).toNat, X (T 1 ω).toNat ω) ∈ A
      rw [hk, ENat.toNat_natCast]
      exact ⟨ENat.natCast_lt_top k, h⟩
  let F : ℕ → Set Ω := fun j ↦ G ∩ {ω | T n ω = j}
  have hF (j : ℕ) : MeasurableSet[𝓕 j] (F j) := by
    have e : F j = G ∩ {ω | T n ω ≤ (j : ℕ∞)} ∩ {ω | T n ω = (j : ℕ∞)} := by
      ext ω
      exact ⟨fun h ↦ ⟨⟨h.1, le_of_eq h.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    rw [e]
    exact (hG.2 j).inter (hTn.measurableSet_eq j)
  have hFd : Pairwise (Function.onFun Disjoint F) := fun i j hij ↦
    Set.disjoint_left.2 fun ω hi hj ↦ hij (Nat.cast_injective (R := ℕ∞) (hi.2.symm.trans hj.2))
  have hS (j : ℕ) : Measurable fun ω (i : ℕ) ↦ X (j + i) ω - X j ω :=
    Measurable.of_eval fun i ↦ ((hX.adapted (j + i)).mono (𝓕.le _) le_rfl).sub
      ((hX.adapted j).mono (𝓕.le _) le_rfl)
  have e2 : G ∩ {ω | T (n + 1) ω < ⊤ ∧
      ((T (n + 1) ω).toNat - (T n ω).toNat, X (T (n + 1) ω).toNat ω - X (T n ω).toNat ω) ∈ A} =
        ⋃ j, F j ∩ (fun ω (i : ℕ) ↦ X (j + i) ω - X j ω) ⁻¹' C := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, hCm, F, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hω, h1, h2⟩
      obtain ⟨l, hl⟩ := hfin h1
      obtain ⟨j, hj, hjl, -⟩ := (ladderTime_succ_eq_coe_iff r _ n l).1 ((hT _ _).symm.trans hl)
      have hj' : T n ω = j := (hT n ω).trans hj
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjl.le
      rw [hl, hj', ENat.toNat_natCast, ENat.toNat_natCast, Nat.add_sub_cancel_left] at h2
      exact ⟨j, ⟨hω, hj'⟩, k, (ladderTime_succ_eq_add_iff hr_add hj k).1 ((hT _ _).symm.trans hl), h2⟩
    · rintro ⟨j, ⟨hω, hj⟩, k, hk, h2⟩
      have hl : T (n + 1) ω = (j + k : ℕ) :=
        (hT _ _).trans ((ladderTime_succ_eq_add_iff hr_add ((hT _ _).symm.trans hj) k).2 hk)
      refine ⟨hω, ?_⟩
      rw [hl, hj, ENat.toNat_natCast, ENat.toNat_natCast, Nat.add_sub_cancel_left]
      exact ⟨ENat.natCast_lt_top _, h2⟩
  have e3 : G ∩ {ω | T n ω < ⊤} = ⋃ j, F j := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, F, Set.mem_ofPred_eq, exists_and_left]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ hfin h, ?_⟩
    rintro ⟨k, hk⟩
    rw [hk]
    exact ENat.natCast_lt_top k
  have key (j : ℕ) : P (F j ∩ (fun ω (i : ℕ) ↦ X (j + i) ω - X j ω) ⁻¹' C) =
      P (F j) * P ((fun ω k ↦ X k ω) ⁻¹' C) := by
    rw [(Indep_iff _ _ _).1 (indep_shift_of_isRandomWalkFor hX j) _ _ (hF j) ⟨C, hC, rfl⟩,
      (identDistrib_shift hX.isRandomWalk j).measure_mem_eq hC]
  rw [e1, e2, e3, measure_iUnion hFd fun j ↦ 𝓕.le j _ (hF j),
    measure_iUnion (fun i j hij ↦ (hFd hij).mono Set.inter_subset_left Set.inter_subset_left)
      fun j ↦ (𝓕.le j _ (hF j)).inter (hS j hC), tsum_congr key, ENNReal.tsum_mul_right]

end LadderTimes

/-! ### 12.13: duality -/

section Duality

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- The event that the ladder time of order `k` is `n`, with `X n ∈ B`, is measurable up to a null
set. -/
private theorem nullMeasurableSet_ladderTime_eq (hX : IsRandomWalk X P) {r : ℝ → ℝ → Prop}
    (hr : MeasurableSet {p : ℝ × ℝ | r p.1 p.2}) (k n : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    NullMeasurableSet {ω | ladderTime r (fun k ↦ X k ω) k = n ∧ X n ω ∈ B} P :=
  (AEMeasurable.of_eval fun i ↦ aemeasurable_of_isRandomWalk hX i :
    AEMeasurable (fun ω k ↦ X k ω) P).nullMeasurableSet_preimage
      ((measurableSet_setOf_ladderTime_eq hr k n).inter (measurable_pi_apply n hB))

/-- Reversal of the steps: the probability that `X j` is in relation with `X n` for all `j < n` is
the probability that `X 0` is in relation with `X j` for `1 ≤ j ≤ n`, with the same `X n`. -/
private theorem measure_forall_rel_eq (hX : IsRandomWalk X P) {r : ℝ → ℝ → Prop}
    (hr : MeasurableSet {p : ℝ × ℝ | r p.1 p.2}) (hr_add : ∀ a b c, r (a + c) (b + c) ↔ r a b) (n : ℕ)
    {B : Set ℝ} (hB : MeasurableSet B) :
    P {ω | (∀ j < n, r (X j ω) (X n ω)) ∧ X n ω ∈ B} =
      P {ω | (∀ j, 0 < j → j ≤ n → r (X 0 ω) (X j ω)) ∧ X n ω ∈ B} := by
  cases n with
  | zero =>
    congr 1
    ext ω
    refine and_congr_left fun _ ↦ ⟨fun _ j h h' ↦ ?_, fun _ j h ↦ ?_⟩ <;> omega
  | succ n =>
    let D : Set (Fin (n + 1) → ℝ) := (⋂ i, (fun y ↦ ((0 : ℝ), y i)) ⁻¹' {p : ℝ × ℝ | r p.1 p.2}) ∩
      (fun y ↦ y (Fin.last n)) ⁻¹' B
    have hD : MeasurableSet D := (MeasurableSet.iInter fun i ↦
      (measurable_const.prodMk (measurable_pi_apply i)) hr).inter (measurable_pi_apply _ hB)
    have hDm (y : Fin (n + 1) → ℝ) : y ∈ D ↔ (∀ i, r 0 (y i)) ∧ y (Fin.last n) ∈ B := by simp [D]
    have hsub (a b : ℝ) : r 0 (b - a) ↔ r a b := by
      rw [← hr_add 0 (b - a) a, zero_add, sub_add_cancel]
    have h := (identDistrib_reversed hX (n + 1)).measure_mem_eq hD
    have e1 : P {ω | (∀ j < n + 1, r (X j ω) (X (n + 1) ω)) ∧ X (n + 1) ω ∈ B} =
        P ((fun ω (i : Fin (n + 1)) ↦ X (n + 1) ω - X (n + 1 - 1 - (i : ℕ)) ω) ⁻¹' D) := by
      refine measure_congr (eventuallyEqSet_iff.2 ?_)
      filter_upwards [hX.zero_ae] with ω h0
      rw [Set.mem_preimage, hDm]
      simp only [hsub, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, h0, sub_zero]
      refine and_congr_left fun _ ↦ ⟨fun h i ↦ h _ (by omega), fun h j hj ↦ ?_⟩
      have h' := h ⟨n - j, by omega⟩
      rwa [show n - (n - j) = j by omega] at h'
    have e2 : P {ω | (∀ j, 0 < j → j ≤ n + 1 → r (X 0 ω) (X j ω)) ∧ X (n + 1) ω ∈ B} =
        P ((fun ω (i : Fin (n + 1)) ↦ X ((i : ℕ) + 1) ω) ⁻¹' D) := by
      refine measure_congr (eventuallyEqSet_iff.2 ?_)
      filter_upwards [hX.zero_ae] with ω h0
      rw [Set.mem_preimage, hDm]
      simp only [Fin.val_last, h0]
      refine and_congr_left fun _ ↦ ⟨fun h i ↦ h _ (by omega) (by omega), fun h j hj hjn ↦ ?_⟩
      have h' := h ⟨j - 1, by omega⟩
      rwa [show j - 1 + 1 = j by omega] at h'
    rw [e1, e2, h]

/-- Formula (8) for a relation `r` and its negation `s`. -/
private theorem tsum_measure_ladderTime_eq_aux (hX : IsRandomWalk X P) {r s : ℝ → ℝ → Prop}
    (hr : MeasurableSet {p : ℝ × ℝ | r p.1 p.2}) (hr_add : ∀ a b c, r (a + c) (b + c) ↔ r a b)
    (hs : ∀ a b, ¬ s a b ↔ r a b) (htrans : ∀ a b c, r a b → r b c → r a c)
    (hneg : ∀ a b c, ¬ r a b → r a c → r b c) (n : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    ∑' k, P {ω | ladderTime r (fun k ↦ X k ω) k = n ∧ X n ω ∈ B} =
      P {ω | n < ladderTime s (fun k ↦ X k ω) 1 ∧ X n ω ∈ B} := by
  have hd : Pairwise (Function.onFun (AEDisjoint P)
      fun k ↦ {ω | ladderTime r (fun k ↦ X k ω) k = n ∧ X n ω ∈ B}) := fun i j hij ↦
    Disjoint.aedisjoint (Set.disjoint_left.2 fun ω hi hj ↦
      hij (eq_of_ladderTime_eq_coe r (fun k ↦ X k ω) hi.1 hj.1))
  rw [← measure_iUnion₀ hd fun k ↦ nullMeasurableSet_ladderTime_eq hX hr k n hB]
  have e1 : ⋃ k, {ω | ladderTime r (fun k ↦ X k ω) k = n ∧ X n ω ∈ B} =
      {ω | (∀ j < n, r (X j ω) (X n ω)) ∧ X n ω ∈ B} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_and_right]
    exact and_congr_left fun _ ↦ exists_ladderTime_eq_coe_iff_forall htrans hneg (fun k ↦ X k ω) n
  have e2 : {ω | n < ladderTime s (fun k ↦ X k ω) 1 ∧ X n ω ∈ B} =
      {ω | (∀ j, 0 < j → j ≤ n → r (X 0 ω) (X j ω)) ∧ X n ω ∈ B} := by
    ext ω
    simp only [Set.mem_ofPred_eq, lt_ladderTime_one_iff, hs]
  rw [e1, e2, measure_forall_rel_eq hX hr hr_add n hB]

/-- [kallenberg2021], formula (8), with its analogue for the second identity of Lemma 12.13: for
each time `n`, the probability that `n` is an ascending ladder time with `X n ∈ B` is the
probability that `n` comes before the first descending ladder time, with `X n ∈ B`. One of the two
kinds of ladder times is strict and the other is weak. The sum over `n ≥ 0` is Lemma 12.13. The sum
over `n ≥ 1` is the version of the lemma without the index `0` in any of the four sequences. -/
theorem tsum_measure_ladderTime_eq (hX : IsRandomWalk X P) (n : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    ∑' k, P {ω | strictAscTime X k ω = n ∧ X n ω ∈ B} = P {ω | n < weakDescTime X 1 ω ∧ X n ω ∈ B} ∧
      ∑' k, P {ω | weakAscTime X k ω = n ∧ X n ω ∈ B} =
        P {ω | n < strictDescTime X 1 ω ∧ X n ω ∈ B} :=
  ⟨tsum_measure_ladderTime_eq_aux (r := (· < ·)) (s := (· ≥ ·)) hX measurableSet_lt'
      (fun _ _ _ ↦ add_lt_add_iff_right _) (fun _ _ ↦ not_le) (fun _ _ _ ↦ lt_trans)
      (fun _ _ _ h h' ↦ (not_lt.1 h).trans_lt h') n hB,
    tsum_measure_ladderTime_eq_aux (r := (· ≤ ·)) (s := (· > ·)) hX measurableSet_le'
      (fun _ _ _ ↦ add_le_add_iff_right _) (fun _ _ ↦ not_lt) (fun _ _ _ ↦ le_trans)
      (fun _ _ _ h h' ↦ (not_le.1 h).le.trans h') n hB⟩

omit [IsProbabilityMeasure P] in
/-- The mean number of the events of a sequence that occur is the sum of their probabilities. -/
private theorem lintegral_encard_eq_tsum {s : ℕ → Set Ω} (hs : ∀ n, NullMeasurableSet (s n) P) :
    ∫⁻ ω, ({n : ℕ | ω ∈ s n}.encard : ℝ≥0∞) ∂P = ∑' n, P (s n) := by
  have e (ω : Ω) : ({n : ℕ | ω ∈ s n}.encard : ℝ≥0∞) = ∑' n, (s n).indicator (fun _ ↦ 1) ω := by
    rw [← ENNReal.tsum_set_one, tsum_subtype {n : ℕ | ω ∈ s n} fun _ ↦ (1 : ℝ≥0∞)]
    rfl
  simp_rw [e]
  rw [lintegral_tsum fun n ↦ aemeasurable_const.indicator₀ (hs n)]
  exact tsum_congr fun n ↦ lintegral_indicator_one₀ (hs n)

omit [IsProbabilityMeasure P] in
/-- Lemma 12.13 for a relation `r` and its negation `s`. -/
private theorem lintegral_ladderOccupation_eq_aux (hX : IsRandomWalk X P) {r s : ℝ → ℝ → Prop}
    (hr : MeasurableSet {p : ℝ × ℝ | r p.1 p.2}) (hs : MeasurableSet {p : ℝ × ℝ | s p.1 p.2})
    {B : Set ℝ} (hB : MeasurableSet B)
    (h : ∀ n : ℕ, ∑' k, P {ω | ladderTime r (fun k ↦ X k ω) k = n ∧ X n ω ∈ B} =
      P {ω | n < ladderTime s (fun k ↦ X k ω) 1 ∧ X n ω ∈ B}) :
    ∫⁻ ω, ladderOccupation r (fun k ↦ X k ω) B ∂P =
      ∫⁻ ω, occupationBefore (fun k ↦ X k ω) (ladderTime s (fun k ↦ X k ω) 1) B ∂P := by
  have hX' : AEMeasurable (fun ω k ↦ X k ω) P :=
    AEMeasurable.of_eval fun i ↦ aemeasurable_of_isRandomWalk hX i
  -- the events of the left side, cut along the value of the ladder time
  have e1 (k : ℕ) : {ω | ladderTime r (fun k ↦ X k ω) k < ⊤ ∧
      X (ladderTime r (fun k ↦ X k ω) k).toNat ω ∈ B} =
        ⋃ n : ℕ, {ω | ladderTime r (fun k ↦ X k ω) k = n ∧ X n ω ∈ B} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h1.ne
      rw [← hn, ENat.toNat_natCast] at h2
      exact ⟨n, hn.symm, h2⟩
    · rintro ⟨n, hn, h2⟩
      rw [hn, ENat.toNat_natCast]
      exact ⟨ENat.natCast_lt_top n, h2⟩
  have hn1 (k n : ℕ) := nullMeasurableSet_ladderTime_eq hX hr k n hB
  have hn2 (n : ℕ) : NullMeasurableSet {ω | n < ladderTime s (fun k ↦ X k ω) 1 ∧ X n ω ∈ B} P := by
    have hm : MeasurableSet {x : ℕ → ℝ | n < ladderTime s x 1 ∧ x n ∈ B} := by
      have e : {x : ℕ → ℝ | n < ladderTime s x 1 ∧ x n ∈ B} =
          (⋂ (k : ℕ) (_ : k ≤ n), {x : ℕ → ℝ | ladderTime s x 1 = k}ᶜ) ∩ (fun x ↦ x n) ⁻¹' B := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_preimage]
        refine and_congr_left fun _ ↦ ⟨fun h k hk hx ↦ ?_, fun h ↦ not_le.1 fun hx ↦ ?_⟩
        · rw [hx, Nat.cast_lt] at h
          omega
        · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hx)
          rw [← hk, Nat.cast_le] at hx
          exact h k hx hk.symm
      rw [e]
      exact (MeasurableSet.iInter fun k ↦ .iInter fun _ ↦
        (measurableSet_setOf_ladderTime_eq hs 1 k).compl).inter (measurable_pi_apply n hB)
    exact hX'.nullMeasurableSet_preimage hm
  calc ∫⁻ ω, ladderOccupation r (fun k ↦ X k ω) B ∂P
      = ∑' k, P {ω | ladderTime r (fun k ↦ X k ω) k < ⊤ ∧
          X (ladderTime r (fun k ↦ X k ω) k).toNat ω ∈ B} := by
        rw [← lintegral_encard_eq_tsum fun k ↦ (e1 k) ▸ .iUnion (hn1 k)]
        exact lintegral_congr fun ω ↦ (occupation_apply r (fun k ↦ X k ω) 0 hB).1
    _ = ∑' k, ∑' n : ℕ, P {ω | ladderTime r (fun k ↦ X k ω) k = n ∧ X n ω ∈ B} := by
        refine tsum_congr fun k ↦ ?_
        rw [e1, measure_iUnion₀ (fun i j hij ↦ Disjoint.aedisjoint (Set.disjoint_left.2 ?_)) (hn1 k)]
        exact fun ω hi hj ↦ hij (Nat.cast_injective (R := ℕ∞) (hi.1.symm.trans hj.1))
    _ = ∑' n : ℕ, P {ω | n < ladderTime s (fun k ↦ X k ω) 1 ∧ X n ω ∈ B} := by
        rw [ENNReal.tsum_comm]
        exact tsum_congr h
    _ = ∫⁻ ω, occupationBefore (fun k ↦ X k ω) (ladderTime s (fun k ↦ X k ω) 1) B ∂P := by
        rw [← lintegral_encard_eq_tsum hn2]
        exact lintegral_congr fun ω ↦ (occupation_apply s (fun k ↦ X k ω) _ hB).2.symm

/-- [kallenberg2021], Lemma 12.13 (duality): let `η`, `η'` be the occupation measures of the strict
and of the weak ascending ladder heights of a real random walk, and `ζ`, `ζ'` those of the walk
before its first strict and before its first weak descending ladder time. Then `E η = E ζ'` and
`E η' = E ζ`, as measures on `ℝ`: the two sides agree on every Borel set `B`, and both may be
infinite. All four sequences include the index `0`. -/
theorem lintegral_ladderOccupation_eq (hX : IsRandomWalk X P) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ ω, ladderOccupation (· < ·) (fun k ↦ X k ω) B ∂P =
        ∫⁻ ω, occupationBefore (fun k ↦ X k ω) (weakDescTime X 1 ω) B ∂P ∧
      ∫⁻ ω, ladderOccupation (· ≤ ·) (fun k ↦ X k ω) B ∂P =
        ∫⁻ ω, occupationBefore (fun k ↦ X k ω) (strictDescTime X 1 ω) B ∂P :=
  ⟨lintegral_ladderOccupation_eq_aux (r := (· < ·)) (s := (· ≥ ·)) hX measurableSet_lt'
      (measurableSet_le measurable_snd measurable_fst) hB fun n ↦ (tsum_measure_ladderTime_eq hX n hB).1,
    lintegral_ladderOccupation_eq_aux (r := (· ≤ ·)) (s := (· > ·)) hX measurableSet_le'
      (measurableSet_lt measurable_snd measurable_fst) hB fun n ↦ (tsum_measure_ladderTime_eq hX n hB).2⟩

end Duality

end Kallenberg.Internal.RandomWalk
