/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticIntegrators.PredictableGridSet
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Order.Interval.Set.Nat

/-! # Allocation of the labelled cells of a grid to reserved blocks

The cells of a grid carry labels `l : Fin p`: the cell `j` has the label `l` on the event `a l j`,
known at its left end point. A block of `q l` consecutive places is reserved for each label. The
first `q l` cells of the label `l` go to its block, and all the other cells go, in their order, to
the places after the blocks. The place of a cell is known at its left end point, so this allocation
preserves the law of the increments of an exchangeable process, by
`identDistrib_allocationPlace_block`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticIntegrators

open Classical

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

private local instance optionFinMeasurableSpace (p : ℕ) : MeasurableSpace (Option (Fin p)) := ⊤

/-- The first place of the block reserved for a label. -/
noncomputable def quotaStart {p : ℕ} (q : Fin p → ℕ) (l : Fin p) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ i < l), q i

/-- The total number of reserved places. -/
noncomputable def quotaTotal {p : ℕ} (q : Fin p → ℕ) : ℕ := ∑ l, q l

/-- The number of earlier cells carrying the same label. -/
noncomputable def labelRank {N p : ℕ} (label : Fin N → Option (Fin p))
    (l : Fin p) (j : Fin N) : ℕ := countBefore (fun i ↦ label i = some l) j

/-- A cell whose label still has a free reserved place. -/
noncomputable def reservedCell {N p : ℕ} (label : Fin N → Option (Fin p))
    (q : Fin p → ℕ) (j : Fin N) : Prop :=
  ∃ l, label j = some l ∧ labelRank label l j < q l

/-- The natural-valued preferred place of a cell. -/
noncomputable def allocationValue {N p : ℕ} (label : Fin N → Option (Fin p))
    (q : Fin p → ℕ) (j : Fin N) : ℕ :=
  match label j with
  | some l => if labelRank label l j < q l then quotaStart q l + labelRank label l j
    else quotaTotal q + countBefore (fun i ↦ ¬ reservedCell label q i) j
  | none => quotaTotal q + countBefore (fun i ↦ ¬ reservedCell label q i) j

private lemma allocationValue_of_some_lt {N p : ℕ} {label : Fin N → Option (Fin p)}
    {q : Fin p → ℕ} {j : Fin N} {l : Fin p} (hjl : label j = some l)
    (hq : labelRank label l j < q l) :
    allocationValue label q j = quotaStart q l + labelRank label l j := by
  simp [allocationValue, hjl, hq]

private lemma allocationValue_of_some_not_lt {N p : ℕ} {label : Fin N → Option (Fin p)}
    {q : Fin p → ℕ} {j : Fin N} {l : Fin p} (hjl : label j = some l)
    (hq : ¬ labelRank label l j < q l) :
    allocationValue label q j = quotaTotal q + countBefore (fun i ↦ ¬ reservedCell label q i) j := by
  simp [allocationValue, hjl, hq]

private lemma allocationValue_of_none {N p : ℕ} {label : Fin N → Option (Fin p)}
    {q : Fin p → ℕ} {j : Fin N} (hjl : label j = none) :
    allocationValue label q j = quotaTotal q + countBefore (fun i ↦ ¬ reservedCell label q i) j := by
  simp [allocationValue, hjl]

private lemma reservedCell_iff {N p : ℕ} {label : Fin N → Option (Fin p)}
    {q : Fin p → ℕ} {j : Fin N} {l : Fin p} (hjl : label j = some l) :
    reservedCell label q j ↔ labelRank label l j < q l := by
  constructor
  · rintro ⟨k, hjk, hk⟩
    have hkl : k = l := Option.some.inj (hjk.symm.trans hjl)
    simpa [hkl] using hk
  · exact fun h ↦ ⟨l, hjl, h⟩

private lemma quotaStart_add_quota_le_total {p : ℕ} (q : Fin p → ℕ) (l : Fin p) :
    quotaStart q l + q l ≤ quotaTotal q := by
  classical
  let s := Finset.univ.filter (fun i : Fin p ↦ i < l)
  have hdisj : Disjoint s {l} := by simp [s]
  have hsub : s ∪ {l} ⊆ Finset.univ := Finset.subset_univ _
  calc
    quotaStart q l + q l = ∑ i ∈ s ∪ {l}, q i := by simp [quotaStart, s, Nat.add_comm]
    _ ≤ ∑ i ∈ Finset.univ, q i := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
    _ = quotaTotal q := rfl

private lemma quotaStart_add_quota_le_quotaStart_of_lt {p : ℕ} (q : Fin p → ℕ)
    {l k : Fin p} (hlk : l < k) : quotaStart q l + q l ≤ quotaStart q k := by
  classical
  let s := Finset.univ.filter (fun i : Fin p ↦ i < l)
  let t := Finset.univ.filter (fun i : Fin p ↦ i < k)
  have hdisj : Disjoint s {l} := by simp [s]
  have hsub : s ∪ {l} ⊆ t := by
    intro i hi
    simp only [Finset.mem_union, Finset.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.trans hlk⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hlk⟩
  calc
    quotaStart q l + q l = ∑ i ∈ s ∪ {l}, q i := by simp [quotaStart, s, Nat.add_comm]
    _ ≤ ∑ i ∈ t, q i := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
    _ = quotaStart q k := rfl

private lemma allocationValue_reserved_lt {N p : ℕ} {label : Fin N → Option (Fin p)}
    {q : Fin p → ℕ} {j : Fin N} (hj : reservedCell label q j) :
    allocationValue label q j < quotaTotal q := by
  obtain ⟨l, hjl, hq⟩ := hj
  rw [allocationValue_of_some_lt hjl hq]
  exact (Nat.add_lt_add_left hq _).trans_le (quotaStart_add_quota_le_total q l)

private lemma quotaTotal_le_allocationValue_of_not_reserved {N p : ℕ}
    {label : Fin N → Option (Fin p)} {q : Fin p → ℕ} {j : Fin N}
    (hj : ¬ reservedCell label q j) : quotaTotal q ≤ allocationValue label q j := by
  cases hjl : label j with
  | none => simp [allocationValue_of_none hjl]
  | some l =>
      have hq : ¬ labelRank label l j < q l := fun h ↦ hj ((reservedCell_iff hjl).2 h)
      simp [allocationValue_of_some_not_lt hjl hq]

private lemma allocationValue_injective {N p : ℕ} {label : Fin N → Option (Fin p)}
    {q : Fin p → ℕ} : Function.Injective (allocationValue label q) := by
  have key : ∀ i j : Fin N, i < j → allocationValue label q i ≠ allocationValue label q j := by
    intro i j hlt hij
    by_cases hi : reservedCell label q i <;> by_cases hj : reservedCell label q j
    · obtain ⟨l, hil, hiq⟩ := hi
      obtain ⟨k, hjk, hjq⟩ := hj
      rw [allocationValue_of_some_lt hil hiq, allocationValue_of_some_lt hjk hjq] at hij
      have hlk : l = k := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlk | hkl
        · have hb := quotaStart_add_quota_le_quotaStart_of_lt q hlk
          omega
        · have hb := quotaStart_add_quota_le_quotaStart_of_lt q hkl
          omega
      subst k
      have hr := countBefore_lt_of_lt (a := fun u ↦ label u = some l) hlt hil
      exact hr.ne (Nat.add_left_cancel hij)
    · exact (not_lt_of_ge (quotaTotal_le_allocationValue_of_not_reserved hj))
        (hij ▸ allocationValue_reserved_lt hi)
    · exact (not_lt_of_ge (quotaTotal_le_allocationValue_of_not_reserved hi))
        (hij.symm ▸ allocationValue_reserved_lt hj)
    · cases hil : label i with
      | none =>
          rw [allocationValue_of_none hil] at hij
          have hr := countBefore_lt_of_lt (a := fun u ↦ ¬ reservedCell label q u) hlt hi
          cases hjl : label j with
          | none =>
              rw [allocationValue_of_none hjl] at hij
              exact hr.ne (Nat.add_left_cancel hij)
          | some l =>
              have hq : ¬ labelRank label l j < q l := fun h ↦ hj ((reservedCell_iff hjl).2 h)
              rw [allocationValue_of_some_not_lt hjl hq] at hij
              exact hr.ne (Nat.add_left_cancel hij)
      | some l =>
          have hq : ¬ labelRank label l i < q l := fun h ↦ hi ((reservedCell_iff hil).2 h)
          rw [allocationValue_of_some_not_lt hil hq] at hij
          have hr := countBefore_lt_of_lt (a := fun u ↦ ¬ reservedCell label q u) hlt hi
          cases hjl : label j with
          | none =>
              rw [allocationValue_of_none hjl] at hij
              exact hr.ne (Nat.add_left_cancel hij)
          | some k =>
              have hq' : ¬ labelRank label k j < q k := fun h ↦ hj ((reservedCell_iff hjl).2 h)
              rw [allocationValue_of_some_not_lt hjl hq'] at hij
              exact hr.ne (Nat.add_left_cancel hij)
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact (key i j hlt hij).elim
  · exact heq
  · exact (key j i hgt hij.symm).elim

/-- Every label has enough cells to fill its reserved block. -/
noncomputable def EnoughCells {N p : ℕ} (label : Fin N → Option (Fin p))
    (q : Fin p → ℕ) : Prop := ∀ l, q l ≤ {j | label j = some l}.ncard

/-- Cells of one label assigned to its reserved block. -/
private noncomputable def reservedLabelCell {N p : ℕ} (label : Fin N → Option (Fin p))
    (q : Fin p → ℕ) (l : Fin p) : Set (Fin N) :=
  {j | label j = some l ∧ labelRank label l j < q l}

private lemma ncard_reservedLabelCell {N p : ℕ} {label : Fin N → Option (Fin p)}
    {q : Fin p → ℕ} (hΓ : EnoughCells label q) (l : Fin p) :
    (reservedLabelCell label q l).ncard = q l := by
  classical
  let a : Fin N → Prop := fun j ↦ label j = some l
  let f : Fin N → ℕ := fun j ↦ (selectPlace a j : ℕ)
  have hqN : q l ≤ N := (hΓ l).trans ((Set.ncard_le_card _).trans_eq (Nat.card_fin N))
  have hbij : Set.BijOn f (reservedLabelCell label q l) (Set.Ico 0 (q l)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      have hja : a j := hj.1
      rw [Set.mem_Ico]
      exact ⟨Nat.zero_le _, by simpa [f, val_selectPlace_of_pos hja, labelRank] using hj.2⟩
    · intro i hi j hj hij
      apply injective_selectPlace a
      apply Fin.ext
      exact hij
    · intro r hr
      have hrN : r < N := hr.2.trans_le hqN
      obtain ⟨j, hj⟩ := Finite.surjective_of_injective (injective_selectPlace a)
        (⟨r, hrN⟩ : Fin N)
      have hjval : f j = r := congrArg Fin.val hj
      have hjr : (selectPlace a j : ℕ) < {i | a i}.ncard := by
        change f j < {i | a i}.ncard
        rw [hjval]
        exact hr.2.trans_le (hΓ l)
      have hja : a j := (selectPlace_lt_ncard_iff a j).1 hjr
      refine ⟨j, ⟨hja, ?_⟩, hjval⟩
      rw [labelRank, ← val_selectPlace_of_pos hja]
      exact hjval.trans_lt hr.2
  have hcard := hbij.ncard_eq
  simpa using hcard

private lemma iUnion_reservedLabelCell {N p : ℕ} (label : Fin N → Option (Fin p))
    (q : Fin p → ℕ) : (⋃ l, reservedLabelCell label q l) = {j | reservedCell label q j} := by
  ext j
  simp only [Set.mem_iUnion, reservedLabelCell, Set.mem_ofPred_eq, reservedCell]

private lemma ncard_reservedCell {N p : ℕ} {label : Fin N → Option (Fin p)}
    {q : Fin p → ℕ} (hΓ : EnoughCells label q) :
    {j | reservedCell label q j}.ncard = quotaTotal q := by
  classical
  rw [← iUnion_reservedLabelCell, Set.ncard_iUnion_of_finite]
  · simp only [ncard_reservedLabelCell hΓ, quotaTotal]
    exact finsum_eq_sum_of_fintype (fun l : Fin p ↦ q l)
  · exact fun _ ↦ Set.toFinite _
  · intro l k hlk
    change Disjoint (reservedLabelCell label q l) (reservedLabelCell label q k)
    rw [Set.disjoint_left]
    intro j hj hk
    exact hlk (Option.some.inj (hj.1.symm.trans hk.1))

private lemma allocationValue_lt_of_enoughCells {N p : ℕ} {label : Fin N → Option (Fin p)}
    {q : Fin p → ℕ} (hΓ : EnoughCells label q) (hN : quotaTotal q ≤ N) (j : Fin N) :
    allocationValue label q j < N := by
  by_cases hj : reservedCell label q j
  · exact (allocationValue_reserved_lt hj).trans_le hN
  · have hnon : allocationValue label q j =
        quotaTotal q + countBefore (fun i ↦ ¬ reservedCell label q i) j := by
      cases hjl : label j with
      | none => exact allocationValue_of_none hjl
      | some l =>
          have hq : ¬ labelRank label l j < q l := fun h ↦ hj ((reservedCell_iff hjl).2 h)
          exact allocationValue_of_some_not_lt hjl hq
    rw [hnon]
    have hrank := countBefore_lt_ncard (a := fun i ↦ ¬ reservedCell label q i) hj
    have hcard := Set.ncard_add_ncard_compl {i | reservedCell label q i}
    rw [ncard_reservedCell hΓ, Set.compl_ofPred, Nat.card_fin] at hcard
    omega

/-- The preferred place, clamped only outside the enough-cells event. -/
noncomputable def allocationPlace {N p : ℕ} (hN : 0 < N)
    (label : Fin N → Option (Fin p)) (q : Fin p → ℕ) (j : Fin N) : Fin N :=
  ⟨min (allocationValue label q j) (N - 1), by omega⟩

private lemma val_allocationPlace_of_enoughCells {N p : ℕ} (hN : 0 < N)
    {label : Fin N → Option (Fin p)} {q : Fin p → ℕ} (hΓ : EnoughCells label q)
    (hqN : quotaTotal q ≤ N) (j : Fin N) :
    (allocationPlace hN label q j : ℕ) = allocationValue label q j := by
  change min (allocationValue label q j) (N - 1) = allocationValue label q j
  rw [min_eq_left (by have := allocationValue_lt_of_enoughCells hΓ hqN j; omega)]

private lemma injective_allocationPlace {N p : ℕ} (hN : 0 < N)
    {label : Fin N → Option (Fin p)} {q : Fin p → ℕ} (hΓ : EnoughCells label q)
    (hqN : quotaTotal q ≤ N) : Function.Injective (allocationPlace hN label q) := by
  intro i j hij
  apply allocationValue_injective
  rw [← val_allocationPlace_of_enoughCells hN hΓ hqN i,
    ← val_allocationPlace_of_enoughCells hN hΓ hqN j]
  exact congrArg Fin.val hij

private lemma fillPerm_allocationPlace {N p : ℕ} (hN : 0 < N)
    {label : Fin N → Option (Fin p)} {q : Fin p → ℕ} (hΓ : EnoughCells label q)
    (hqN : quotaTotal q ≤ N) (j : Fin N) :
    fillPerm (allocationPlace hN label q) j = allocationPlace hN label q j :=
  fillPerm_apply_of_injective (injective_allocationPlace hN hΓ hqN) j

private lemma allocationValue_mem_block_iff {N p : ℕ} {label : Fin N → Option (Fin p)}
    {q : Fin p → ℕ} {j : Fin N} {l : Fin p} :
    (quotaStart q l ≤ allocationValue label q j ∧
      allocationValue label q j < quotaStart q l + q l) ↔ reservedLabelCell label q l j := by
  constructor
  · intro hj
    by_cases hres : reservedCell label q j
    · obtain ⟨k, hjk, hkq⟩ := hres
      rw [allocationValue_of_some_lt hjk hkq] at hj
      have hkl : k = l := by
        rcases lt_trichotomy k l with hkl | hkl | hkl
        · have hb := quotaStart_add_quota_le_quotaStart_of_lt q hkl
          omega
        · exact hkl
        · have hb := quotaStart_add_quota_le_quotaStart_of_lt q hkl
          omega
      subst k
      exact ⟨hjk, hkq⟩
    · have hb := quotaTotal_le_allocationValue_of_not_reserved hres
      have htot := quotaStart_add_quota_le_total q l
      omega
  · rintro ⟨hjl, hq⟩
    rw [allocationValue_of_some_lt hjl hq]
    omega

open Classical in
private lemma sum_fillPerm_allocationPlace_block {N p : ℕ} (hN : 0 < N)
    {label : Fin N → Option (Fin p)} {q : Fin p → ℕ} (hΓ : EnoughCells label q)
    (hqN : quotaTotal q ≤ N) {E : Type*} [AddCommMonoid E] (x : Fin N → E) (l : Fin p) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ quotaStart q l ≤ (k : ℕ) ∧
        (k : ℕ) < quotaStart q l + q l), x ((fillPerm (allocationPlace hN label q)).symm k)) =
      ∑ j, if j ∈ reservedLabelCell label q l then x j else 0 := by
  classical
  rw [Finset.sum_filter, ← Equiv.sum_comp (fillPerm (allocationPlace hN label q))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Equiv.symm_apply_apply, fillPerm_allocationPlace hN hΓ hqN,
    val_allocationPlace_of_enoughCells hN hΓ hqN]
  exact if_congr allocationValue_mem_block_iff rfl rfl

/-- The unique label carried by a cell of a disjoint family, if any. -/
noncomputable def cellLabel {N p : ℕ} (a : Fin p → Fin N → Set Ω)
    (ω : Ω) (j : Fin N) : Option (Fin p) :=
  if h : ∃ l, ω ∈ a l j then some (Classical.choose h) else none

/-- For a disjoint family, the label of the cell `j` is `l` exactly on the event `a l j`. -/
theorem cellLabel_eq_some_iff {N p : ℕ} {a : Fin p → Fin N → Set Ω}
    (hAdisj : Pairwise fun l k ↦ ∀ j, Disjoint (a l j) (a k j)) {ω : Ω} {j : Fin N} {l : Fin p} :
    cellLabel a ω j = some l ↔ ω ∈ a l j := by
  classical
  constructor
  · intro h
    by_cases hex : ∃ k, ω ∈ a k j
    · rw [cellLabel, dite_eq_left hex] at h
      have heq : Classical.choose hex = l := Option.some.inj h
      rw [← heq]
      exact Classical.choose_spec hex
    · rw [cellLabel, dite_eq_right hex] at h
      contradiction
  · intro hl
    have hex : ∃ k, ω ∈ a k j := ⟨l, hl⟩
    rw [cellLabel, dite_eq_left hex]
    have heq : Classical.choose hex = l := by
      by_contra hne
      exact Set.disjoint_left.1 (hAdisj hne j) (Classical.choose_spec hex) hl
    rw [heq]

private lemma cellLabel_eq_none_iff {N p : ℕ} {a : Fin p → Fin N → Set Ω}
    {ω : Ω} {j : Fin N} : cellLabel a ω j = none ↔ ∀ l, ω ∉ a l j := by
  classical
  by_cases hex : ∃ l, ω ∈ a l j
  · rw [cellLabel, dite_eq_left hex]
    obtain ⟨l, hl⟩ := hex
    simp only [reduceCtorEq, false_iff]
    exact fun h ↦ h l hl
  · rw [cellLabel, dite_eq_right hex]
    simp only [true_iff]
    exact fun l hl ↦ hex ⟨l, hl⟩

private lemma measurable_cellLabel {N p : ℕ} {𝓕 : Filtration ℝ≥0 m} {T : ℝ≥0}
    {a : Fin p → Fin N → Set Ω} (ha : ∀ l (j : Fin N), MeasurableSet[𝓕 (gridTime T N j)] (a l j))
    (hAdisj : Pairwise fun l k ↦ ∀ j, Disjoint (a l j) (a k j)) (j : Fin N) :
    Measurable[𝓕 (gridTime T N j)] (fun ω ↦ cellLabel a ω j) := by
  refine @measurable_to_countable' (Option (Fin p)) Ω (optionFinMeasurableSpace p) _
    (𝓕 (gridTime T N j)) (fun ω ↦ cellLabel a ω j) ?_
  intro x
  cases x with
  | none =>
      have hset : (fun ω ↦ cellLabel a ω j) ⁻¹' {none} = (⋃ l, a l j)ᶜ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, cellLabel_eq_none_iff,
          Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      rw [hset]
      exact MeasurableSet.compl (MeasurableSet.iUnion fun l ↦ ha l j)
  | some l =>
      have hset : (fun ω ↦ cellLabel a ω j) ⁻¹' {some l} = a l j := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, cellLabel_eq_some_iff hAdisj]
      rw [hset]
      exact ha l j

private lemma allocationValue_congr {N p : ℕ} {label label' : Fin N → Option (Fin p)}
    {q : Fin p → ℕ} {j : Fin N} (h : ∀ i ≤ j, label i = label' i) :
    allocationValue label q j = allocationValue label' q j := by
  have hr (i : Fin N) (hi : i ≤ j) (l : Fin p) :
      labelRank label l i = labelRank label' l i := by
    apply countBefore_congr
    intro k hk
    rw [h k (hk.le.trans hi)]
  have hres (i : Fin N) (hi : i ≤ j) : reservedCell label q i ↔ reservedCell label' q i := by
    unfold reservedCell
    apply exists_congr
    intro l
    rw [h i hi, hr i hi]
  have hc : countBefore (fun i ↦ ¬ reservedCell label q i) j =
      countBefore (fun i ↦ ¬ reservedCell label' q i) j := by
    apply countBefore_congr
    intro i hi
    exact not_congr (hres i hi.le)
  cases hjl : label j with
  | none =>
      have hjl' : label' j = none := by rw [← h j le_rfl, hjl]
      rw [allocationValue_of_none hjl, allocationValue_of_none hjl', hc]
  | some l =>
      have hjl' : label' j = some l := by rw [← h j le_rfl, hjl]
      by_cases hq : labelRank label l j < q l
      · have hq' : labelRank label' l j < q l := by rwa [← hr j le_rfl]
        rw [allocationValue_of_some_lt hjl hq, allocationValue_of_some_lt hjl' hq', hr j le_rfl]
      · have hq' : ¬ labelRank label' l j < q l := by rwa [← hr j le_rfl]
        rw [allocationValue_of_some_not_lt hjl hq, allocationValue_of_some_not_lt hjl' hq', hc]

private lemma allocationPlace_congr {N p : ℕ} (hN : 0 < N)
    {label label' : Fin N → Option (Fin p)} {q : Fin p → ℕ} {j : Fin N}
    (h : ∀ i ≤ j, label i = label' i) :
    allocationPlace hN label q j = allocationPlace hN label' q j := by
  apply Fin.ext
  change min (allocationValue label q j) (N - 1) = min (allocationValue label' q j) (N - 1)
  rw [allocationValue_congr h]

private lemma measurable_allocationPlace {N p : ℕ} (hN : 0 < N) {𝓕 : Filtration ℝ≥0 m}
    {T : ℝ≥0} {a : Fin p → Fin N → Set Ω}
    (ha : ∀ l (j : Fin N), MeasurableSet[𝓕 (gridTime T N j)] (a l j))
    (hAdisj : Pairwise fun l k ↦ ∀ j, Disjoint (a l j) (a k j)) (q : Fin p → ℕ) (j : Fin N) :
    Measurable[𝓕 (gridTime T N j)] (fun ω ↦ allocationPlace hN (cellLabel a ω) q j) := by
  let g (u : {i : Fin N // i ≤ j} → Option (Fin p)) : Fin N :=
    allocationPlace hN (fun i ↦ if h : i ≤ j then u ⟨i, h⟩ else none) q j
  have heq : (fun ω ↦ allocationPlace hN (cellLabel a ω) q j) =
      g ∘ (fun ω (i : {i : Fin N // i ≤ j}) ↦ cellLabel a ω i) := by
    funext ω
    apply allocationPlace_congr
    intro i hi
    simp [hi]
  rw [heq]
  exact @Measurable.comp _ _ _ (𝓕 (gridTime T N j)) _ _ _ _ (measurable_of_countable g)
    ((@measurable_pi_iff _ _ _ (𝓕 (gridTime T N j)) _ _).2 fun i ↦
      (measurable_cellLabel ha hAdisj i).mono
        (𝓕.mono (monotone_gridTime T N i.2)) le_rfl)

/-- If the cells are allocated according to their labels, the sums of the increments over the
reserved blocks have the joint law of the increments of the process over these blocks. -/
theorem identDistrib_allocationPlace_block {N p : ℕ} (hN : 0 < N)
    {𝓕 : Filtration ℝ≥0 m} [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    {X : ℝ≥0 → Ω → E} {T : ℝ≥0} (hX : IsFiltrationExchangeableUpTo 𝓕 X T P)
    {a : Fin p → Fin N → Set Ω}
    (ha : ∀ l (j : Fin N), MeasurableSet[𝓕 (gridTime T N j)] (a l j))
    (hAdisj : Pairwise fun l k ↦ ∀ j, Disjoint (a l j) (a k j)) (q : Fin p → ℕ)
    (hqN : quotaTotal q ≤ N) :
    IdentDistrib
      (fun ω l ↦ ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ quotaStart q l ≤ (k : ℕ) ∧
        (k : ℕ) < quotaStart q l + q l),
        gridIncrement X T N ((fillPerm (allocationPlace hN (cellLabel a ω) q)).symm k) ω)
      (fun ω l ↦ X (gridTime T N (quotaStart q l + q l)) ω -
        X (gridTime T N (quotaStart q l)) ω) P P := by
  let Φ : (Fin N → E) → (Fin p → E) := fun x l ↦
    ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ quotaStart q l ≤ (k : ℕ) ∧
      (k : ℕ) < quotaStart q l + q l), x k
  have hΦ : Measurable Φ := by
    rw [measurable_pi_iff]
    intro l
    exact Finset.measurable_sum _ (fun k _ ↦ measurable_pi_apply k)
  have hp : ∀ j : Fin N, Measurable[𝓕 (gridTime T N j)]
      (fun ω ↦ allocationPlace hN (cellLabel a ω) q j) := fun j ↦
    measurable_allocationPlace hN ha hAdisj q j
  have hlaw := (identDistrib_gridIncrement_fillPerm_symm hX hp).comp hΦ
  have htarget : (fun ω l ↦ ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦
      quotaStart q l ≤ (k : ℕ) ∧ (k : ℕ) < quotaStart q l + q l), gridIncrement X T N k ω) =
      (fun ω l ↦ X (gridTime T N (quotaStart q l + q l)) ω -
        X (gridTime T N (quotaStart q l)) ω) := by
    funext ω l
    exact sum_gridIncrement_Ico X T (by omega)
      ((quotaStart_add_quota_le_total q l).trans hqN) ω
  change IdentDistrib (fun ω ↦ Φ (fun k ↦
    gridIncrement X T N ((fillPerm (allocationPlace hN (cellLabel a ω) q)).symm k) ω))
    (fun ω ↦ Φ (fun k ↦ gridIncrement X T N k ω)) P P at hlaw
  change IdentDistrib _ (fun ω l ↦ X (gridTime T N (quotaStart q l + q l)) ω -
    X (gridTime T N (quotaStart q l)) ω) P P
  rw [← htarget]
  exact hlaw

private lemma reservedCell_iff_allocationValue_lt {N p : ℕ} {label : Fin N → Option (Fin p)}
    {q : Fin p → ℕ} {j : Fin N} :
    reservedCell label q j ↔ allocationValue label q j < quotaTotal q := by
  constructor
  · exact allocationValue_reserved_lt
  · intro h
    by_contra hr
    exact (not_lt_of_ge (quotaTotal_le_allocationValue_of_not_reserved hr)) h

private lemma measurable_allocationValue {N p : ℕ} {𝓕 : Filtration ℝ≥0 m}
    {T : ℝ≥0} {a : Fin p → Fin N → Set Ω}
    (ha : ∀ l (j : Fin N), MeasurableSet[𝓕 (gridTime T N j)] (a l j))
    (hAdisj : Pairwise fun l k ↦ ∀ j, Disjoint (a l j) (a k j)) (q : Fin p → ℕ) (j : Fin N) :
    Measurable[𝓕 (gridTime T N j)] (fun ω ↦ allocationValue (cellLabel a ω) q j) := by
  let g (u : {i : Fin N // i ≤ j} → Option (Fin p)) : ℕ :=
    allocationValue (fun i ↦ if h : i ≤ j then u ⟨i, h⟩ else none) q j
  have heq : (fun ω ↦ allocationValue (cellLabel a ω) q j) =
      g ∘ (fun ω (i : {i : Fin N // i ≤ j}) ↦ cellLabel a ω i) := by
    funext ω
    change allocationValue (cellLabel a ω) q j =
      allocationValue (fun i ↦ if h : i ≤ j then cellLabel a ω i else none) q j
    apply allocationValue_congr
    intro i hi
    simp [hi]
  rw [heq]
  exact @Measurable.comp _ _ _ (𝓕 (gridTime T N j)) _ _ _ _ (measurable_of_countable g)
    ((@measurable_pi_iff _ _ _ (𝓕 (gridTime T N j)) _ _).2 fun i ↦
      (measurable_cellLabel ha hAdisj i).mono
        (𝓕.mono (monotone_gridTime T N i.2)) le_rfl)

/-- Cells of one label that do not fit in its reserved block. -/
noncomputable def overflowSet {N p : ℕ} (a : Fin p → Fin N → Set Ω)
    (q : Fin p → ℕ) (l : Fin p) (j : Fin N) : Set Ω :=
  a l j \ {ω | reservedCell (cellLabel a ω) q j}

/-- The event that the cell `j` has the label `l` and does not fit in the reserved block is known at
the left end point of the cell. -/
theorem measurable_overflowSet {N p : ℕ} {𝓕 : Filtration ℝ≥0 m} {T : ℝ≥0}
    {a : Fin p → Fin N → Set Ω}
    (ha : ∀ l (j : Fin N), MeasurableSet[𝓕 (gridTime T N j)] (a l j))
    (hAdisj : Pairwise fun l k ↦ ∀ j, Disjoint (a l j) (a k j)) (q : Fin p → ℕ)
    (l : Fin p) (j : Fin N) :
    MeasurableSet[𝓕 (gridTime T N j)] (overflowSet a q l j) := by
  apply MeasurableSet.diff (ha l j)
  have hm := (measurable_allocationValue ha hAdisj q j) (measurableSet_Iio (a := quotaTotal q))
  convert hm using 1
  ext ω
  exact reservedCell_iff_allocationValue_lt

/-- If every label has enough cells, the integral over the cells of the label `l` is the sum over
its reserved block plus the sum over the cells which do not fit in this block. -/
theorem gridIntegral_eq_block_add_overflow {N p : ℕ} (hN : 0 < N)
    {label : Fin N → Option (Fin p)} {q : Fin p → ℕ} (hΓ : EnoughCells label q)
    (hqN : quotaTotal q ≤ N) {E : Type*} [AddCommGroup E]
    {a : Fin p → Fin N → Set Ω} (hAdisj : Pairwise fun l k ↦ ∀ j, Disjoint (a l j) (a k j))
    (ω : Ω) (hlabel : label = cellLabel a ω) (X : ℝ≥0 → Ω → E) (T : ℝ≥0) (l : Fin p) :
    gridIntegral X T N (a l) T ω =
      (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ quotaStart q l ≤ (k : ℕ) ∧
        (k : ℕ) < quotaStart q l + q l),
        gridIncrement X T N ((fillPerm (allocationPlace hN label q)).symm k) ω) +
      ∑ j, (overflowSet a q l j).indicator (gridIncrement X T N j) ω := by
  classical
  rw [gridIntegral_self, sum_fillPerm_allocationPlace_block hN hΓ hqN
    (fun k ↦ gridIncrement X T N k ω) l, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  subst label
  by_cases hja : ω ∈ a l j
  · have hjl : cellLabel a ω j = some l := (cellLabel_eq_some_iff hAdisj).2 hja
    by_cases hr : reservedCell (cellLabel a ω) q j
    · have hrank : labelRank (cellLabel a ω) l j < q l := (reservedCell_iff hjl).1 hr
      simp [reservedLabelCell, hjl, hrank, overflowSet, hja, hr]
    · have hrank : ¬ labelRank (cellLabel a ω) l j < q l := fun h ↦ hr ((reservedCell_iff hjl).2 h)
      simp [reservedLabelCell, hjl, hrank, overflowSet, hja, hr]
  · have hjl : cellLabel a ω j ≠ some l := fun h ↦ hja ((cellLabel_eq_some_iff hAdisj).1 h)
    simp [reservedLabelCell, hjl, overflowSet, hja]

/-- If every label has enough cells, the cells of the label `l` are the `q l` cells of its reserved
block and the cells which do not fit in it. -/
theorem ncard_overflowSet_add_quota {N p : ℕ} {a : Fin p → Fin N → Set Ω}
    (hAdisj : Pairwise fun l k ↦ ∀ j, Disjoint (a l j) (a k j)) {q : Fin p → ℕ}
    {ω : Ω} (hΓ : EnoughCells (cellLabel a ω) q) (l : Fin p) :
    {j | ω ∈ overflowSet a q l j}.ncard + q l = {j | cellLabel a ω j = some l}.ncard := by
  classical
  let O := {j | ω ∈ overflowSet a q l j}
  let R := reservedLabelCell (cellLabel a ω) q l
  have hdisj : Disjoint O R := by
    rw [Set.disjoint_left]
    intro j hjO hjR
    exact hjO.2 ⟨l, hjR.1, hjR.2⟩
  have hunion : O ∪ R = {j | cellLabel a ω j = some l} := by
    ext j
    constructor
    · intro hj
      rcases hj with hj | hj
      · exact (cellLabel_eq_some_iff hAdisj).2 hj.1
      · exact hj.1
    · intro hj
      by_cases hr : reservedCell (cellLabel a ω) q j
      · exact Or.inr ⟨hj, (reservedCell_iff hj).1 hr⟩
      · exact Or.inl ⟨(cellLabel_eq_some_iff hAdisj).1 hj, hr⟩
  change O.ncard + q l = _
  rw [← hunion, Set.ncard_union_eq hdisj, show R.ncard = q l from ncard_reservedLabelCell hΓ l]

end Kallenberg.Internal.StochasticIntegrators
