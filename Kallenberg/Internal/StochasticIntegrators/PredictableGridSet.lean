/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticIntegrators.PredictableSetIntegral
public import Kallenberg.Internal.StochasticIntegrators.PredictableGridAllocation
public import Kallenberg.Internal.StochasticIntegrators.PredictablePaths
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Mathlib.Order.SymmDiff

/-! # Durations of predictable sets, and sets made of cells of a regular grid

* `setDuration T A ω`: the Lebesgue measure of the times `s ≤ T` with `(s, ω) ∈ A`.
* `gridSet T N a`: the union of the products of the `j`-th cell of the grid of order `N` on `[0, T]`
  with the event `a j`; `IsGridSet` asks that every `a j` is known at the left end point of the
  cell.
* `gridIntegral X T N a`: the elementary integral of such a set, which is its predictable integral
  by `isSetIntegral_gridSet`.
* `measure_setDuration_le_and_lt_norm_gridIntegral_le_initialTail`: for an exchangeable process, a
  set on a grid of small duration has a small integral. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticIntegrators

open Kallenberg.Internal.Semimartingales Kallenberg.Internal.StochasticCalculus

attribute [local simp] gridTime_zero

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-- The Lebesgue duration, up to time `T`, of the pathwise section of a subset of `ℝ≥0 × Ω`. -/
noncomputable def setDuration (T : ℝ≥0) (A : Set (ℝ≥0 × Ω)) (ω : Ω) : ℝ≥0∞ :=
  lebesgueNNReal {s : ℝ≥0 | s ≤ T ∧ (s, ω) ∈ A}

/-- The set formed by selecting an event at the left endpoint of every cell of a grid. -/
def gridSet (T : ℝ≥0) (N : ℕ) (a : Fin N → Set Ω) : Set (ℝ≥0 × Ω) :=
  ⋃ j : Fin N, Set.Ioc (gridTime T N (j : ℕ)) (gridTime T N ((j : ℕ) + 1)) ×ˢ a j

/-- A set on a grid is made of products of grid cells with events known at their left endpoints. -/
def IsGridSet (𝓕 : Filtration ℝ≥0 m) (T : ℝ≥0) (N : ℕ) (G : Set (ℝ≥0 × Ω)) : Prop :=
  ∃ a : Fin N → Set Ω, (∀ j : Fin N, MeasurableSet[𝓕 (gridTime T N (j : ℕ))] (a j)) ∧ G = gridSet T N a

/-- The elementary vector integral of a set on a grid. -/
noncomputable def gridIntegral {E : Type*} [AddCommGroup E] (X : ℝ≥0 → Ω → E) (T : ℝ≥0) (N : ℕ)
    (a : Fin N → Set Ω) : ℝ≥0 → Ω → E :=
  fun s ω ↦ ∑ j : Fin N, (a j).indicator
    (fun ω ↦ X (min s (gridTime T N (j + 1))) ω - X (min s (gridTime T N j)) ω) ω

/-! ### Durations -/

/-- The pathwise duration of a predictable set is measurable. -/
theorem measurable_setDuration {𝓕 : Filtration ℝ≥0 m} {T : ℝ≥0} {A : Set (ℝ≥0 × Ω)}
    (hA : MeasurableSet[𝓕.predictable] A) : Measurable (setDuration T A) := by
  let setDurationFiniteMeasure : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Iic T)) :=
    isFiniteMeasure_restrict.2 (by rw [Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]; exact ENNReal.coe_ne_top)
  have hA' : MeasurableSet A := predictable_le_prod 𝓕 A hA
  have h := measurable_measure_prodMk_right (μ := lebesgueNNReal.restrict (Set.Iic T)) hA'
  have heq : setDuration T A = fun ω ↦ (lebesgueNNReal.restrict (Set.Iic T))
      ((fun s ↦ (s, ω)) ⁻¹' A) := by
    funext ω
    rw [Measure.restrict_apply (measurable_prodMk_right hA')]
    apply congrArg lebesgueNNReal
    ext s
    simp [and_comm]
  rw [heq]
  exact h

/-- Restriction to `(0,T]` does not change duration up to `T`. -/
theorem setDuration_restrictIoc (T : ℝ≥0) (A : Set (ℝ≥0 × Ω)) (ω : Ω) :
    setDuration T (A ∩ (Set.Ioc 0 T ×ˢ Set.univ)) ω = setDuration T A ω := by
  apply measure_congr
  have h0 : ∀ᵐ s ∂lebesgueNNReal, s ≠ 0 := by
    simpa only [ae_iff, not_not, Set.ofPred_eq_eq_singleton] using
      (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0)
  filter_upwards [h0] with s hs
  simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc, Set.mem_univ,
    and_true]
  apply propext
  constructor
  · rintro ⟨hT, hA, hs0, -⟩
    exact ⟨hT, hA⟩
  · rintro ⟨hT, hA⟩
    refine ⟨hT, hA, ?_, hT⟩
    exact pos_iff_ne_zero.2 hs

/-- Duration is monotone in the set. -/
theorem setDuration_mono {T : ℝ≥0} {A B : Set (ℝ≥0 × Ω)} (hAB : A ⊆ B) (ω : Ω) :
    setDuration T A ω ≤ setDuration T B ω := by
  apply measure_mono
  intro s hs
  exact ⟨hs.1, hAB hs.2⟩

/-- The duration of a union is at most the sum of the durations. -/
theorem setDuration_union_le (T : ℝ≥0) (A B : Set (ℝ≥0 × Ω)) (ω : Ω) :
    setDuration T (A ∪ B) ω ≤ setDuration T A ω + setDuration T B ω := by
  unfold setDuration
  rw [show {s : ℝ≥0 | s ≤ T ∧ (s, ω) ∈ A ∪ B} =
    {s : ℝ≥0 | s ≤ T ∧ (s, ω) ∈ A} ∪ {s : ℝ≥0 | s ≤ T ∧ (s, ω) ∈ B} by ext s; simp only [Set.mem_ofPred_eq, Set.mem_union]; tauto]
  exact measure_union_le _ _

/-- The duration up to `T` of a set is at most `T`. -/
theorem setDuration_le (T : ℝ≥0) (A : Set (ℝ≥0 × Ω)) (ω : Ω) :
    setDuration T A ω ≤ (T : ℝ≥0∞) := by
  calc
    setDuration T A ω ≤ lebesgueNNReal (Set.Iic T) := by
      apply measure_mono
      intro s hs
      exact hs.1
    _ = (T : ℝ≥0∞) := Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic T

/-- The duration of a symmetric difference is bounded by the sum of the durations through an
intermediate set. -/
theorem setDuration_symmDiff_le (T : ℝ≥0) (A B G : Set (ℝ≥0 × Ω)) (ω : Ω) :
    setDuration T (symmDiff A G) ω ≤ setDuration T (symmDiff A B) ω + setDuration T (symmDiff B G) ω := by
  refine (setDuration_mono (symmDiff_triangle A B G) ω).trans ?_
  exact setDuration_union_le T (symmDiff A B) (symmDiff B G) ω

/-- The duration of a set contained in an interval `(a, b] × Ω` is at most `b - a`. -/
theorem setDuration_le_Ioc {a b : ℝ≥0} {A : Set (ℝ≥0 × Ω)}
    (hA : A ⊆ Set.Ioc a b ×ˢ Set.univ) (T : ℝ≥0) (ω : Ω) :
    setDuration T A ω ≤ ((b - a : ℝ≥0) : ℝ≥0∞) := by
  calc
    setDuration T A ω = lebesgueNNReal {s : ℝ≥0 | s ≤ T ∧ (s, ω) ∈ A} := rfl
    _ ≤ lebesgueNNReal (Set.Ioc a b) := by
      refine measure_mono ?_
      intro s hs
      exact (hA hs.2).1
    _ = ((b - a : ℝ≥0) : ℝ≥0∞) := by
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc, ← ENNReal.coe_sub]

/-- The duration of `G` is at most that of `A` plus that of the symmetric difference of `A` and `G`.
-/
theorem setDuration_le_add_symmDiff (T : ℝ≥0) (A G : Set (ℝ≥0 × Ω)) (ω : Ω) :
    setDuration T G ω ≤ setDuration T A ω + setDuration T (symmDiff A G) ω := by
  refine (setDuration_mono ?_ ω).trans (setDuration_union_le T A (symmDiff A G) ω)
  intro x hx
  by_cases hA : x ∈ A
  · exact Or.inl hA
  · exact Or.inr (Or.inr ⟨hx, hA⟩)

/-- If `A` and `B` are disjoint, the intersection of `G` and `K` is contained in the union of the
symmetric differences `A ∆ G` and `B ∆ K`. -/
theorem inter_subset_symmDiff_of_disjoint {α : Type*} {A B G K : Set α} (hAB : Disjoint A B) :
    G ∩ K ⊆ symmDiff A G ∪ symmDiff B K := by
  intro x hx
  by_cases hA : x ∈ A
  · have hB : x ∉ B := Set.disjoint_left.1 hAB hA
    exact Or.inr (Or.inr ⟨hx.2, hB⟩)
  · exact Or.inl (Or.inr ⟨hx.1, hA⟩)

/-! ### Sets on a grid -/

/-- The cells of a grid are disjoint: a point lies in one cell at most. -/
private lemma eq_of_mem_gridCell_of_mem_gridCell {T : ℝ≥0} {N : ℕ} {j k : Fin N} {s : ℝ≥0}
    (hj : s ∈ Set.Ioc (gridTime T N (j : ℕ)) (gridTime T N ((j : ℕ) + 1)))
    (hk : s ∈ Set.Ioc (gridTime T N (k : ℕ)) (gridTime T N ((k : ℕ) + 1))) : j = k := by
  by_contra hjk
  rcases lt_or_gt_of_ne hjk with hkj | hjk'
  · have hle : gridTime T N ((j : ℕ) + 1) ≤ gridTime T N (k : ℕ) :=
      monotone_gridTime T N (Nat.succ_le_of_lt (show (j : ℕ) < (k : ℕ) from hkj))
    exact (not_lt.2 (hj.2.trans hle)) hk.1
  · have hle : gridTime T N ((k : ℕ) + 1) ≤ gridTime T N (j : ℕ) :=
      monotone_gridTime T N (Nat.succ_le_of_lt (show (k : ℕ) < (j : ℕ) from hjk'))
    exact (not_lt.2 (hk.2.trans hle)) hj.1

/-- The pathwise duration of a grid set is the duration of the selected cells. -/
theorem setDuration_gridSet (T : ℝ≥0) (N : ℕ) (a : Fin N → Set Ω) (ω : Ω) :
    setDuration T (gridSet T N a) ω = gridTime T N {j | ω ∈ a j}.ncard := by
  classical
  let S : Fin N → Set ℝ≥0 := fun j ↦ if ω ∈ a j then
    Set.Ioc (gridTime T N (j : ℕ)) (gridTime T N ((j : ℕ) + 1)) else ∅
  have hset : {s : ℝ≥0 | s ≤ T ∧ (s, ω) ∈ gridSet T N a} = ⋃ j, S j := by
    ext s
    simp only [Set.mem_ofPred_eq, gridSet, Set.mem_iUnion, Set.mem_prod, S]
    constructor
    · rintro ⟨hsT, j, hjs, hja⟩
      exact ⟨j, by simpa [hja] using hjs⟩
    · rintro ⟨j, hj⟩
      by_cases hja : ω ∈ a j
      · simp only [hja, ite_true] at hj
        exact ⟨(hj.2.trans (gridTime_le T (Nat.succ_le_of_lt j.2))), j, hj, hja⟩
      · simp [hja] at hj
  have hdisj : Pairwise fun j k ↦ Disjoint (S j) (S k) := by
    intro j k hjk
    by_cases hja : ω ∈ a j <;> by_cases hka : ω ∈ a k
    · simp only [S, hja, hka, ite_true]
      exact Set.disjoint_left.2 fun x hxj hxk ↦ hjk (eq_of_mem_gridCell_of_mem_gridCell hxj hxk)
    all_goals simp [S, hja, hka]
  rw [setDuration, hset, measure_iUnion hdisj (fun j ↦ by simp only [S]; split_ifs <;> measurability),
    tsum_fintype]
  have hcell (j : Fin N) : lebesgueNNReal (S j) =
      if ω ∈ a j then ((T / N : ℝ≥0) : ℝ≥0∞) else 0 := by
    by_cases hja : ω ∈ a j
    · simp only [S, hja, ite_true]
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc, ← ENNReal.coe_sub, gridTime_succ, add_tsub_cancel_left]
    · simp [S, hja]
  simp_rw [hcell]
  have hsum : (∑ j, if ω ∈ a j then ((T / N : ℝ≥0) : ℝ≥0∞) else 0) =
      ({j | ω ∈ a j}.ncard : ℝ≥0∞) * ((T / N : ℝ≥0) : ℝ≥0∞) := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, gridTime]
  norm_cast
  ring

/-- Taking unions cell by cell gives the union of grid sets. -/
theorem gridSet_union (T : ℝ≥0) (N : ℕ) (a b : Fin N → Set Ω) :
    gridSet T N a ∪ gridSet T N b = gridSet T N (fun j ↦ a j ∪ b j) := by
  ext ⟨s, ω⟩
  simp only [gridSet, Set.mem_iUnion, Set.mem_prod, Set.mem_union]
  constructor
  · rintro (⟨j, hs, ha⟩ | ⟨j, hs, hb⟩)
    · exact ⟨j, hs, Or.inl ha⟩
    · exact ⟨j, hs, Or.inr hb⟩
  · rintro ⟨j, hs, ha | hb⟩
    · exact Or.inl ⟨j, hs, ha⟩
    · exact Or.inr ⟨j, hs, hb⟩

/-- Taking differences cell by cell gives the difference of grid sets. -/
theorem gridSet_diff (T : ℝ≥0) (N : ℕ) (a b : Fin N → Set Ω) :
    gridSet T N a \ gridSet T N b = gridSet T N (fun j ↦ a j \ b j) := by
  classical
  ext ⟨s, ω⟩
  simp only [gridSet, Set.mem_iUnion, Set.mem_prod, Set.mem_sdiff]
  constructor
  · rintro ⟨⟨j, hs, ha⟩, hnot⟩
    refine ⟨j, hs, ha, fun hb ↦ hnot ?_⟩
    exact ⟨j, hs, hb⟩
  · rintro ⟨j, hs, ha, hb⟩
    refine ⟨⟨j, hs, ha⟩, ?_⟩
    rintro ⟨k, hk, hbk⟩
    have hkj : k = j := eq_of_mem_gridCell_of_mem_gridCell hk hs
    exact hb (hkj ▸ hbk)

/-- Taking intersections cell by cell gives the intersection of grid sets. -/
theorem gridSet_inter (T : ℝ≥0) (N : ℕ) (a b : Fin N → Set Ω) :
    gridSet T N a ∩ gridSet T N b = gridSet T N (fun j ↦ a j ∩ b j) := by
  ext ⟨s, ω⟩
  constructor
  · intro h
    obtain ⟨j, hmemj⟩ := Set.mem_iUnion.1 h.1
    obtain ⟨k, hmemk⟩ := Set.mem_iUnion.1 h.2
    obtain ⟨hs, haj⟩ := Set.mem_prod.1 hmemj
    obtain ⟨hk, hbk⟩ := Set.mem_prod.1 hmemk
    have hjk : j = k := eq_of_mem_gridCell_of_mem_gridCell hs hk
    subst hjk
    exact Set.mem_iUnion.2 ⟨j, Set.mem_prod.2 ⟨hs,
      (Set.mem_inter_iff ω (a j) (b j)).2 ⟨haj, hbk⟩⟩⟩
  · intro h
    obtain ⟨j, hmemj⟩ := Set.mem_iUnion.1 h
    obtain ⟨hs, hab⟩ := Set.mem_prod.1 hmemj
    obtain ⟨haj, hbk⟩ := (Set.mem_inter_iff ω (a j) (b j)).1 hab
    exact ⟨Set.mem_iUnion.2 ⟨j, Set.mem_prod.2 ⟨hs, haj⟩⟩,
      Set.mem_iUnion.2 ⟨j, Set.mem_prod.2 ⟨hs, hbk⟩⟩⟩

/-- Every set on a grid is predictable. -/
theorem IsGridSet.measurableSet {𝓕 : Filtration ℝ≥0 m} {T : ℝ≥0} {N : ℕ} {G : Set (ℝ≥0 × Ω)}
    (hG : IsGridSet 𝓕 T N G) : MeasurableSet[𝓕.predictable] G := by
  obtain ⟨a, ha, rfl⟩ := hG
  exact MeasurableSet.iUnion fun j ↦ measurableSet_predictable_Ioc_prod _ _ (ha j)

/-- Grid sets of a fixed order are closed under union. -/
theorem IsGridSet.union {𝓕 : Filtration ℝ≥0 m} {T : ℝ≥0} {N : ℕ} {G K : Set (ℝ≥0 × Ω)}
    (hG : IsGridSet 𝓕 T N G) (hK : IsGridSet 𝓕 T N K) : IsGridSet 𝓕 T N (G ∪ K) := by
  obtain ⟨a, ha, rfl⟩ := hG
  obtain ⟨b, hb, rfl⟩ := hK
  refine ⟨fun j ↦ a j ∪ b j, fun j ↦ (ha j).union (hb j), ?_⟩
  exact gridSet_union T N a b

/-- Grid sets of a fixed order are closed under difference. -/
theorem IsGridSet.diff {𝓕 : Filtration ℝ≥0 m} {T : ℝ≥0} {N : ℕ} {G K : Set (ℝ≥0 × Ω)}
    (hG : IsGridSet 𝓕 T N G) (hK : IsGridSet 𝓕 T N K) : IsGridSet 𝓕 T N (G \ K) := by
  obtain ⟨a, ha, rfl⟩ := hG
  obtain ⟨b, hb, rfl⟩ := hK
  refine ⟨fun j ↦ a j \ b j, fun j ↦ (ha j).diff (hb j), ?_⟩
  exact gridSet_diff T N a b

/-- A set on the grid of order `N` is contained in `(0, T] × Ω`. -/
theorem gridSet_subset_Ioc (T : ℝ≥0) {N : ℕ} (a : Fin N → Set Ω) :
    gridSet T N a ⊆ Set.Ioc 0 T ×ˢ Set.univ := by
  rintro ⟨s, ω⟩ h
  obtain ⟨j, hs, -⟩ := Set.mem_iUnion.1 h
  have h0 : (0 : ℝ≥0) ≤ gridTime T N (j : ℕ) := by
    simp
  exact ⟨⟨h0.trans_lt hs.1, hs.2.trans (gridTime_le T (Nat.succ_le_of_lt j.2))⟩, trivial⟩

/-- A point of `(t_m, T]` lies in a cell of the grid whose left endpoint is at least `t_m`. -/
private lemma exists_mem_Ioc_gridTime {T : ℝ≥0} {N : ℕ} (hN : N ≠ 0) {m : ℕ} (hm : m ≤ N)
    {u : ℝ≥0} (hu : u ∈ Set.Ioc (gridTime T N m) T) :
    ∃ j : Fin N, m ≤ (j : ℕ) ∧
      u ∈ Set.Ioc (gridTime T N (j : ℕ)) (gridTime T N ((j : ℕ) + 1)) := by
  classical
  let P : ℕ → Prop := fun k ↦ k ≤ N ∧ gridTime T N k < u
  have hPm : P m := ⟨hm, hu.1⟩
  let k := Nat.findGreatest P N
  have hkP : P k := Nat.findGreatest_spec hm hPm
  have hk_le : k ≤ N := hkP.1
  have hku : gridTime T N k < u := hkP.2
  have hkN : k < N := by
    rcases lt_or_eq_of_le hk_le with h | h
    · exact h
    · exfalso
      have hNval : gridTime T N k = T := by rw [h, gridTime_self T hN]
      exact (not_lt_of_ge hu.2) (by rwa [hNval] at hku)
  have hmk : m ≤ k := Nat.le_findGreatest hm hPm
  have hnext : u ≤ gridTime T N (k + 1) := by
    by_contra hlt
    have hlt' : gridTime T N (k + 1) < u := lt_of_not_ge hlt
    have hPnext : P (k + 1) := ⟨Nat.succ_le_of_lt hkN, hlt'⟩
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) (Nat.succ_le_of_lt hkN) hPnext
  exact ⟨⟨k, hkN⟩, hmk, hku, hnext⟩

/-- The grid set selecting `F` on the cells whose left endpoint is at least `s` is `(t_m, T] × F`.
-/
theorem gridSet_ge_eq (T : ℝ≥0) {N : ℕ} (hN : N ≠ 0) {s : ℝ≥0} (F : Set Ω)
    {m : ℕ} (hm : m ≤ N)
    (hiff : ∀ j : Fin N, s ≤ gridTime T N (j : ℕ) ↔ m ≤ (j : ℕ)) :
    gridSet T N (fun j : Fin N ↦ if s ≤ gridTime T N (j : ℕ) then F else ∅) =
      Set.Ioc (gridTime T N m) T ×ˢ F := by
  ext ⟨u, ω⟩
  constructor
  · intro h
    obtain ⟨j, hmem⟩ := Set.mem_iUnion.1 h
    obtain ⟨hcell, hω'⟩ := Set.mem_prod.1 hmem
    have hj : m ≤ (j : ℕ) := by
      by_contra h
      have hnot : ¬ s ≤ gridTime T N (j : ℕ) := fun h' ↦ h ((hiff j).1 h')
      simp [hnot] at hω'
    have hse : s ≤ gridTime T N (j : ℕ) := (hiff j).2 hj
    have hω : ω ∈ F := by simpa [hse] using hω'
    exact Set.mem_prod.2 ⟨Set.mem_Ioc.2 ⟨
      (monotone_gridTime T N hj).trans_lt (Set.mem_Ioc.1 hcell).1,
      (Set.mem_Ioc.1 hcell).2.trans (gridTime_le T (Nat.succ_le_of_lt j.2))⟩, hω⟩
  · intro h
    obtain ⟨hu, hω⟩ := Set.mem_prod.1 h
    obtain ⟨hu1, hu2⟩ := Set.mem_Ioc.1 hu
    obtain ⟨j, hj, hcell⟩ := exists_mem_Ioc_gridTime hN hm ⟨hu1, hu2⟩
    have hse : s ≤ gridTime T N (j : ℕ) := (hiff j).2 hj
    exact Set.mem_iUnion.2 ⟨j, Set.mem_prod.2 ⟨Set.mem_Ioc.2 hcell,
      by simpa [hse] using hω⟩⟩

/-- The full grid set of a nonzero order is `(0, T] × Ω`. -/
theorem gridSet_univ (T : ℝ≥0) {N : ℕ} (hN : N ≠ 0) :
    gridSet T N (fun _ : Fin N ↦ (Set.univ : Set Ω)) = Set.Ioc 0 T ×ˢ Set.univ := by
  have h := gridSet_ge_eq (T := T) (N := N) (Ω := Ω) hN (s := 0) (F := Set.univ) (m := 0)
    (Nat.zero_le N) (fun j ↦ by simp)
  simpa using h

/-! ### Integrals of the sets on a grid -/

/-- The elementary integral of a set on a grid is its predictable set integral. -/
theorem isSetIntegral_gridSet {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i) {T : ℝ≥0} {N : ℕ} {a : Fin N → Set Ω}
    (ha : ∀ j : Fin N, MeasurableSet[𝓕 (gridTime T N (j : ℕ))] (a j)) :
    IsSetIntegral 𝓕 P X (gridSet T N a) (gridIntegral X T N a) := by
  classical
  intro i
  let V : StepProcess 𝓕 :=
    { length := N
      time := fun k _ ↦ (gridTime T N (k : ℕ) : WithTop ℝ≥0)
      coeff := fun k ↦ (a k).indicator (fun _ ↦ (1 : ℝ))
      isStoppingTime := fun k ↦ isStoppingTime_const 𝓕 _
      mono := fun _ ↦ Fin.monotone_iff_le_succ.2 fun k ↦ WithTop.coe_le_coe.2
        (monotone_gridTime T N (Nat.le_succ _))
      measurable_coeff := fun k ↦ by
        obtain ⟨_, h⟩ := Kallenberg.Internal.Martingale.ambientSpace_const 𝓕 (gridTime T N (k : ℕ))
        exact (Measurable.indicator measurable_const (ha k)).mono h.symm.le le_rfl }
  have h := (isPredictableIntegral_stepProcess h𝓕 (hX i) V).2
  have hstop (c s : ℝ≥0) (ω : Ω) :
      stoppedProcess (fun t ω ↦ X t ω i) (fun _ ↦ (c : WithTop ℝ≥0)) s ω = X (min s c) ω i := by
    simp only [stoppedProcess, ← WithTop.coe_min]
    rfl
  refine IsPredictableIntegral.congr h𝓕 h (Indistinguishable.refl P _)
    (isLocallyBoundedPredictable_indicator (IsGridSet.measurableSet ⟨a, ha, rfl⟩)).isPredictableProcess
    (.of_forall fun ω s _ ↦ ?_) (.of_forall fun ω s ↦ ?_)
  · simp only [StepProcess.toProcess, V, Fin.val_castSucc, Fin.val_succ, WithTop.coe_lt_coe,
      WithTop.coe_le_coe]
    by_cases hmem : (s, ω) ∈ gridSet T N a
    · rw [Set.indicator_of_mem hmem]
      obtain ⟨j, hjs, hja⟩ := Set.mem_iUnion.1 hmem
      change gridTime T N (j : ℕ) < s ∧ s ≤ gridTime T N ((j : ℕ) + 1) at hjs
      change ω ∈ a j at hja
      rw [Finset.sum_eq_single j]
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        simp [hjs, hja]
      · intro k hk hkj
        have hks : ¬(gridTime T N (k : ℕ) < s ∧ s ≤ gridTime T N ((k : ℕ) + 1)) := fun hks ↦
          hkj (eq_of_mem_gridCell_of_mem_gridCell hks hjs)
        simp [hks]
      · simp
    · rw [Set.indicator_of_notMem hmem]
      apply Finset.sum_eq_zero
      intro j hj
      have hnot : ¬(gridTime T N (j : ℕ) < s ∧ s ≤ gridTime T N ((j : ℕ) + 1) ∧ ω ∈ a j) := by
        intro h
        exact hmem (Set.mem_iUnion.2 ⟨j, ⟨h.1, h.2.1⟩, h.2.2⟩)
      by_cases hjs : gridTime T N (j : ℕ) < s ∧ s ≤ gridTime T N ((j : ℕ) + 1)
      · have hja : ω ∉ a j := fun hja ↦ hnot ⟨hjs.1, hjs.2, hja⟩
        simp [hjs, hja]
      · simp [hjs]
  · simp only [StepProcess.integral, gridIntegral, V, hstop, WithLp.ofLp_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hja : ω ∈ a j <;> simp [hja]

/-- At the end of a nonzero grid, the elementary integral is the sum of the selected increments. -/
theorem gridIntegral_self {E : Type*} [AddCommGroup E] {X : ℝ≥0 → Ω → E} {T : ℝ≥0} {N : ℕ}
    (a : Fin N → Set Ω) (ω : Ω) :
    gridIntegral X T N a T ω = ∑ j : Fin N, (a j).indicator (gridIncrement X T N j) ω := by
  classical
  unfold gridIntegral gridIncrement
  apply Finset.sum_congr rfl
  intro j hj
  rw [min_eq_right (gridTime_le T (Nat.succ_le_of_lt j.2)),
    min_eq_right (gridTime_le T j.2.le)]

/-- The grid integral at `T` of a union of selections is the sum minus that of the intersection. -/
theorem gridIntegral_self_union_inter {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (T : ℝ≥0) (N : ℕ) (a b : Fin N → Set Ω) (ω : Ω) :
    gridIntegral X T N (fun j ↦ a j ∪ b j) T ω =
      gridIntegral X T N a T ω + gridIntegral X T N b T ω -
        gridIntegral X T N (fun j ↦ a j ∩ b j) T ω := by
  classical
  simp_rw [gridIntegral_self]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases ha : ω ∈ a j <;> by_cases hb : ω ∈ b j <;> simp [ha, hb, sub_eq_add_neg, add_comm, add_assoc]

/-- The terminal grid integral of a difference of selections is the difference of the integrals. -/
theorem gridIntegral_self_sdiff {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (T : ℝ≥0) (N : ℕ) (a b : Fin N → Set Ω) (ω : Ω) :
    gridIntegral X T N (fun j ↦ a j \ b j) T ω =
      gridIntegral X T N a T ω - gridIntegral X T N (fun j ↦ a j ∩ b j) T ω := by
  classical
  simp_rw [gridIntegral_self]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases ha : ω ∈ a j <;> by_cases hb : ω ∈ b j <;>
    simp [ha, hb, sub_eq_add_neg, add_comm]

/-- The terminal integral of the selection `F` on the cells starting at `t_m` is
`1_F (X_T - X_{t_m})`. -/
theorem gridIntegral_ge {T : ℝ≥0} {N : ℕ} (hN : N ≠ 0)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {s : ℝ≥0} (F : Set Ω) {m : ℕ} (hm : m ≤ N)
    (hiff : ∀ j : Fin N, s ≤ gridTime T N (j : ℕ) ↔ m ≤ (j : ℕ)) (ω : Ω) :
    gridIntegral X T N (fun j : Fin N ↦ if s ≤ gridTime T N (j : ℕ) then F else ∅) T ω =
      (F.indicator (1 : Ω → ℝ) ω) • (X T ω - X (gridTime T N m) ω) := by
  classical
  rw [gridIntegral_self]
  have hsum : ∑ j : Fin N, (if s ≤ gridTime T N (j : ℕ) then F else ∅).indicator
      (gridIncrement X T N j) ω =
      ∑ j : Fin N, if m ≤ (j : ℕ) then (if ω ∈ F then gridIncrement X T N j ω else 0) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcond : (if s ≤ gridTime T N (j : ℕ) then F else ∅) =
        (if m ≤ (j : ℕ) then F else ∅) := by
      by_cases h : m ≤ (j : ℕ)
      · have hs : s ≤ gridTime T N (j : ℕ) := (hiff j).2 h
        simp [h, hs]
      · have hs : ¬ s ≤ gridTime T N (j : ℕ) := fun h' ↦ h ((hiff j).1 h')
        simp [h, hs]
    rw [hcond]
    by_cases h : m ≤ (j : ℕ) <;> by_cases hω : ω ∈ F <;> simp [h, hω]
  by_cases hω : ω ∈ F
  · have hsumF : ∑ j : Fin N, (if m ≤ (j : ℕ) then
        (if ω ∈ F then gridIncrement X T N j ω else 0) else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ m ≤ (j : ℕ)), gridIncrement X T N j ω := by
      simp only [hω, ite_true]
      rw [← Finset.sum_filter]
    rw [hsum, hsumF, Set.indicator_of_mem hω, Pi.one_apply, one_smul]
    have hfilter : Finset.univ.filter (fun j : Fin N ↦ m ≤ (j : ℕ)) =
        Finset.univ.filter (fun j : Fin N ↦ m ≤ (j : ℕ) ∧ (j : ℕ) < N) := by
      ext j
      simp
    rw [hfilter, sum_gridIncrement_Ico X T hm le_rfl, gridTime_self T hN]
  · have hsumF : ∑ j : Fin N, (if m ≤ (j : ℕ) then
        (if ω ∈ F then gridIncrement X T N j ω else 0) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      split_ifs <;> simp
    rw [hsum, hsumF, Set.indicator_of_notMem hω, zero_smul]

/-- The terminal integral of the full grid set is `X_T - X_0`. -/
theorem gridIntegral_univ_self {T : ℝ≥0} {N : ℕ} (hN : N ≠ 0)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (ω : Ω) :
    gridIntegral X T N (fun _ : Fin N ↦ (Set.univ : Set Ω)) T ω = X T ω - X 0 ω := by
  rw [gridIntegral_self]
  have hfilter : Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < N) = Finset.univ := by
    ext j
    simp
  simp only [Set.indicator_univ]
  rw [← hfilter, sum_gridIncrement X T (i := N) le_rfl, gridTime_self T hN]

/-- The exchangeable-selection bound, expressed using the duration and terminal integral of a grid
set. -/
theorem measure_setDuration_le_and_lt_norm_gridIntegral_le_initialTail {E : Type*}
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → E} {T : ℝ≥0}
    (hX : IsFiltrationExchangeableUpTo 𝓕 X T P) {N : ℕ} {a : Fin N → Set Ω}
    (ha : ∀ j : Fin N, MeasurableSet[𝓕 (gridTime T N (j : ℕ))] (a j)) (δ : ℝ≥0) (ε : ℝ) :
    P {ω | setDuration T (gridSet T N a) ω ≤ δ ∧ ε < ‖gridIntegral X T N a T ω‖} ≤
      initialTail X P δ ε := by
  simp_rw [setDuration_gridSet, gridIntegral_self]
  simpa only [ENNReal.coe_le_coe] using
    measure_gridTime_ncard_le_and_lt_norm_sum_le_initialTail hX ha δ ε

end Kallenberg.Internal.StochasticIntegrators
