/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Kallenberg.Internal.ErgodicTheory.StationaryProcess

/-! # Auxiliary results ([kallenberg2021], 25.7: the maximal ergodic lemma, for any measure)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.PointwiseErgodicTheorem`.

The maximal ergodic lemma is proved for a map `T` that preserves any measure `μ`, which may be
infinite. The proof uses the maximum `G n` of the Birkhoff sums of order `0, …, n`, where the sum of
order `0` is `0`. It satisfies `G n - G n ∘ T ≤ f` where `G n > 0`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

section Birkhoff

variable {S : Type*}

/-- The maximum of the Birkhoff sums of orders `0, …, n`, by recursion. -/
private noncomputable def birkhoffMax (T : S → S) (f : S → ℝ) : ℕ → S → ℝ
  | 0 => fun _ ↦ 0
  | n + 1 => fun x ↦ max 0 (f x + birkhoffMax T f n (T x))

private theorem birkhoffSum_le_birkhoffMax (T : S → S) (f : S → ℝ) {k n : ℕ} (hk : k ≤ n) (x : S) :
    birkhoffSum T f k x ≤ birkhoffMax T f n x := by
  induction n generalizing k x with
  | zero => simp [Nat.le_zero.1 hk, birkhoffMax]
  | succ n ih =>
    cases k with
    | zero => simp [birkhoffMax]
    | succ k =>
      rw [birkhoffSum_succ_apply', birkhoffMax]
      exact le_max_of_le_right (by gcongr; exact ih (Nat.le_of_succ_le_succ hk) _)

private theorem exists_birkhoffMax_eq (T : S → S) (f : S → ℝ) (n : ℕ) (x : S) :
    ∃ k ≤ n, birkhoffMax T f n x = birkhoffSum T f k x := by
  induction n generalizing x with
  | zero => exact ⟨0, le_rfl, by simp [birkhoffMax]⟩
  | succ n ih =>
    obtain ⟨k, hk, h⟩ := ih (T x)
    rcases max_choice 0 (f x + birkhoffMax T f n (T x)) with h0 | h0
    · exact ⟨0, Nat.zero_le _, h0.trans (birkhoffSum_zero_apply T f x).symm⟩
    · exact ⟨k + 1, Nat.succ_le_succ hk, h0.trans (by rw [h, birkhoffSum_succ_apply'])⟩

private theorem birkhoffMax_nonneg (T : S → S) (f : S → ℝ) (n : ℕ) (x : S) : 0 ≤ birkhoffMax T f n x := by
  simpa using birkhoffSum_le_birkhoffMax T f (Nat.zero_le n) x

private theorem monotone_birkhoffMax (T : S → S) (f : S → ℝ) (x : S) : Monotone fun n ↦ birkhoffMax T f n x := by
  intro n n' hn
  obtain ⟨k, hk, h⟩ := exists_birkhoffMax_eq T f n x
  exact h.trans_le (birkhoffSum_le_birkhoffMax T f (hk.trans hn) x)

/-- A positive maximum is the sum of some order `k + 1 ≤ n`. -/
private theorem exists_birkhoffMax_eq_succ (T : S → S) (f : S → ℝ) {n : ℕ} {x : S} (hx : 0 < birkhoffMax T f n x) :
    ∃ k, k + 1 ≤ n ∧ birkhoffMax T f n x = birkhoffSum T f (k + 1) x := by
  obtain ⟨k, hk, h⟩ := exists_birkhoffMax_eq T f n x
  cases k with
  | zero => simp [h] at hx
  | succ k => exact ⟨k, hk, h⟩

private theorem birkhoffMax_sub_le (T : S → S) (f : S → ℝ) {n : ℕ} {x : S} (hx : 0 < birkhoffMax T f n x) :
    birkhoffMax T f n x - birkhoffMax T f n (T x) ≤ f x := by
  obtain ⟨k, hk, h⟩ := exists_birkhoffMax_eq_succ T f hx
  have h1 := birkhoffSum_le_birkhoffMax T f (Nat.le_of_succ_le hk) (T x)
  rw [h, birkhoffSum_succ_apply']
  linarith

private theorem iUnion_birkhoffMax_pos (T : S → S) (f : S → ℝ) :
    ⋃ n, {x | 0 < birkhoffMax T f n x} = {x | ∃ n, 0 < birkhoffSum T f (n + 1) x} := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨k, -, h⟩ := exists_birkhoffMax_eq_succ T f hn
    exact ⟨k, h ▸ hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, hn.trans_le (birkhoffSum_le_birkhoffMax T f le_rfl x)⟩

variable [MeasurableSpace S] {μ : Measure S} {T : S → S} {f : S → ℝ}

private theorem measurable_birkhoffMax (hT : Measurable T) (hf : Measurable f) (n : ℕ) : Measurable (birkhoffMax T f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_const.max (hf.add (ih.comp hT))

private theorem integrable_birkhoffMax (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) (n : ℕ) :
    Integrable (birkhoffMax T f n) μ := by
  induction n with
  | zero => exact integrable_zero _ _ _
  | succ n ih => exact (integrable_zero _ _ _).sup (hf.add ((hT.integrable_comp ih.aestronglyMeasurable).2 ih))

private theorem setIntegral_birkhoffMax_pos_nonneg (hT : MeasurePreserving T μ μ) (hf : Measurable f) (hint : Integrable f μ) (n : ℕ) :
    0 ≤ ∫ x in {x | 0 < birkhoffMax T f n x}, f x ∂μ := by
  have hG := integrable_birkhoffMax hT hint n
  have hGT : Integrable (fun x ↦ birkhoffMax T f n (T x)) μ := (hT.integrable_comp hG.aestronglyMeasurable).2 hG
  have hA : MeasurableSet {x | 0 < birkhoffMax T f n x} :=
    measurableSet_lt measurable_const (measurable_birkhoffMax hT.measurable hf n)
  have h0 : ∫ x, (birkhoffMax T f n x - birkhoffMax T f n (T x)) ∂μ = 0 := by
    have h1 := integral_map (μ := μ) hT.measurable.aemeasurable (f := birkhoffMax T f n)
      (measurable_birkhoffMax hT.measurable hf n).aestronglyMeasurable
    rw [hT.map_eq] at h1
    rw [integral_sub hG hGT, h1, sub_self]
  rw [← integral_indicator hA]
  refine h0.symm.le.trans (integral_mono (hG.sub hGT) (hint.indicator hA) fun x ↦ ?_)
  by_cases hx : 0 < birkhoffMax T f n x
  · simpa [Set.indicator, hx] using birkhoffMax_sub_le T f hx
  · have h1 := birkhoffMax_nonneg T f n (T x)
    simp only [Set.indicator, Set.mem_ofPred_eq, hx, ite_false]
    linarith

/-- Step for [kallenberg2021], Lemma 25.7: the maximal ergodic lemma for a map `T` that preserves a
measure `μ`, which may be infinite: the integral of an integrable function `f` over the set where
some Birkhoff sum of order at least `1` is positive is nonnegative. -/
theorem MeasurePreserving.setIntegral_exists_birkhoffSum_pos_nonneg (hT : MeasurePreserving T μ μ) (hf : Measurable f)
    (hint : Integrable f μ) : 0 ≤ ∫ x in {x | ∃ n, 0 < birkhoffSum T f (n + 1) x}, f x ∂μ := by
  rw [← iUnion_birkhoffMax_pos]
  refine ge_of_tendsto' (tendsto_setIntegral_of_monotone (fun n ↦ ?_) (fun n n' hn x hx ↦ ?_) hint.integrableOn)
    (setIntegral_birkhoffMax_pos_nonneg hT hf hint)
  · exact measurableSet_lt measurable_const (measurable_birkhoffMax hT.measurable hf n)
  · exact lt_of_lt_of_le hx (monotone_birkhoffMax T f x hn)

end Birkhoff

section Stationary

private theorem birkhoffSum_shiftPath_one (n : ℕ) (x : ℕ → ℝ) :
    birkhoffSum (shiftPath 1) (fun y : ℕ → ℝ ↦ y 0) n x = ∑ k ∈ Finset.range n, x k := by
  simp [birkhoffSum, shiftPath_iterate, shiftPath]

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- [kallenberg2021], Lemma 25.7 (Hopf), the maximal ergodic lemma: for a stationary sequence of
integrable variables, `E(ξ_1 ; sup_{n ≥ 1} S_n > 0) ≥ 0`. The book's `ξ_1` is `ξ 0`, the book's
`S_{n+1}` is the sum in the statement, and the supremum is taken in `(-∞, ∞]`. -/
theorem setIntegral_iSup_sum_pos_nonneg {ξ : ℕ → Ω → ℝ} (hξ : IsStationaryProcess ξ P) (hint : Integrable (ξ 0) P) :
    0 ≤ ∫ ω in {ω | (0 : EReal) < ⨆ n : ℕ, ((∑ k ∈ Finset.range (n + 1), ξ k ω : ℝ) : EReal)}, ξ 0 ω ∂P := by
  have hpath : AEMeasurable (fun ω s ↦ ξ s ω) P := IsStationaryProcess.aemeasurable_path hξ
  have hT : MeasurePreserving (shiftPath 1) (P.map fun ω s ↦ ξ s ω) (P.map fun ω s ↦ ξ s ω) :=
    IsStationaryProcess.measurePreserving_shiftPath hξ
  have hf : Measurable fun y : ℕ → ℝ ↦ y 0 := measurable_pi_apply 0
  have hfint : Integrable (fun y : ℕ → ℝ ↦ y 0) (P.map fun ω s ↦ ξ s ω) :=
    (integrable_map_measure hf.aestronglyMeasurable hpath).2 hint
  have hset : MeasurableSet {y : ℕ → ℝ | ∃ n, 0 < birkhoffSum (shiftPath 1) (fun y : ℕ → ℝ ↦ y 0) (n + 1) y} := by
    simp only [birkhoffSum_shiftPath_one, Set.ofPred_exists]
    exact .iUnion fun n ↦ measurableSet_lt measurable_const (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k)
  have key := MeasurePreserving.setIntegral_exists_birkhoffSum_pos_nonneg hT hf hfint
  rw [setIntegral_map hset hf.aestronglyMeasurable hpath] at key
  convert key using 3
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, birkhoffSum_shiftPath_one, lt_iSup_iff, EReal.coe_pos]

end Stationary

end Kallenberg.Internal.ErgodicTheory
