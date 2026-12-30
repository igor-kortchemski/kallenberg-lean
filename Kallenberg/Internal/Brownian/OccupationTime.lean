/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.Definitions
public import Kallenberg.Brownian.IncrementDefinitions
import Kallenberg.Internal.Brownian.ArcsineLaw
import Kallenberg.Internal.Brownian.Suprema
import Kallenberg.Internal.Brownian.BrownianPathProperties
import Kallenberg.Internal.Brownian.Reflection
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # Auxiliary results ([kallenberg2021], 14.16, the occupation time)

Results of Chapter 14 that proofs of Chapters 11 to 13 use.

* `map_posCount_eq_map_argMax`: for a random walk with independent steps of the same law, the number
  of positive partial sums and the first index of the maximum have the same law, jointly with the
  final value (Sparre Andersen). The induction removes the last step, except for the index of the
  maximum when the final value is positive, where it removes the first step.
* `tendsto_posCount_div`, `tendsto_argMax_div`: for a continuous path, the two discrete quantities
  on the grid of step `1 / n`, divided by `n`, converge to the occupation time and to the time of
  the maximum. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Kallenberg.Internal.Brownian

/-! ### The number of positive values and the first index of the maximum -/

section Discrete

/-- The number of indices `k` with `1 ≤ k ≤ n` and `w k > 0`. -/
private noncomputable def posCount (n : ℕ) (w : ℕ → ℝ) : ℕ :=
  ∑ k ∈ Finset.range n, if 0 < w (k + 1) then 1 else 0

/-- The first index in `0, …, n` at which `w` takes its maximum over these indices. -/
private noncomputable def argMax : ℕ → (ℕ → ℝ) → ℕ
  | 0, _ => 0
  | n + 1, w => if w (argMax n w) < w (n + 1) then n + 1 else argMax n w

private theorem posCount_succ (n : ℕ) (w : ℕ → ℝ) :
    posCount (n + 1) w = posCount n w + if 0 < w (n + 1) then 1 else 0 :=
  Finset.sum_range_succ _ _

private theorem posCount_congr {n : ℕ} {w w' : ℕ → ℝ} (h : ∀ k ≤ n, w k = w' k) :
    posCount n w = posCount n w' :=
  Finset.sum_congr rfl fun k hk ↦ by rw [h (k + 1) (Finset.mem_range.1 hk)]

private theorem argMax_spec (n : ℕ) (w : ℕ → ℝ) :
    argMax n w ≤ n ∧ (∀ j < argMax n w, w j < w (argMax n w)) ∧ ∀ j ≤ n, w j ≤ w (argMax n w) := by
  induction n with
  | zero => simp [argMax]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [argMax]
    split_ifs with h
    · refine ⟨le_rfl, fun j hj ↦ (h3 j (by omega)).trans_lt h, fun j hj ↦ ?_⟩
      rcases Nat.le_succ_iff.1 hj with hj | rfl
      · exact ((h3 j hj).trans_lt h).le
      · exact le_rfl
    · refine ⟨h1.trans n.le_succ, h2, fun j hj ↦ ?_⟩
      rcases Nat.le_succ_iff.1 hj with hj | rfl
      · exact h3 j hj
      · exact not_lt.1 h

private theorem argMax_eq {n m : ℕ} {w : ℕ → ℝ} (h1 : m ≤ n) (h2 : ∀ j < m, w j < w m)
    (h3 : ∀ j ≤ n, w j ≤ w m) : argMax n w = m := by
  obtain ⟨g1, g2, g3⟩ := argMax_spec n w
  rcases lt_trichotomy (argMax n w) m with h | h | h
  · exact absurd (h2 _ h) (not_lt.2 (g3 m h1))
  · exact h
  · exact absurd (g2 _ h) (not_lt.2 (h3 _ g1))

private theorem argMax_congr {n : ℕ} {w w' : ℕ → ℝ} (h : ∀ k ≤ n, w k = w' k) :
    argMax n w = argMax n w' := by
  obtain ⟨g1, g2, g3⟩ := argMax_spec n w'
  refine argMax_eq g1 (fun j hj ↦ ?_) fun j hj ↦ ?_
  · rw [h j (hj.le.trans g1), h _ g1]
    exact g2 j hj
  · rw [h j hj, h _ g1]
    exact g3 j hj

private theorem measurable_posCount (n : ℕ) : Measurable (posCount n) :=
  Finset.measurable_fun_sum _ fun _ _ ↦ Measurable.ite
    (measurableSet_lt measurable_const (measurable_pi_apply _)) measurable_const measurable_const

private theorem measurable_argMax (n : ℕ) : Measurable (argMax n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h : Measurable fun w : ℕ → ℝ ↦ w (argMax n w) :=
      (measurable_from_prod_countable_right (f := fun p : ℕ × (ℕ → ℝ) ↦ p.2 p.1)
        fun k ↦ measurable_pi_apply k).comp (ih.prodMk measurable_id)
    exact Measurable.ite (measurableSet_lt h (measurable_pi_apply _)) measurable_const ih

/-- The partial sums of the steps `x`. -/
private noncomputable def walk {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if (i : ℕ) < k then x i else 0

private theorem measurable_walk (n : ℕ) : Measurable (walk (n := n)) := by
  refine measurable_pi_iff.2 fun k ↦ Finset.measurable_fun_sum _ fun i _ ↦ ?_
  by_cases h : (i : ℕ) < k
  · simpa only [h, ite_true] using measurable_pi_apply i
  · simp only [h, ite_false, measurable_const]

private theorem walk_zero {n : ℕ} (x : Fin n → ℝ) : walk x 0 = 0 := by simp [walk]

private theorem walk_self {n : ℕ} (x : Fin n → ℝ) : walk x n = ∑ i, x i := by simp [walk]

private theorem walk_init {n : ℕ} (x : Fin (n + 1) → ℝ) {k : ℕ} (hk : k ≤ n) :
    walk x k = walk (fun i ↦ x i.castSucc) k := by
  simp [walk, Fin.sum_univ_castSucc, not_lt.2 hk]

private theorem walk_succ {n : ℕ} (x : Fin (n + 1) → ℝ) (k : ℕ) :
    walk x (k + 1) = x 0 + walk (fun i ↦ x i.succ) k := by
  simp [walk, Fin.sum_univ_succ]

/-- If the final value is not positive, the last step does not change the first index of the
maximum. -/
private theorem argMax_walk_of_nonpos {n : ℕ} (x : Fin (n + 1) → ℝ) (h : ∑ i, x i ≤ 0) :
    argMax (n + 1) (walk x) = argMax n (walk fun i ↦ x i.castSucc) := by
  have h1 : argMax n (walk x) = argMax n (walk fun i ↦ x i.castSucc) :=
    argMax_congr fun k hk ↦ walk_init x hk
  have h2 := (argMax_spec n (walk x)).2.2 0 n.zero_le
  rw [walk_zero] at h2
  rw [argMax, ite_eq_right (by rw [walk_self]; exact not_lt.2 (h.trans h2)), h1]

/-- If the final value is positive, the first index of the maximum is one more than without the
first step. -/
private theorem argMax_walk_of_pos {n : ℕ} (x : Fin (n + 1) → ℝ) (h : 0 < ∑ i, x i) :
    argMax (n + 1) (walk x) = argMax n (walk fun i ↦ x i.succ) + 1 := by
  obtain ⟨g1, g2, g3⟩ := argMax_spec n (walk fun i ↦ x i.succ)
  have h0 : walk x 0 < walk x (argMax n (walk fun i ↦ x i.succ) + 1) := by
    rw [walk_zero]
    refine h.trans_le ?_
    rw [← walk_self, walk_succ, walk_succ]
    exact add_le_add_right (g3 n le_rfl) _
  refine argMax_eq (by omega) (fun j hj ↦ ?_) fun j hj ↦ ?_
  · cases j with
    | zero => exact h0
    | succ j =>
      rw [walk_succ, walk_succ]
      exact add_lt_add_right (g2 j (by omega)) _
  · cases j with
    | zero => exact h0.le
    | succ j =>
      rw [walk_succ, walk_succ]
      exact add_le_add_right (g3 j (by omega)) _

private theorem posCount_walk {n : ℕ} (x : Fin (n + 1) → ℝ) :
    posCount (n + 1) (walk x) =
      posCount n (walk fun i ↦ x i.castSucc) + if 0 < ∑ i, x i then 1 else 0 := by
  rw [posCount_succ, posCount_congr fun k hk ↦ walk_init x hk, walk_self]

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- Removal of one step of a random walk: the removed step is independent of the others. -/
private theorem map_removeNth {n : ℕ} (i : Fin (n + 1)) {f : (Fin n → ℝ) → ℕ} (hf : Measurable f) :
    MeasurePreserving (fun x : Fin (n + 1) → ℝ ↦
        (x i, ∑ j, x (i.succAbove j), f fun j ↦ x (i.succAbove j)))
      (Measure.pi fun _ ↦ ν)
      (ν.prod ((Measure.pi fun _ : Fin n ↦ ν).map fun y ↦ (∑ j, y j, f y))) := by
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) i
  have hg : Measurable fun y : Fin n → ℝ ↦ (∑ j, y j, f y) :=
    (Finset.measurable_fun_sum _ fun j _ ↦ measurable_pi_apply j).prodMk hf
  have h2 : MeasurePreserving (fun y : Fin n → ℝ ↦ (∑ j, y j, f y)) (Measure.pi fun _ ↦ ν)
      ((Measure.pi fun _ : Fin n ↦ ν).map fun y ↦ (∑ j, y j, f y)) := ⟨hg, rfl⟩
  have := (Measure.isProbabilityMeasure_map_iff (μ := Measure.pi fun _ : Fin n ↦ ν) hg.aemeasurable).2
    inferInstance
  exact ((MeasurePreserving.id ν).prod h2).comp h1

/-- For a random walk with `n` independent steps of the same law, the number of positive partial
sums and the first index of the maximum have the same law, jointly with the final value (Sparre
Andersen). -/
private theorem map_posCount_eq_map_argMax (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ ν).map (fun x ↦ (∑ i, x i, posCount n (walk x))) =
      (Measure.pi fun _ : Fin n ↦ ν).map fun x ↦ (∑ i, x i, argMax n (walk x)) := by
  have hs (n : ℕ) : Measurable fun x : Fin n → ℝ ↦ ∑ i, x i :=
    Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i
  have hN (n : ℕ) : Measurable fun x : Fin n → ℝ ↦ posCount n (walk x) :=
    (measurable_posCount n).comp (measurable_walk n)
  have hM (n : ℕ) : Measurable fun x : Fin n → ℝ ↦ argMax n (walk x) :=
    (measurable_argMax n).comp (measurable_walk n)
  have hlast {n : ℕ} (x : Fin (n + 1) → ℝ) : x (Fin.last n) + ∑ j : Fin n, x j.castSucc = ∑ i, x i := by
    rw [Fin.sum_univ_castSucc, add_comm]
  have hfirst {n : ℕ} (x : Fin (n + 1) → ℝ) : x 0 + ∑ j : Fin n, x j.succ = ∑ i, x i :=
    (Fin.sum_univ_succ x).symm
  induction n with
  | zero => simp [posCount, argMax]
  | succ n ih =>
    have p1 := map_removeNth ν (Fin.last n) (hN n)
    have p2 := map_removeNth ν (Fin.last n) (hM n)
    have p3 := map_removeNth ν 0 (hM n)
    rw [ih] at p1
    simp only [Fin.succAbove_last, Fin.succAbove_zero] at p1 p2 p3
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply ((hs _).prodMk (hN _)) hA, Measure.map_apply ((hs _).prodMk (hM _)) hA]
    have ha : Measurable fun p : ℝ × ℝ × ℕ ↦ p.1 + p.2.1 := by fun_prop
    have hk (c : ℕ) : Measurable fun p : ℝ × ℝ × ℕ ↦ p.2.2 + c := by fun_prop
    let C₀ : Set (ℝ × ℝ × ℕ) := {p | p.1 + p.2.1 ≤ 0} ∩ (fun p ↦ (p.1 + p.2.1, p.2.2 + 0)) ⁻¹' A
    let C₁ : Set (ℝ × ℝ × ℕ) := {p | 0 < p.1 + p.2.1} ∩ (fun p ↦ (p.1 + p.2.1, p.2.2 + 1)) ⁻¹' A
    have hC₀ : MeasurableSet C₀ := (measurableSet_le ha measurable_const).inter ((ha.prodMk (hk 0)) hA)
    have hC₁ : MeasurableSet C₁ := (measurableSet_lt measurable_const ha).inter ((ha.prodMk (hk 1)) hA)
    have hT : MeasurableSet {x : Fin (n + 1) → ℝ | ∑ i, x i ≤ 0} :=
      measurableSet_le (hs _) measurable_const
    rw [← measure_inter_add_sdiff _ hT, ← measure_inter_add_sdiff ((fun x : Fin (n + 1) → ℝ ↦
      (∑ i, x i, argMax (n + 1) (walk x))) ⁻¹' A) hT]
    congr 1
    · refine Eq.trans ?_ (((p1.measure_preimage hC₀.nullMeasurableSet).trans
        (p2.measure_preimage hC₀.nullMeasurableSet).symm).trans ?_)
      · congr 1
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, C₀, hlast]
        rw [and_comm]
        refine and_congr_right fun h ↦ ?_
        rw [posCount_walk, ite_eq_right (not_lt.2 h)]
      · congr 1
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, C₀, hlast]
        rw [and_comm]
        refine and_congr_left fun h ↦ ?_
        rw [argMax_walk_of_nonpos x h, add_zero]
    · refine Eq.trans ?_ (((p1.measure_preimage hC₁.nullMeasurableSet).trans
        (p3.measure_preimage hC₁.nullMeasurableSet).symm).trans ?_)
      · congr 1
        ext x
        simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, C₁, hlast, not_le]
        rw [and_comm]
        refine and_congr_right fun h ↦ ?_
        rw [posCount_walk, ite_eq_left h]
      · congr 1
        ext x
        simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, C₁, hfirst, not_le]
        rw [and_comm]
        refine and_congr_left fun h ↦ ?_
        rw [argMax_walk_of_pos x h]

end Discrete

/-! ### Convergence along the grids -/

section Limit

variable {w : ℝ≥0 → ℝ}

/-- On the grid of step `1 / n`, the proportion of positive values is the integral of a step
function. -/
private theorem posCount_div_eq_integral (w : ℝ≥0 → ℝ) {n : ℕ} (hn : n ≠ 0) :
    (posCount n (fun k ↦ w (k / n)) : ℝ) / n =
      ∫ t in Set.Ioc (0 : ℝ) 1, if 0 < w ((⌈t * n⌉₊ : ℝ≥0) / n) then 1 else 0 := by
  let G : ℝ → ℝ := fun s ↦ if 0 < w ((⌈s⌉₊ : ℝ≥0) / n) then 1 else 0
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hc (k : ℕ) : Set.EqOn (fun _ ↦ if 0 < w (((k + 1 : ℕ) : ℝ≥0) / n) then (1 : ℝ) else 0) G
      (Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    intro s hs
    have h : ⌈s⌉₊ = k + 1 := (Nat.ceil_eq_iff k.succ_ne_zero).2 (by simpa using hs)
    simp only [G, h]
  have hle (k : ℕ) : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.2 k.le_succ
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (f := G) (μ := volume)
    (a := fun k : ℕ ↦ (k : ℝ)) (n := n) fun k _ ↦
      (intervalIntegrable_congr (by rw [Set.uIoc_of_le (hle k)]; exact hc k)).1 intervalIntegrable_const
  have h2 := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1) G hn'
  rw [zero_mul, one_mul, ← Nat.cast_zero, ← h1, intervalIntegral.integral_of_le (by simp)] at h2
  rw [Nat.cast_zero] at h2
  refine Eq.trans ?_ h2.symm
  rw [smul_eq_mul, div_eq_inv_mul, posCount, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_of_le (hle k), ← setIntegral_congr_fun measurableSet_Ioc (hc k),
    setIntegral_const]
  simp

/-- For a continuous path whose set of zeros is negligible, the proportion of positive values on the
grid of step `1 / n` converges to the time spent above `0`. -/
private theorem tendsto_posCount_div (hw : Continuous w)
    (h0 : volume ((fun t : ℝ≥0 ↦ (t : ℝ)) '' {t | w t = 0}) = 0) :
    Tendsto (fun n : ℕ ↦ (posCount n (fun k ↦ w (k / n)) : ℝ) / n) atTop
      (𝓝 (volume.real {t : unitInterval | 0 < w (unitInterval.toNNReal t)})) := by
  let S : Set ℝ := {t | 0 < w t.toNNReal}
  have hS : MeasurableSet S := (isOpen_lt continuous_const (hw.comp continuous_real_toNNReal)).measurableSet
  have e : volume.real {t : unitInterval | 0 < w (unitInterval.toNNReal t)} =
      ∫ t in Set.Ioc (0 : ℝ) 1, S.indicator 1 t := by
    rw [integral_indicator_one hS, measureReal_def, measureReal_def,
      Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← unitInterval.measurePreserving_coe.measure_preimage hS.nullMeasurableSet]
    congr 2
    ext t
    have h : (t : ℝ).toNNReal = unitInterval.toNNReal t := Real.toNNReal_of_nonneg t.2.1
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, h]
  rw [e]
  have hlim : Tendsto (fun n : ℕ ↦ ∫ t in Set.Ioc (0 : ℝ) 1,
      if 0 < w ((⌈t * n⌉₊ : ℝ≥0) / n) then (1 : ℝ) else 0) atTop
      (𝓝 (∫ t in Set.Ioc (0 : ℝ) 1, S.indicator 1 t)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ ?_) (integrable_const _)
      (fun n ↦ ae_of_all _ fun t ↦ ?_) ?_
    · have h1 : Measurable fun k : ℕ ↦ if 0 < w ((k : ℝ≥0) / n) then (1 : ℝ) else 0 := measurable_from_top
      exact (h1.comp (Nat.measurable_ceil.comp (measurable_id.mul_const (n : ℝ)))).aestronglyMeasurable
    · split_ifs <;> simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 h0)] with t ht hne
      have h1 : Tendsto (fun n : ℕ ↦ (⌈t * n⌉₊ : ℝ≥0) / n) atTop (𝓝 t.toNNReal) := by
        rw [← NNReal.tendsto_coe, Real.coe_toNNReal t ht.1.le]
        simpa [Function.comp_def] using
          (tendsto_nat_ceil_mul_div_atTop ht.1.le).comp tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ ↦ w ((⌈t * n⌉₊ : ℝ≥0) / n)) atTop (𝓝 (w t.toNNReal)) :=
        (hw.tendsto _).comp h1
      have h3 : w t.toNNReal ≠ 0 := fun h ↦ hne ⟨_, h, Real.coe_toNNReal t ht.1.le⟩
      refine tendsto_const_nhds.congr' ?_
      rcases h3.lt_or_gt with h | h
      · filter_upwards [h2.eventually_lt_const h] with n hn
        rw [Set.indicator_of_notMem (by exact not_lt.2 h.le), ite_eq_right (not_lt.2 hn.le)]
      · filter_upwards [h2.eventually_const_lt h] with n hn
        rw [Set.indicator_of_mem (by exact h), ite_eq_left hn, Pi.one_apply]
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (posCount_div_eq_integral w hn).symm

/-- For a continuous path that attains its maximum over `[0, 1]` only at `t₀`, the first time of the
maximum on the grid of step `1 / n` converges to `t₀`. -/
private theorem tendsto_argMax_div (hw : Continuous w) {t₀ : ℝ≥0} (h1 : t₀ ≤ 1) (hmax : ∀ s ≤ 1, w s ≤ w t₀)
    (huniq : ∀ s ≤ 1, w s = w t₀ → s = t₀) :
    Tendsto (fun n : ℕ ↦ (argMax n (fun k ↦ w (k / n)) : ℝ≥0) / n) atTop (𝓝 t₀) := by
  have hm {k n : ℕ} (h : k ≤ n) : (k : ℝ≥0) / n ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 h) zero_le
  have hgrid : Tendsto (fun n : ℕ ↦ (⌈(t₀ : ℝ) * n⌉₊ : ℝ≥0) / n) atTop (𝓝 t₀) := by
    rw [← NNReal.tendsto_coe]
    simpa [Function.comp_def] using
      (tendsto_nat_ceil_mul_div_atTop t₀.coe_nonneg).comp tendsto_natCast_atTop_atTop
  have hval : Tendsto (fun n : ℕ ↦ w ((argMax n (fun k ↦ w (k / n)) : ℝ≥0) / n)) atTop (𝓝 (w t₀)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ((hw.tendsto _).comp hgrid) tendsto_const_nhds
      (fun n ↦ ?_) fun n ↦ hmax _ (hm (argMax_spec n _).1)
    refine (argMax_spec n fun k ↦ w (k / n)).2.2 _ (Nat.ceil_le.2 ?_)
    exact mul_le_of_le_one_left n.cast_nonneg h1
  refine (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n ↦ ⟨zero_le, hm (argMax_spec n _).1⟩) fun s hs hcl ↦ huniq s hs.2 ?_
  obtain ⟨U, hU, hUs⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  exact tendsto_nhds_unique ((hw.tendsto s).comp hUs) (hval.mono_left hU)

end Limit

/-! ### 14.16: the occupation time -/

section Occupation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

/-- Almost surely, a Brownian motion attains its maximum over `[0, 1]` at most once. -/
private theorem ae_unique_max (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s < t → t ≤ 1 → (∀ u ≤ 1, B u ω ≤ B s ω) → B t ω ≠ B s ω := by
  let d := TopologicalSpace.denseSeq ℝ≥0
  have key : ∀ᵐ ω ∂P, ∀ i j : ℕ, d i < d j →
      supOn (d j) (1 - d j) (fun t ↦ B t ω) ≠ supOn 0 (d i - 0) fun t ↦ B t ω := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_
    by_cases h : d i < d j
    · filter_upwards [ae_supOn_ne_supOn hB 1 zero_le h] with ω hω _ using hω.1
    · exact ae_of_all _ fun _ h' ↦ absurd h' h
  filter_upwards [key, hB.cont] with ω hkey hc s t hst ht hs heq
  have hD := TopologicalSpace.denseRange_denseSeq ℝ≥0
  obtain ⟨_, ⟨j, rfl⟩, hsj, hjt⟩ := hD.exists_between hst
  obtain ⟨_, ⟨i, rfl⟩, hsi, hij⟩ := hD.exists_between hsj
  have e1 : d j + (1 - d j) = 1 := add_tsub_cancel_of_le (hjt.le.trans ht)
  have e2 : 0 + (d i - 0) = d i := by rw [tsub_zero, zero_add]
  refine hkey i j hij ?_
  rw [supOn_eq_of_isMaxOn hc (s := t) (by rw [e1]; exact ⟨hjt.le, ht⟩)
      (by rw [e1]; exact fun x hx ↦ (hs x hx.2).trans_eq heq.symm),
    supOn_eq_of_isMaxOn hc (s := s) (by rw [e2]; exact ⟨zero_le, hsi.le⟩)
      (by rw [e2]; exact fun x hx ↦ hs x (hx.2.trans (hij.le.trans (hjt.le.trans ht)))), heq]

private theorem walk_add_one {n k : ℕ} (x : Fin n → ℝ) (hk : k < n) :
    walk x (k + 1) = walk x k + x ⟨k, hk⟩ := by
  have h (i : Fin n) : (if (i : ℕ) < k + 1 then x i else 0) =
      (if (i : ℕ) < k then x i else 0) + if i = ⟨k, hk⟩ then x i else 0 := by
    rcases lt_trichotomy (i : ℕ) k with h | h | h
    · simp [h, h.trans k.lt_succ_self, Fin.ext_iff, h.ne]
    · simp [h, Fin.ext_iff]
    · simp [Fin.ext_iff, h.ne', not_lt.2 h.le, not_lt.2 (Nat.succ_le_of_lt h)]
  simp only [walk, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- On the grid of step `1 / n`, the number of positive values of a Brownian motion and the first
index of the maximum have the same law. -/
private theorem map_posCount_grid (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hB0 : ∀ ω, B 0 ω = 0) (n : ℕ) :
    P.map (fun ω ↦ posCount n fun k ↦ B (k / n) ω) = P.map fun ω ↦ argMax n fun k ↦ B (k / n) ω := by
  let t : Fin (n + 1) → ℝ≥0 := fun i ↦ ((i : ℕ) : ℝ≥0) / n
  have ht : Monotone t := fun i j hij ↦ by
    have : (i : ℕ) ≤ j := hij
    simp only [t]
    gcongr
  let D : Ω → Fin n → ℝ := fun ω i ↦ B (t i.succ) ω - B (t i.castSucc) ω
  have hDm : Measurable D := measurable_pi_iff.2 fun i ↦ (hBm _).sub (hBm _)
  have hD : P.map D = Measure.pi fun _ : Fin n ↦ gaussianReal 0 ((1 : ℝ≥0) / n) := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ ((hBm _).sub (hBm _)).aemeasurable).1
      (hB.hasIndepIncrements n t ht)
    refine h1.trans (congrArg _ (funext fun i ↦ ?_))
    have h2 := (hB.hasLaw_sub (t i.succ) (t i.castSucc)).map_eq
    have hd : nndist (t i.succ).1 (t i.castSucc).1 = (1 : ℝ≥0) / n := by
      ext
      simp only [t, coe_nndist, Real.dist_eq, NNReal.val_eq_coe, Fin.val_succ, Fin.val_castSucc]
      push_cast
      rw [← sub_div, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    rw [hd] at h2
    exact h2
  have hwalk (ω : Ω) (k : ℕ) (hk : k ≤ n) : B (k / n) ω = walk (D ω) k := by
    induction k with
    | zero => rw [walk_zero, Nat.cast_zero, zero_div, hB0]
    | succ k ih =>
      rw [walk_add_one _ hk, ← ih (Nat.le_of_succ_le hk)]
      simp [D, t]
  have h1 := congrArg (Measure.map Prod.snd)
    (map_posCount_eq_map_argMax (gaussianReal 0 ((1 : ℝ≥0) / n)) n)
  have hs : Measurable fun x : Fin n → ℝ ↦ ∑ i, x i :=
    Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i
  have hN : Measurable fun x : Fin n → ℝ ↦ posCount n (walk x) :=
    (measurable_posCount n).comp (measurable_walk n)
  have hM : Measurable fun x : Fin n → ℝ ↦ argMax n (walk x) :=
    (measurable_argMax n).comp (measurable_walk n)
  rw [Measure.map_map measurable_snd (hs.prodMk hN), Measure.map_map measurable_snd (hs.prodMk hM), ← hD,
    Measure.map_map (measurable_snd.comp (hs.prodMk hN)) hDm,
    Measure.map_map (measurable_snd.comp (hs.prodMk hM)) hDm] at h1
  have e1 : (fun ω ↦ posCount n fun k ↦ B (k / n) ω) = fun ω ↦ posCount n (walk (D ω)) :=
    funext fun ω ↦ posCount_congr (hwalk ω)
  have e2 : (fun ω ↦ argMax n fun k ↦ B (k / n) ω) = fun ω ↦ argMax n (walk (D ω)) :=
    funext fun ω ↦ argMax_congr (hwalk ω)
  rw [e1, e2]
  exact h1

/-- Two almost sure limits of sequences of variables with the same laws have the same law. -/
private theorem map_eq_of_tendsto {U V : ℕ → Ω → ℝ} {X Y : Ω → ℝ} (hU : ∀ n, Measurable (U n))
    (hV : ∀ n, Measurable (V n)) (h : ∀ n, P.map (U n) = P.map (V n))
    (hX : ∀ᵐ ω ∂P, Tendsto (fun n ↦ U n ω) atTop (𝓝 (X ω)))
    (hY : ∀ᵐ ω ∂P, Tendsto (fun n ↦ V n ω) atTop (𝓝 (Y ω))) :
    AEMeasurable X P ∧ P.map X = P.map Y := by
  have hXm : AEMeasurable X P :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hU n).aemeasurable) hX
  have hYm : AEMeasurable Y P :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hV n).aemeasurable) hY
  refine ⟨hXm, ?_⟩
  have := (Measure.isProbabilityMeasure_map_iff hXm).2 ‹IsProbabilityMeasure P›
  have := (Measure.isProbabilityMeasure_map_iff hYm).2 ‹IsProbabilityMeasure P›
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have hf : Measurable f := f.continuous.measurable
  have hlim {W : ℕ → Ω → ℝ} {Z : Ω → ℝ} (hW : ∀ n, Measurable (W n))
      (hZ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ W n ω) atTop (𝓝 (Z ω))) :
      Tendsto (fun n ↦ ∫ ω, f (W n ω) ∂P) atTop (𝓝 (∫ ω, f (Z ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun n ↦ (hf.comp (hW n)).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all _ fun ω ↦ f.norm_coe_le_norm _)
      (hZ.mono fun ω hω ↦ (f.continuous.tendsto _).comp hω)
  rw [integral_map hXm hf.aestronglyMeasurable, integral_map hYm hf.aestronglyMeasurable]
  refine tendsto_nhds_unique (hlim hU hX) ((hlim hV hY).congr fun n ↦ ?_)
  rw [← integral_map (hU n).aemeasurable hf.aestronglyMeasurable, h n,
    integral_map (hV n).aemeasurable hf.aestronglyMeasurable]

/-- Almost surely, the first time of the maximum of a Brownian motion on the grid of step `1 / n`
converges to the first time of the maximum over `[0, 1]`. -/
private theorem ae_tendsto_argMax_div (hB : IsBrownianReal B P) (hBc : ∀ ω, Continuous fun t ↦ B t ω) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (argMax n (fun k ↦ B (k / n) ω) : ℝ) / n) atTop
      (𝓝 ((sInf {t : ℝ≥0 | t ≤ 1 ∧ B t ω = maxProcess B 1 ω} : ℝ≥0) : ℝ)) := by
  filter_upwards [ae_unique_max hB] with ω hω
  obtain ⟨⟨r, hr1, hr⟩, hmax⟩ := isGreatest_maxProcess (hBc ω) 1
  have hcl : IsClosed {s : ℝ≥0 | s ≤ 1 ∧ B s ω = maxProcess B 1 ω} :=
    isClosed_Iic.inter (isClosed_eq (hBc ω) continuous_const)
  have hmem := hcl.csInf_mem ⟨r, hr1, hr⟩ (OrderBot.bddBelow _)
  generalize sInf {s : ℝ≥0 | s ≤ 1 ∧ B s ω = maxProcess B 1 ω} = t₀ at hmem ⊢
  obtain ⟨g1, g2⟩ := hmem
  have hle {s : ℝ≥0} (hs : B s ω = maxProcess B 1 ω) (u : ℝ≥0) (hu : u ≤ 1) : B u ω ≤ B s ω :=
    (hmax ⟨u, hu, rfl⟩).trans_eq hs.symm
  have h : Tendsto (fun n : ℕ ↦ (argMax n (fun k ↦ B (k / n) ω) : ℝ≥0) / n) atTop (𝓝 t₀) := by
    have huniq (s : ℝ≥0) (hs1 : s ≤ 1) (hs : B s ω = B t₀ ω) : s = t₀ := ?_
    · have h := tendsto_argMax_div (w := fun t ↦ B t ω) (hBc ω) g1 (hle g2) huniq
      exact h
    rcases lt_trichotomy s t₀ with h | h | h
    · exact absurd hs.symm (hω _ _ h g1 (hle (hs.trans g2)))
    · exact h
    · exact absurd hs (hω _ _ h hs1 (hle g2))
  refine (NNReal.tendsto_coe.2 h).congr fun n ↦ ?_
  rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]

/-- On the grid of step `1 / n`, the proportion of positive values of a Brownian motion and the
first time of the maximum are measurable and have the same law. -/
private theorem map_posCount_div_grid (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hB0 : ∀ ω, B 0 ω = 0) (n : ℕ) :
    Measurable (fun ω ↦ (posCount n (fun k ↦ B (k / n) ω) : ℝ) / n) ∧
      Measurable (fun ω ↦ (argMax n (fun k ↦ B (k / n) ω) : ℝ) / n) ∧
      P.map (fun ω ↦ (posCount n (fun k ↦ B (k / n) ω) : ℝ) / n) =
        P.map fun ω ↦ (argMax n (fun k ↦ B (k / n) ω) : ℝ) / n := by
  have hdiv : Measurable fun k : ℕ ↦ (k : ℝ) / n := measurable_from_top
  have hgrid : Measurable fun ω (k : ℕ) ↦ B (k / n) ω := measurable_pi_iff.2 fun k ↦ hBm _
  have hN : Measurable fun ω ↦ posCount n fun k ↦ B (k / n) ω := (measurable_posCount n).comp hgrid
  have hM : Measurable fun ω ↦ argMax n fun k ↦ B (k / n) ω := (measurable_argMax n).comp hgrid
  have h := congrArg (Measure.map fun k : ℕ ↦ (k : ℝ) / n) (map_posCount_grid hB hBm hB0 n)
  rw [Measure.map_map hdiv hN, Measure.map_map hdiv hM] at h
  exact ⟨hdiv.comp hN, hdiv.comp hM, h⟩

/-- [kallenberg2021], Theorem 14.16 (Lévy), the time `τ₁`: the Lebesgue measure of the set of times
`t ∈ [0, 1]` with `B t > 0` has the arcsine law. -/
theorem hasLaw_volume_pos_arcsineLaw (hB : IsBrownianReal B P) :
    HasLaw (fun ω ↦ volume.real {t : unitInterval | 0 <B (unitInterval.toNNReal t) ω}) arcsineLaw P := by
  obtain ⟨Y, hYm, hYc, hY0, hYB⟩ := exists_continuous_modification hB
  have hY : IsBrownianReal Y P :=
    ⟨hB.toIsPreBrownianReal.congr fun s ↦ hYB.mono fun ω h ↦ (h s).symm, ae_of_all _ hYc⟩
  have hgrid := map_posCount_div_grid hY hYm hY0
  have hpos : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (posCount n (fun k ↦ Y (k / n) ω) : ℝ) / n) atTop
      (𝓝 (volume.real {t : unitInterval | 0 < Y (unitInterval.toNNReal t) ω})) := by
    filter_upwards [ae_volume_levelSet_eq_zero hY 0] with ω hω
    have h := tendsto_posCount_div (w := fun t ↦ Y t ω) (hYc ω) hω
    exact h
  obtain ⟨h1, h2⟩ := map_eq_of_tendsto (fun n ↦ (hgrid n).1) (fun n ↦ (hgrid n).2.1)
    (fun n ↦ (hgrid n).2.2) hpos (ae_tendsto_argMax_div hY hYc)
  have h3 : HasLaw (fun ω ↦ volume.real {t : unitInterval | 0 < Y (unitInterval.toNNReal t) ω})
      arcsineLaw P := ⟨h1, h2.trans (hasLaw_sInf_eq_maxProcess_arcsineLaw hY).map_eq⟩
  refine h3.congr ?_
  filter_upwards [hYB] with ω h
  simp only [h]

end Occupation

end Kallenberg.Internal.Brownian
