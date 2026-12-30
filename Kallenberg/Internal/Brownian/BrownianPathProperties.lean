/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LimitTheorems.Series
public import Kallenberg.Brownian.Definitions
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! # Auxiliary results ([kallenberg2021], 14.8–14.10)

Results of Chapter 14 that proofs of Chapters 11 to 13 use.

* 14.8: Fubini for the set where grid approximations of the path converge to the level.
* 14.9: the variance of the sum of squared increments; for nested partitions, the reflection of the
  path at a partition point shows that the sums, read from fine to coarse, form a martingale, and
  the maximal inequality is applied to finitely many partitions at a time.
* 14.10: a time of Hölder continuity forces a block of small successive increments on every fine
  grid. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Asymptotics ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.Brownian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### 14.10: no point of Hölder continuity of order above `1 / 2` -/

private lemma gaussianReal_Icc_le {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    gaussianReal 0 v (Set.Icc (-a) a) ≤ ENNReal.ofReal (2 * a / √v) := by
  have hv' : (0 : ℝ) < v := by positivity
  have hs : (0 : ℝ) < √v := Real.sqrt_pos.2 hv'
  have hpdf (x : ℝ) : gaussianPDF 0 v x ≤ ENNReal.ofReal (√v)⁻¹ := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal_def]
    have h1 : Real.exp (-(x - 0) ^ 2 / (2 * v)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x - 0)]) (by positivity)
    have h2 : (√(2 * Real.pi * v))⁻¹ ≤ (√v)⁻¹ := by
      refine inv_anti₀ hs (Real.sqrt_le_sqrt ?_)
      nlinarith [mul_nonneg hv'.le (sub_nonneg.2 Real.two_le_pi)]
    exact (mul_le_of_le_one_right (by positivity) h1).trans h2
  rw [gaussianReal_apply 0 hv]
  calc _ ≤ ∫⁻ _ in Set.Icc (-a) a, ENNReal.ofReal (√v)⁻¹ := lintegral_mono fun x ↦ hpdf x
    _ = ENNReal.ofReal (2 * a / √v) := by
      rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

private lemma measure_block_le {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {h : ℝ≥0}
    (hh : h ≠ 0) (i m : ℕ) (a : ℝ) :
    P {ω | ∀ j : Fin m, |B ((i + j + 1 : ℕ) * h) ω - B ((i + j : ℕ) * h) ω| ≤ a} ≤
      ENNReal.ofReal (2 * a / √h) ^ m := by
  let t : Fin (m + 1) → ℝ≥0 := fun j ↦ ((i + j : ℕ) : ℝ≥0) * h
  have ht : Monotone t := fun j k hjk ↦ by
    have : (j : ℕ) ≤ k := hjk
    simp only [t]
    gcongr
  have hind := hB.hasIndepIncrements m t ht
  have hset : {ω | ∀ j : Fin m, |B ((i + j + 1 : ℕ) * h) ω - B ((i + j : ℕ) * h) ω| ≤ a} =
      ⋂ j : Fin m, (fun ω ↦ B (t j.succ) ω - B (t j.castSucc) ω) ⁻¹' Set.Icc (-a) a := by
    ext ω
    simp [t, abs_le, add_assoc]
  rw [hset, hind.meas_iInter fun j ↦ ⟨_, measurableSet_Icc, rfl⟩]
  refine (Finset.prod_le_prod (g := fun _ ↦ ENNReal.ofReal (2 * a / √h)) fun j _ ↦ ?_).trans
    (by simp)
  have hlaw := hB.hasLaw_sub (t j.succ) (t j.castSucc)
  have hd : nndist (t j.succ).1 (t j.castSucc).1 = h := by
    ext
    simp only [t, coe_nndist, Real.dist_eq, NNReal.val_eq_coe, Fin.val_succ, Fin.val_castSucc]
    push_cast
    rw [show ((i : ℝ) + (j + 1)) * h - (i + j) * h = h by ring, abs_of_nonneg h.coe_nonneg]
  rw [hd] at hlaw
  have := hlaw.measure_eq (p := fun x ↦ x ∈ Set.Icc (-a) a) measurableSet_Icc
  exact this.le.trans (gaussianReal_Icc_le hh a)

private lemma measure_eventually_mem_eq_zero {E : ℕ → Set Ω}
    (h : Tendsto (fun n ↦ P (E n)) atTop (𝓝 0)) : P {ω | ∀ᶠ n in atTop, ω ∈ E n} = 0 := by
  have : {ω | ∀ᶠ n in atTop, ω ∈ E n} = ⋃ N, {ω | ∀ n ≥ N, ω ∈ E n} := by
    ext ω
    simp [eventually_atTop]
  rw [this, measure_iUnion_null_iff]
  intro N
  refine le_antisymm (ge_of_tendsto h ?_) zero_le
  filter_upwards [eventually_ge_atTop N] with n hn
  exact measure_mono fun ω hω ↦ hω n hn

/-- The event that, in the grid of step `1 / n`, some block of `m` successive increments starting
before time `M` has all its increments bounded by `M n ^ (-p)`. -/
private def smallBlock (B : ℝ≥0 → Ω → ℝ) (p : ℝ) (m M n : ℕ) : Set Ω :=
  ⋃ i ∈ Finset.range (M * n + 1), {ω | ∀ j : Fin m,
    |B ((i + j + 1 : ℕ) * (n : ℝ≥0)⁻¹) ω - B ((i + j : ℕ) * (n : ℝ≥0)⁻¹) ω| ≤ M * (n : ℝ) ^ (-p)}

private lemma tendsto_measure_smallBlock {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {p : ℝ}
    {m : ℕ} (hm : 1 < m * (p - 1 / 2)) (M : ℕ) :
    Tendsto (fun n ↦ P (smallBlock B p m M n)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
      ((M + 1) * (2 * M) ^ m * (n : ℝ) ^ (-(m * (p - 1 / 2) - 1)))) atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (y := m * (p - 1 / 2) - 1) (by linarith)).comp
      tendsto_natCast_atTop_atTop).const_mul (((M : ℝ) + 1) * (2 * M) ^ m)
    simpa using ENNReal.tendsto_ofReal h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : ((n : ℝ≥0)⁻¹) ≠ 0 := by
    have : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    exact inv_ne_zero this
  have hq : 2 * (M * (n : ℝ) ^ (-p)) / √((n : ℝ≥0)⁻¹ : ℝ≥0) = 2 * M * (n : ℝ) ^ (-(p - 1 / 2)) := by
    rw [NNReal.coe_inv, NNReal.coe_natCast, Real.sqrt_inv, div_inv_eq_mul, Real.sqrt_eq_rpow,
      show -(p - 1 / 2) = -p + 1 / 2 by ring, Real.rpow_add hn0]
    ring
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ measure_block_le hB hne i m _).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hq, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : ((n : ℝ) ^ (-(p - 1 / 2))) ^ m = (n : ℝ) ^ (-(m * (p - 1 / 2))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    congr 1
    ring
  have h3 : (n : ℝ) ^ (-(m * (p - 1 / 2) - 1)) = n * (n : ℝ) ^ (-(m * (p - 1 / 2))) := by
    rw [show -(m * (p - 1 / 2) - 1) = 1 + -(m * (p - 1 / 2)) by ring, Real.rpow_add hn0,
      Real.rpow_one]
  rw [mul_pow, h2, h3]
  push_cast
  have h4 : ((M : ℝ) * n + 1) ≤ (M + 1) * n := by nlinarith
  calc _ ≤ ((M : ℝ) + 1) * n * ((2 * M) ^ m * (n : ℝ) ^ (-(m * (p - 1 / 2)))) := by gcongr
    _ = _ := by ring

private lemma eventually_mem_smallBlock {B : ℝ≥0 → Ω → ℝ} {p : ℝ} (hp : 0 < p) (m : ℕ) {ω : Ω}
    {t : ℝ≥0} (h : (fun s : ℝ≥0 ↦ B s ω - B t ω) =O[𝓝 t] fun s : ℝ≥0 ↦ |(s : ℝ) - t| ^ p) :
    ∃ M : ℕ, ∀ᶠ n in atTop, ω ∈ smallBlock B p m M n := by
  obtain ⟨C, hC, hO⟩ := h.exists_pos
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hO.bound
  obtain ⟨M, hM⟩ := exists_nat_ge (max (t : ℝ) (2 * (C * (m + 1 : ℝ) ^ p)))
  have hMt : (t : ℝ) ≤ M := (le_max_left _ _).trans hM
  have hMC : 2 * (C * (m + 1 : ℝ) ^ p) ≤ M := (le_max_right _ _).trans hM
  refine ⟨M, ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ ((m : ℝ) + 1) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  filter_upwards [hlim.eventually_lt_const hδ, eventually_ge_atTop 1] with n hnδ hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hfl : (⌊(t : ℝ) * n⌋₊ : ℝ) ≤ t * n := Nat.floor_le (by positivity)
  have hfl' : (t : ℝ) * n < ⌊(t : ℝ) * n⌋₊ + 1 := Nat.lt_floor_add_one _
  have key (j : ℕ) (hj : j ≤ m) :
      |B ((⌊(t : ℝ) * n⌋₊ + j : ℕ) * (n : ℝ≥0)⁻¹) ω - B t ω| ≤
        C * (m + 1 : ℝ) ^ p * (n : ℝ) ^ (-p) := by
    have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
    have hd : |(((⌊(t : ℝ) * n⌋₊ + j : ℕ) * (n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) - t| ≤ ((m : ℝ) + 1) / n := by
      push_cast
      rw [show ((⌊(t : ℝ) * n⌋₊ : ℝ) + j) * (n : ℝ)⁻¹ - t =
        ((⌊(t : ℝ) * n⌋₊ : ℝ) + j - t * n) / n by field_simp, abs_div, abs_of_pos hn0]
      gcongr
      rw [abs_le]
      have : (0 : ℝ) ≤ j := by positivity
      constructor <;> linarith
    have hb := hball (y := (⌊(t : ℝ) * n⌋₊ + j : ℕ) * (n : ℝ≥0)⁻¹)
      (by rw [NNReal.dist_eq]; exact hd.trans_lt hnδ)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hb
    calc _ ≤ _ := hb
      _ ≤ C * (((m : ℝ) + 1) / n) ^ p := by gcongr
      _ = _ := by
        rw [Real.div_rpow (by positivity) hn0.le, Real.rpow_neg hn0.le]
        ring
  simp only [smallBlock, Set.mem_iUnion, Finset.mem_range]
  refine ⟨⌊(t : ℝ) * n⌋₊, ?_, fun j ↦ ?_⟩
  · refine Nat.lt_succ_of_le (Nat.floor_le_of_le ?_)
    push_cast
    gcongr
  · have h1 := key (j + 1) (by omega)
    have h2 := key j (by omega)
    rw [abs_sub_comm] at h2
    calc _ ≤ _ := abs_sub_le _ (B t ω) _
      _ ≤ 2 * (C * (m + 1 : ℝ) ^ p) * (n : ℝ) ^ (-p) := by
        rw [abs_sub_comm (B t ω)]
        rw [abs_sub_comm] at h2
        rw [← add_assoc] at h1
        linarith
      _ ≤ _ := by gcongr

/-- [kallenberg2021], Proposition 14.10 (i) (Paley, Wiener, Zygmund): for a fixed `p > 1/2`, almost
surely, there is no time `t ≥ 0` at which the path is Hölder continuous of order `p`. The null set
may depend on `p`, not on `t`. -/
theorem ae_forall_not_isBigO_rpow [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {p : ℝ} (hp : 1 / 2 < p) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ¬ (fun s : ℝ≥0 ↦ B s ω - B t ω) =O[𝓝 t] fun s : ℝ≥0 ↦ |(s : ℝ) - t| ^ p := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (p - 1 / 2))
  have hm' : 1 < m * (p - 1 / 2) := by rwa [div_lt_iff₀ (by linarith)] at hm
  have hnull (M : ℕ) : ∀ᵐ ω ∂P, ¬ ∀ᶠ n in atTop, ω ∈ smallBlock B p m M n := by
    rw [ae_iff]
    simpa using measure_eventually_mem_eq_zero
      (tendsto_measure_smallBlock hB.toIsPreBrownianReal hm' M)
  filter_upwards [ae_all_iff.2 hnull] with ω hω t ht
  obtain ⟨M, hM⟩ := eventually_mem_smallBlock (by linarith) m ht
  exact hω M hM

/-- [kallenberg2021], Proposition 14.10 (ii) (Paley, Wiener, Zygmund): almost surely, there is no
time `t ≥ 0` at which the path is differentiable; the derivative at `0` is one-sided. -/
theorem ae_forall_not_differentiableWithinAt [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ¬ DifferentiableWithinAt ℝ (fun s : ℝ ↦ B s.toNNReal ω) (Set.Ici 0) (t : ℝ) := by
  filter_upwards [ae_forall_not_isBigO_rpow hB (p := 1) (by norm_num)] with ω hω t ht
  refine hω t ?_
  have hc : Tendsto (fun s : ℝ≥0 ↦ (s : ℝ)) (𝓝 t) (𝓝[Set.Ici 0] (t : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨NNReal.continuous_coe.tendsto t,
      Eventually.of_forall fun s ↦ s.coe_nonneg⟩
  have h1 := ht.isBigO_sub.comp_tendsto hc
  simpa [Function.comp_def] using h1.norm_right

/-! ### 14.8: level sets -/

private lemma measurable_gridApprox {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ t, Measurable (Y t)) (n : ℕ) :
    Measurable fun z : Ω × ℝ ↦ Y ((⌊z.2 * n⌋₊ : ℝ≥0) / n) z.1 := by
  have h1 : Measurable fun z : Ω × ℕ ↦ Y ((z.2 : ℝ≥0) / n) z.1 := by
    refine measurable_from_prod_countable_left fun k ↦ ?_
    exact hY ((k : ℝ≥0) / n)
  have h2 : Measurable fun z : Ω × ℝ ↦ (z.1, ⌊z.2 * n⌋₊) :=
    measurable_fst.prodMk (Nat.measurable_floor.comp (measurable_snd.mul_const (n : ℝ)))
  exact h1.comp h2

/-- [kallenberg2021], Lemma 14.8, for a Brownian motion: for each level `u`, almost surely, the set
of times `t ≥ 0` with `B t = u` has Lebesgue measure `0`. The null set may depend on `u`. -/
theorem ae_volume_levelSet_eq_zero [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (u : ℝ) :
    ∀ᵐ ω ∂P, volume ((fun t : ℝ≥0 ↦ (t : ℝ)) '' {t | B t ω = u}) = 0 := by
  let Y : ℝ≥0 → Ω → ℝ := fun t ↦ (hB.aemeasurable t).mk
  have hY (t : ℝ≥0) : Measurable (Y t) := (hB.aemeasurable t).measurable_mk
  have hYB (t : ℝ≥0) : B t =ᵐ[P] Y t := (hB.aemeasurable t).ae_eq_mk
  let F : ℕ → Ω × ℝ → ℝ := fun n z ↦ Y ((⌊z.2 * n⌋₊ : ℝ≥0) / n) z.1
  have hF (n : ℕ) : Measurable (F n) := measurable_gridApprox hY n
  have hgrid : ∀ᵐ ω ∂P, ∀ q : ℕ × ℕ, B ((q.1 : ℝ≥0) / q.2) ω = Y ((q.1 : ℝ≥0) / q.2) ω :=
    ae_all_iff.2 fun q ↦ hYB _
  have hconv : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Tendsto (fun n ↦ F n (ω, t)) atTop (𝓝 (B t ω)) := by
    filter_upwards [hgrid, hB.cont] with ω h1 h2 t
    have h3 : Tendsto (fun n : ℕ ↦ (⌊(t : ℝ) * n⌋₊ : ℝ≥0) / n) atTop (𝓝 t) := by
      rw [← NNReal.tendsto_coe]
      simpa [Function.comp_def] using
        (tendsto_nat_floor_mul_div_atTop t.coe_nonneg).comp tendsto_natCast_atTop_atTop
    refine ((h2.tendsto t).comp h3).congr fun n ↦ ?_
    exact h1 (⌊(t : ℝ) * n⌋₊, n)
  let E : Set (Ω × ℝ) := {z | Tendsto (fun n ↦ F n z) atTop (𝓝 u)}
  have hE : MeasurableSet E := measurableSet_tendsto _ hF
  have hnull : P.prod (volume.restrict (Set.Ioi (0 : ℝ))) E = 0 := by
    rw [Measure.prod_apply_symm hE, lintegral_eq_zero_iff (measurable_measure_prodMk_right hE)]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0 : ℝ) < x := hx
    have hv : x.toNNReal ≠ 0 := by simpa using hx0
    have hlaw := hB.hasLaw_eval x.toNNReal
    have := nullSingletonClass_gaussianReal (μ := 0) hv
    have h0 : ∀ᵐ ω ∂P, B x.toNNReal ω ≠ u := by
      rw [ae_iff]
      simpa using (hlaw.measure_eq (p := fun y ↦ y = u) (measurableSet_singleton u)).trans
        (measure_singleton u)
    have h1 : ∀ᵐ ω ∂P, ω ∉ (fun ω ↦ (ω, x)) ⁻¹' E := by
      filter_upwards [hconv, h0] with ω h2 h3 h4
      have h5 := h2 x.toNNReal
      rw [Real.coe_toNNReal x hx0.le] at h5
      exact h3 (tendsto_nhds_unique h5 h4)
    have h6 := ae_iff.1 h1
    simp only [not_not] at h6
    exact h6
  filter_upwards [Measure.measure_ae_null_of_prod_null hnull, hconv] with ω h1 h2
  have h1' : volume (Prod.mk ω ⁻¹' E ∩ Set.Ioi 0) = 0 := by
    rw [← Measure.restrict_apply' measurableSet_Ioi]
    exact h1
  refine measure_mono_null (t := {0} ∪ (Prod.mk ω ⁻¹' E ∩ Set.Ioi 0)) ?_
    (measure_union_null (by simp) h1')
  rintro _ ⟨t, ht, rfl⟩
  rcases eq_or_ne t 0 with rfl | h0
  · simp
  · refine Or.inr ⟨?_, by simpa using pos_of_ne_zero h0⟩
    have := h2 t
    rw [show B t ω = u from ht] at this
    exact this

/-! ### 14.9: algebra of the sums of squared increments -/

/-- The sum of the squared increments of the path `b` along the partition `t`. -/
private noncomputable def sqSum {k : ℕ} (t : Fin (k + 1) → ℝ≥0) (b : ℝ≥0 → ℝ) : ℝ :=
  ∑ j : Fin k, (b (t j.succ) - b (t j.castSucc)) ^ 2

private lemma sum_succ_sub_castSucc {k : ℕ} (g : Fin (k + 1) → ℝ) :
    ∑ j : Fin k, (g j.succ - g j.castSucc) = g (Fin.last k) - g 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih fun i ↦ g i.castSucc
    simp only [Fin.succ_castSucc, h, Fin.succ_last, Fin.castSucc_zero]
    ring

private lemma sum_ite_lt_sub {l : ℕ} {q : Fin (l + 1) → ℝ≥0} (hq : StrictMono q) (f : ℝ≥0 → ℝ)
    {a : ℝ≥0} (ha : a ∈ Set.range q) :
    ∑ j : Fin l, (if q j.castSucc < a then (1 : ℝ) else 0) * (f (q j.succ) - f (q j.castSucc)) =
      f a - f (q 0) := by
  obtain ⟨i, rfl⟩ := ha
  have h := sum_succ_sub_castSucc fun j ↦ f (q (min j i))
  simp only [min_eq_right (Fin.le_last i), min_eq_left (Fin.zero_le i)] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.castSucc < i
  · have h1 : j.succ ≤ i := Fin.castSucc_lt_iff_succ_le.1 hj
    rw [ite_eq_left (hq hj), min_eq_left h1, min_eq_left hj.le, one_mul]
  · have h1 : i ≤ j.castSucc := not_lt.1 hj
    have h2 : i ≤ j.succ := h1.trans (Fin.castSucc_lt_succ).le
    rw [ite_eq_right (by simpa using hq.monotone h1), min_eq_right h1, min_eq_right h2]
    simp

/-- If the increments along the finer partition `q` are orthogonal, the squared increments along the
coarser partition `p` and along `q` have the same integral. -/
private lemma integral_sqSum_eq {μ : Measure Ω} {k l : ℕ} {p : Fin (k + 1) → ℝ≥0}
    {q : Fin (l + 1) → ℝ≥0} (hp : Monotone p) (hq : StrictMono q) (h0 : p 0 = q 0)
    (hlast : p (Fin.last k) = q (Fin.last l)) (hsub : Set.range p ⊆ Set.range q)
    {X : ℝ≥0 → Ω → ℝ}
    (hint : ∀ i j : Fin l, Integrable (fun ω ↦ (X (q i.succ) ω - X (q i.castSucc) ω) *
      (X (q j.succ) ω - X (q j.castSucc) ω)) μ)
    (horth : ∀ i j : Fin l, i ≠ j → ∫ ω, (X (q i.succ) ω - X (q i.castSucc) ω) *
      (X (q j.succ) ω - X (q j.castSucc) ω) ∂μ = 0) :
    ∫ ω, sqSum p (X · ω) ∂μ = ∫ ω, sqSum q (X · ω) ∂μ := by
  let e (x a : ℝ≥0) : ℝ := if x < a then 1 else 0
  let c (i : Fin k) (j : Fin l) : ℝ :=
    e (q j.castSucc) (p i.succ) - e (q j.castSucc) (p i.castSucc)
  let Y (j : Fin l) (ω : Ω) : ℝ := X (q j.succ) ω - X (q j.castSucc) ω
  have hcc (i : Fin k) (j : Fin l) : c i j * c i j = c i j := by
    have h1 : p i.castSucc ≤ p i.succ := hp (Fin.castSucc_lt_succ).le
    simp only [c, e]
    split_ifs with h2 h3 h3
    · simp
    · simp
    · exact absurd (h3.trans_le h1) h2
    · simp
  have hc1 (j : Fin l) : ∑ i, c i j = 1 := by
    have h1 := sum_succ_sub_castSucc fun i ↦ e (q j.castSucc) (p i)
    have h2 : q j.castSucc < p (Fin.last k) := hlast ▸ hq (Fin.castSucc_lt_last j)
    have h3 : ¬ q j.castSucc < p 0 := by
      rw [h0]
      exact not_lt.2 (hq.monotone (Fin.zero_le _))
    simp only [e, ite_eq_left h2, ite_eq_right h3, sub_zero] at h1
    exact h1
  have hinc (i : Fin k) (ω : Ω) : X (p i.succ) ω - X (p i.castSucc) ω = ∑ j, c i j * Y j ω := by
    have h1 := sum_ite_lt_sub hq (X · ω) (hsub ⟨i.succ, rfl⟩)
    have h2 := sum_ite_lt_sub hq (X · ω) (hsub ⟨i.castSucc, rfl⟩)
    simp only [c, sub_mul, Finset.sum_sub_distrib, e, Y]
    rw [h1, h2]
    ring
  have hexp (ω : Ω) : sqSum p (X · ω) =
      ∑ i, ∑ j, ∑ j', c i j * c i j' * (Y j ω * Y j' ω) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hinc i ω, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    ring
  have hI (i : Fin k) (j j' : Fin l) :
      Integrable (fun ω ↦ c i j * c i j' * (Y j ω * Y j' ω)) μ := (hint j j').const_mul _
  calc ∫ ω, sqSum p (X · ω) ∂μ
      = ∑ i, ∑ j, ∑ j', c i j * c i j' * ∫ ω, Y j ω * Y j' ω ∂μ := by
        simp_rw [hexp]
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
          integrable_finsetSum _ fun j' _ ↦ hI i j j']
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun j' _ ↦ hI i j j']
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_finsetSum _ fun j' _ ↦ hI i j j']
        exact Finset.sum_congr rfl fun j' _ ↦ integral_const_mul _ _
    _ = ∑ i, ∑ j, c i j * ∫ ω, Y j ω * Y j ω ∂μ := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by rw [horth j j' hj'.symm, mul_zero])
          (by simp), hcc]
    _ = ∑ j, ∫ ω, Y j ω * Y j ω ∂μ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_mul, hc1, one_mul]
    _ = ∫ ω, sqSum q (X · ω) ∂μ := by
        rw [← integral_finsetSum _ fun j _ ↦ hint j j]
        simp only [sqSum, sq]

/-! ### 14.9: reflection of the path at a fixed time -/

/-- The path `b` reflected at time `s`. -/
private noncomputable def reflectAt (s : ℝ≥0) (b : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  if t ≤ s then b t else 2 * b s - b t

private lemma reflectAt_of_le {s t : ℝ≥0} (b : ℝ≥0 → ℝ) (h : t ≤ s) : reflectAt s b t = b t :=
  ite_eq_left h

private lemma reflectAt_of_ge {s t : ℝ≥0} (b : ℝ≥0 → ℝ) (h : s ≤ t) :
    reflectAt s b t = 2 * b s - b t := by
  rcases h.eq_or_lt with rfl | h
  · rw [reflectAt_of_le b le_rfl]
    ring
  · exact ite_eq_right (not_le.2 h)

private lemma sqSum_reflectAt {k : ℕ} {t : Fin (k + 1) → ℝ≥0} (ht : StrictMono t) {s : ℝ≥0}
    (hs : s ∈ Set.range t) (b : ℝ≥0 → ℝ) : sqSum t (reflectAt s b) = sqSum t b := by
  obtain ⟨i, rfl⟩ := hs
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.castSucc ≤ j.succ := (Fin.castSucc_lt_succ).le
  rcases le_or_gt i j.castSucc with h | h
  · rw [reflectAt_of_ge b (ht.monotone h), reflectAt_of_ge b (ht.monotone (h.trans hj))]
    ring
  · have h1 : j.succ ≤ i := Fin.castSucc_lt_iff_succ_le.1 h
    rw [reflectAt_of_le b (ht.monotone h1), reflectAt_of_le b (ht.monotone h.le)]

private lemma measurable_reflectAt (s : ℝ≥0) : Measurable (reflectAt s) := by
  refine measurable_pi_iff.2 fun t ↦ ?_
  by_cases h : t ≤ s
  · simpa only [reflectAt, ite_eq_left h] using measurable_pi_apply t
  · simp only [reflectAt, ite_eq_right h]
    fun_prop

private lemma measurable_sqSum {k : ℕ} (t : Fin (k + 1) → ℝ≥0) : Measurable (sqSum t) := by
  unfold sqSum
  fun_prop

/-- A pre-Brownian motion reflected at a fixed time is a pre-Brownian motion. -/
private lemma isPreBrownianReal_reflectAt {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (s : ℝ≥0) : IsPreBrownianReal (fun t ω ↦ reflectAt s (B · ω) t) P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hL (t : ℝ≥0) : MemLp (B t) 2 P := (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hL2 : MemLp (fun ω ↦ 2 * B s ω) 2 P := (hL s).const_mul 2
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ (fun t ↦ ?_) fun u v huv ↦ ?_
  · refine hB.isGaussianProcess.of_isGaussianProcess fun t ↦ ?_
    by_cases h : t ≤ s
    · exact ⟨{t}, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨t, by simp⟩, fun ω ↦ by
        simp [reflectAt, h]⟩
    · exact ⟨{s, t}, (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨s, by simp⟩ -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨t, by simp⟩, fun ω ↦ by
        simp [reflectAt, h]⟩
  · by_cases h : t ≤ s
    · simpa only [reflectAt, ite_eq_left h] using hB.integral_eval t
    · simp only [reflectAt, ite_eq_right h]
      rw [integral_sub ((hB.integrable_eval s).const_mul 2) (hB.integrable_eval t),
        integral_const_mul, hB.integral_eval, hB.integral_eval]
      simp
  · by_cases hv : v ≤ s
    · simp only [reflectAt, ite_eq_left hv, ite_eq_left (huv.trans hv)]
      rw [hB.covariance_fun_eval, min_eq_left huv]
    · have hsv : s ≤ v := (not_le.1 hv).le
      by_cases hu : u ≤ s
      · simp only [reflectAt, ite_eq_right hv, ite_eq_left hu]
        rw [covariance_fun_sub_right (hL u) hL2 (hL v), covariance_const_mul_right,
          hB.covariance_fun_eval, hB.covariance_fun_eval, min_eq_left hu, min_eq_left huv]
        ring
      · have hsu : s ≤ u := (not_le.1 hu).le
        simp only [reflectAt, ite_eq_right hv, ite_eq_right hu]
        have hd : MemLp (fun ω ↦ 2 * B s ω - B v ω) 2 P := hL2.sub (hL v)
        rw [covariance_fun_sub_left hL2 (hL u) hd,
          covariance_fun_sub_right hL2 hL2 (hL v), covariance_fun_sub_right (hL u) hL2 (hL v),
          covariance_const_mul_right, covariance_const_mul_right, covariance_const_mul_left,
          covariance_const_mul_left]
        simp only [hB.covariance_fun_eval, min_self, min_eq_left hsv, min_eq_right hsu,
          min_eq_left huv]
        ring

private lemma integral_comp_reflectAt {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (s : ℝ≥0) {G : (ℝ≥0 → ℝ) → ℝ} (hG : Measurable G) :
    ∫ ω, G (reflectAt s (B · ω)) ∂P = ∫ ω, G (B · ω) ∂P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have h1 : Measurable fun ω ↦ (B · ω) := measurable_pi_iff.2 hm
  have h2 : Measurable fun ω ↦ reflectAt s (B · ω) := (measurable_reflectAt s).comp h1
  have h3 : P.map (fun ω ↦ (B · ω)) = P.map fun ω ↦ reflectAt s (B · ω) :=
    (map_eq_iff_forall_finset_map_restrict_eq (Y := fun t ω ↦ reflectAt s (B · ω) t)
      h1.aemeasurable h2.aemeasurable).2 fun J ↦
        (hB.hasLaw J).map_eq.trans ((isPreBrownianReal_reflectAt hB s).hasLaw J).map_eq.symm
  rw [← integral_map h1.aemeasurable hG.aestronglyMeasurable, h3,
    integral_map h2.aemeasurable hG.aestronglyMeasurable]

/-- Products of increments over distinct intervals of a partition `q` are orthogonal to every event
that depends only on the squared increments along partitions finer than `q`. -/
private lemma setIntegral_mul_increment_eq_zero {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) {k : ℕ → ℕ} {t : (n : ℕ) → Fin (k n + 1) → ℝ≥0}
    (hmono : ∀ n, StrictMono (t n)) {l : ℕ} {q : Fin (l + 1) → ℝ≥0} (hq : StrictMono q)
    (hsub : ∀ n, Set.range q ⊆ Set.range (t n)) {C : Set (ℕ → ℝ)} (hC : MeasurableSet C)
    {i j : Fin l} (hij : i ≠ j) :
    ∫ ω in (fun ω n ↦ sqSum (t n) (B · ω)) ⁻¹' C, (B (q i.succ) ω - B (q i.castSucc) ω) *
      (B (q j.succ) ω - B (q j.castSucc) ω) ∂P = 0 := by
  wlog h : i < j generalizing i j
  · rw [← this hij.symm (lt_of_le_of_ne (not_lt.1 h) hij.symm)]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
  let W : (ℝ≥0 → ℝ) → ℕ → ℝ := fun b n ↦ sqSum (t n) b
  have hW : Measurable W := measurable_pi_iff.2 fun n ↦ measurable_sqSum (t n)
  let G : (ℝ≥0 → ℝ) → ℝ := (W ⁻¹' C).indicator fun b ↦
    (b (q i.succ) - b (q i.castSucc)) * (b (q j.succ) - b (q j.castSucc))
  have hG : Measurable G := Measurable.indicator (by fun_prop) (hW hC)
  let s := q j.castSucc
  have hWs (b : ℝ≥0 → ℝ) : W (reflectAt s b) = W b :=
    funext fun n ↦ sqSum_reflectAt (hmono n) (hsub n ⟨_, rfl⟩) b
  have hGs (b : ℝ≥0 → ℝ) : G (reflectAt s b) = - G b := by
    have h1 : i.succ ≤ j.castSucc := Fin.castSucc_lt_iff_succ_le.1 (Fin.castSucc_lt_castSucc_iff.2 h)
    have h2 : i.castSucc ≤ j.castSucc := (Fin.castSucc_lt_castSucc_iff.2 h).le
    have h3 : j.castSucc ≤ j.succ := (Fin.castSucc_lt_succ).le
    by_cases hb : W b ∈ C
    · have hb' : W (reflectAt s b) ∈ C := by rwa [hWs]
      simp only [G]
      rw [Set.indicator_of_mem (show reflectAt s b ∈ W ⁻¹' C from hb'),
        Set.indicator_of_mem (show b ∈ W ⁻¹' C from hb),
        reflectAt_of_le b (hq.monotone h1), reflectAt_of_le b (hq.monotone h2),
        reflectAt_of_ge b (hq.monotone h3), reflectAt_of_le b (le_refl s)]
      ring
    · have hb' : W (reflectAt s b) ∉ C := by rwa [hWs]
      simp only [G]
      rw [Set.indicator_of_notMem (show reflectAt s b ∉ W ⁻¹' C from hb'),
        Set.indicator_of_notMem (show b ∉ W ⁻¹' C from hb), neg_zero]
  have hBm : Measurable fun ω ↦ (B · ω) := measurable_pi_iff.2 hm
  have h0 := integral_comp_reflectAt hB hm s hG
  simp only [hGs, integral_neg] at h0
  have hS : MeasurableSet ((fun ω n ↦ sqSum (t n) (B · ω)) ⁻¹' C) := (hW.comp hBm) hC
  rw [← integral_indicator hS]
  have h4 : ∫ ω, G (B · ω) ∂P = 0 := by linarith
  exact h4

/-! ### 14.9: second moments and convergence in `L²` -/

private lemma hasLaw_increment {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {s t : ℝ≥0}
    (h : s ≤ t) : HasLaw (fun ω ↦ B t ω - B s ω) (gaussianReal 0 (t - s)) P := by
  have h1 := hB.hasLaw_sub t s
  have h2 : nndist t.1 s.1 = t - s := by
    ext
    rw [coe_nndist, NNReal.coe_sub h, Real.dist_eq]
    exact abs_of_nonneg (sub_nonneg.2 h)
  rw [h2] at h1
  exact h1

private lemma memLp_sq_gaussianReal (v : ℝ≥0) :
    MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 v) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  have h := (memLp_id_gaussianReal' (μ := 0) (v := v) ((4 : ℕ) : ℝ≥0∞) (by simp)).integrable_norm_pow
    (by norm_num)
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  simp only [id, Real.norm_eq_abs]
  rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]

private lemma integral_sq_gaussianReal (v : ℝ≥0) : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
  have h := variance_of_integral_eq_zero (μ := gaussianReal 0 v) (X := id) aemeasurable_id
    (by simp)
  rw [variance_id_gaussianReal] at h
  exact h.symm

private lemma integral_pow_four_gaussianReal (v : ℝ≥0) :
    ∫ x, (x ^ 2) ^ 2 ∂gaussianReal 0 v = v ^ 2 * ∫ x, (x ^ 2) ^ 2 ∂gaussianReal 0 1 := by
  have h1 : gaussianReal 0 v = (gaussianReal 0 1).map (√(v : ℝ) * ·) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp
  rw [h1, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [mul_pow, Real.sq_sqrt v.coe_nonneg]

private lemma memLp_sqSum_sub {B : ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal B P) {k : ℕ} {t : Fin (k + 1) → ℝ≥0} (ht : StrictMono t) (a : ℝ) :
    MemLp (fun ω ↦ sqSum t (B · ω) - a) 2 P := by
  refine MemLp.sub (memLp_finsetSum _ fun j _ ↦ ?_) (memLp_const a)
  exact (hasLaw_increment hB (ht.monotone (Fin.castSucc_lt_succ (i := j)).le)).memLp_comp
    (memLp_sq_gaussianReal _)

private lemma integral_sq_sqSum_sub_le {B : ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal B P) {T : ℝ≥0} {k : ℕ} {t : Fin (k + 1) → ℝ≥0} (ht : StrictMono t)
    (h0 : t 0 = 0) (hlast : t (Fin.last k) = T) :
    ∫ ω, (sqSum t (B · ω) - T) ^ 2 ∂P ≤ (∫ x, (x ^ 2) ^ 2 ∂gaussianReal 0 1) * T *
      (Finset.univ.sup fun j : Fin k ↦ t j.succ - t j.castSucc : ℝ≥0) := by
  set M : ℝ≥0 := Finset.univ.sup fun j : Fin k ↦ t j.succ - t j.castSucc
  set K : ℝ := ∫ x, (x ^ 2) ^ 2 ∂gaussianReal 0 1
  have hK : 0 ≤ K := integral_nonneg fun x ↦ sq_nonneg _
  let X : Fin k → Ω → ℝ := fun j ω ↦ (B (t j.succ) ω - B (t j.castSucc) ω) ^ 2
  have hle (j : Fin k) : t j.castSucc ≤ t j.succ := ht.monotone (Fin.castSucc_lt_succ).le
  have hlaw (j : Fin k) := hasLaw_increment hB (hle j)
  have hX (j : Fin k) : MemLp (X j) 2 P := (hlaw j).memLp_comp (memLp_sq_gaussianReal _)
  have hsum : ∑ j : Fin k, ((t j.succ - t j.castSucc : ℝ≥0) : ℝ) = T := by
    have h1 := sum_succ_sub_castSucc fun i ↦ (t i : ℝ)
    rw [h0, hlast] at h1
    simp_rw [NNReal.coe_sub (hle _)]
    simpa using h1
  have hmean : ∫ ω, sqSum t (B · ω) ∂P = T := by
    simp only [sqSum]
    rw [integral_finsetSum _ fun j _ ↦ (hX j).integrable one_le_two, ← hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_sq_gaussianReal]
    exact (hlaw j).integral_comp (f := fun x ↦ x ^ 2) (by fun_prop)
  have hind := hB.hasIndepIncrements k t ht.monotone
  have hvar : Var[fun ω ↦ sqSum t (B · ω); P] = ∑ j, Var[X j; P] := by
    rw [← IndepFun.variance_sum (fun j _ ↦ hX j) fun i _ j _ hij ↦
      (hind.indepFun hij).comp (φ := fun x : ℝ ↦ x ^ 2) (ψ := fun x : ℝ ↦ x ^ 2)
        (by fun_prop) (by fun_prop)]
    congr 1
    ext ω
    simp [X, sqSum]
  have hVX (j : Fin k) : Var[X j; P] ≤ K * M * (t j.succ - t j.castSucc : ℝ≥0) := by
    have h1 : t j.succ - t j.castSucc ≤ M :=
      Finset.le_sup (f := fun j : Fin k ↦ t j.succ - t j.castSucc) (Finset.mem_univ j)
    have h2 : ((t j.succ - t j.castSucc : ℝ≥0) : ℝ) ≤ M := by exact_mod_cast h1
    have h3 : P[X j ^ 2] = ((t j.succ - t j.castSucc : ℝ≥0) : ℝ) ^ 2 * K := by
      rw [← integral_pow_four_gaussianReal]
      exact (hlaw j).integral_comp (f := fun x ↦ (x ^ 2) ^ 2) (by fun_prop)
    refine (variance_le_expectation_sq (hX j).aestronglyMeasurable).trans ?_
    rw [h3]
    calc _ = K * ((t j.succ - t j.castSucc : ℝ≥0) : ℝ) * (t j.succ - t j.castSucc : ℝ≥0) := by ring
      _ ≤ _ := by gcongr
  have hae : AEMeasurable (fun ω ↦ sqSum t (B · ω)) P := by
    simpa using (memLp_sqSum_sub hB ht 0).aemeasurable
  have h4 := variance_eq_integral hae
  rw [hmean] at h4
  rw [← h4, hvar]
  refine (Finset.sum_le_sum fun j _ ↦ hVX j).trans ?_
  rw [← Finset.mul_sum, hsum]
  exact (by ring : K * M * T = K * T * M).le

private lemma tendsto_integral_sq_sqSum_sub {B : ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal B P) {T : ℝ≥0}
    {k : ℕ → ℕ} {t : (n : ℕ) → Fin (k n + 1) → ℝ≥0} (hmono : ∀ n, StrictMono (t n))
    (hfirst : ∀ n, t n 0 = 0) (hlast : ∀ n, t n (Fin.last (k n)) = T)
    (hmesh : Tendsto (fun n ↦ Finset.univ.sup fun j : Fin (k n) ↦ t n j.succ - t n j.castSucc)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, (sqSum (t n) (B · ω) - T) ^ 2 ∂P) atTop (𝓝 0) := by
  have h1 := (NNReal.tendsto_coe.2 hmesh).const_mul ((∫ x, (x ^ 2) ^ 2 ∂gaussianReal 0 1) * (T : ℝ))
  rw [NNReal.coe_zero, mul_zero] at h1
  exact squeeze_zero (fun n ↦ integral_nonneg fun ω ↦ sq_nonneg _)
    (fun n ↦ integral_sq_sqSum_sub_le hB (hmono n) (hfirst n) (hlast n)) h1

/-- [kallenberg2021], Theorem 14.9 (Lévy), formula (3): along partitions of `[0, T]` with mesh
tending to `0`, the sums of the squared increments of a Brownian motion tend to `T` in `L²`. -/
theorem tendsto_eLpNorm_sum_sq_sub [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) {T : ℝ≥0}
    {k : ℕ → ℕ} {t : (n : ℕ) → Fin (k n + 1) → ℝ≥0} (hmono : ∀ n, StrictMono (t n))
    (hfirst : ∀ n, t n 0 = 0) (hlast : ∀ n, t n (Fin.last (k n)) = T)
    (hmesh : Tendsto (fun n ↦ Finset.univ.sup fun j : Fin (k n) ↦ t n j.succ - t n j.castSucc)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm
      (fun ω ↦ (∑ j : Fin (k n), (B (t n j.succ) ω - B (t n j.castSucc) ω) ^ 2) - (T : ℝ)) 2 P)
      atTop (𝓝 0) := by
  have h1 := tendsto_integral_sq_sqSum_sub hB hmono hfirst hlast hmesh
  have h2 := ENNReal.tendsto_ofReal (h1.rpow_const (p := (2 : ℝ)⁻¹) (Or.inr (by norm_num)))
  rw [Real.zero_rpow (by norm_num), ENNReal.ofReal_zero] at h2
  refine h2.congr fun n ↦ ?_
  have h3 := (memLp_sqSum_sub hB (hmono n) (T : ℝ)).eLpNorm_eq_integral_rpow_norm two_ne_zero
    ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h3
  exact h3.symm

/-! ### 14.9: nested partitions -/

/-- A maximal inequality for the sums of squared increments along finitely many nested partitions;
read from the finest partition to the coarsest one, they form a martingale. -/
private lemma measure_exists_sqSum_le {B : ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) {T : ℝ≥0}
    {k : ℕ → ℕ} {t : (n : ℕ) → Fin (k n + 1) → ℝ≥0} (hmono : ∀ n, StrictMono (t n))
    (hfirst : ∀ n, t n 0 = 0) (hlast : ∀ n, t n (Fin.last (k n)) = T)
    (hnested : ∀ n, Set.range (t n) ⊆ Set.range (t (n + 1))) (m N : ℕ) {V : ℝ≥0∞}
    (hV : ∀ n ≥ m, ENNReal.ofReal (∫ ω, (sqSum (t n) (B · ω) - T) ^ 2 ∂P) ≤ V)
    {r : ℝ} (hr : 0 < r) :
    P {ω | ∃ n, m ≤ n ∧ n ≤ N ∧ r < |sqSum (t n) (B · ω) - T|} ≤
      (ENNReal.ofReal r)⁻¹ ^ 2 * V := by
  have hsub : Monotone fun n ↦ Set.range (t n) := monotone_nat_of_le_succ hnested
  let W : ℕ → Ω → ℕ → ℝ := fun n ω l ↦ sqSum (t (n + l)) (B · ω)
  have hBm : Measurable fun ω ↦ (B · ω) := measurable_pi_iff.2 hm
  have hW (n : ℕ) : Measurable (W n) :=
    measurable_pi_iff.2 fun l ↦ (measurable_sqSum (t (n + l))).comp hBm
  have hcomap {a b : ℕ} (hab : a ≤ b) : MeasurableSpace.comap (W b) MeasurableSpace.pi ≤
      MeasurableSpace.comap (W a) MeasurableSpace.pi := by
    let g : (ℕ → ℝ) → ℕ → ℝ := fun w l ↦ w (b - a + l)
    have hg : Measurable g := measurable_pi_iff.2 fun l ↦ measurable_pi_apply _
    have h1 : W b = g ∘ W a := by
      funext ω l
      simp only [W, g, Function.comp_apply]
      rw [show a + (b - a + l) = b + l by omega]
    rw [h1, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hg.comap_le
  let S : ℕ → Ω → ℝ := fun n ω ↦ sqSum (t n) (B · ω) - T
  let d : ℕ → ℕ := fun i ↦ max m (N - i)
  have hd : Antitone d := fun i j hij ↦ by
    simp only [d]
    omega
  let 𝒢 : Filtration ℕ mΩ :=
    { seq := fun i ↦ MeasurableSpace.comap (W (d i)) MeasurableSpace.pi
      mono' := fun i j hij ↦ hcomap (hd hij)
      le' := fun i ↦ (hW (d i)).comap_le }
  let f : ℕ → Ω → ℝ := fun i ↦ S (d i)
  have hL2 (i : ℕ) : MemLp (f i) 2 P := memLp_sqSum_sub hB (hmono (d i)) T
  have hadp : StronglyAdapted 𝒢 f := fun i ↦ by
    have h1 : Measurable[𝒢 i] fun ω ↦ W (d i) ω 0 :=
      (measurable_pi_apply 0).comp (comap_measurable (W (d i)))
    exact (h1.sub_const (T : ℝ)).stronglyMeasurable
  have hS (n : ℕ) : Integrable (fun ω ↦ sqSum (t n) (B · ω)) P := by
    simpa using (memLp_sqSum_sub hB (hmono n) 0).integrable one_le_two
  have hstep (n : ℕ) {s : Set Ω}
      (hs : MeasurableSet[MeasurableSpace.comap (W (n + 1)) MeasurableSpace.pi] s) :
      ∫ ω in s, S (n + 1) ω ∂P = ∫ ω in s, S n ω ∂P := by
    obtain ⟨C, hC, rfl⟩ := hs
    simp only [S]
    rw [integral_sub (hS _).integrableOn (integrable_const _),
      integral_sub (hS _).integrableOn (integrable_const _)]
    congr 1
    refine (integral_sqSum_eq (hmono n).monotone (hmono (n + 1)) (by rw [hfirst, hfirst])
      (by rw [hlast, hlast]) (hnested n) (fun i j ↦ ?_) fun i j hij ↦ ?_).symm
    · have h1 (j : Fin (k (n + 1))) :
          MemLp (fun ω ↦ B (t (n + 1) j.succ) ω - B (t (n + 1) j.castSucc) ω) 2 P :=
        hB.isGaussianProcess.hasGaussianLaw_fun_sub.memLp_two
      exact ((h1 i).integrable_mul (h1 j)).integrableOn
    · exact setIntegral_mul_increment_eq_zero hB hm (fun l ↦ hmono (n + 1 + l)) (hmono (n + 1))
        (fun l ↦ hsub (Nat.le_add_right (n + 1) l)) hC hij
  have hmart : Martingale f 𝒢 P := by
    refine martingale_of_setIntegral_eq_succ hadp (fun i ↦ (hL2 i).integrable one_le_two)
      fun i s hs ↦ ?_
    have hcase : d i = d (i + 1) ∨ d i = d (i + 1) + 1 := by
      simp only [d]
      omega
    change ∫ ω in s, S (d i) ω ∂P = ∫ ω in s, S (d (i + 1)) ω ∂P
    rcases hcase with h | h
    · rw [h]
    · have hs' : MeasurableSet[MeasurableSpace.comap (W (d (i + 1) + 1)) MeasurableSpace.pi] s := by
        rw [← h]
        exact hs
      rw [h]
      exact hstep _ hs'
  refine (measure_mono ?_).trans (Internal.LimitTheorems.martingale_maximum_le hmart hL2
    (fun i ↦ hV (d i) (le_max_left _ _)) hr)
  rintro ω ⟨n, hmn, hnN, hω⟩
  refine ⟨N - n, ?_⟩
  have h1 : d (N - n) = n := by
    simp only [d]
    omega
  change r < |S (d (N - n)) ω|
  rw [h1]
  exact hω

private lemma ae_tendsto_sqSum_of_measurable {B : ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) {T : ℝ≥0}
    {k : ℕ → ℕ} {t : (n : ℕ) → Fin (k n + 1) → ℝ≥0} (hmono : ∀ n, StrictMono (t n))
    (hfirst : ∀ n, t n 0 = 0) (hlast : ∀ n, t n (Fin.last (k n)) = T)
    (hmesh : Tendsto (fun n ↦ Finset.univ.sup fun j : Fin (k n) ↦ t n j.succ - t n j.castSucc)
      atTop (𝓝 0))
    (hnested : ∀ n, Set.range (t n) ⊆ Set.range (t (n + 1))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ sqSum (t n) (B · ω)) atTop (𝓝 (T : ℝ)) := by
  have hI := tendsto_integral_sq_sqSum_sub hB hmono hfirst hlast hmesh
  have hnull (r : ℝ) (hr : 0 < r) :
      P {ω | ∀ m, ∃ n, m ≤ n ∧ r < |sqSum (t n) (B · ω) - T|} = 0 := by
    have hc : (ENNReal.ofReal r)⁻¹ ^ 2 ≠ ∞ :=
      ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hr).ne')
    have hbound (δ : ℝ) (hδ : 0 < δ) :
        P {ω | ∀ m, ∃ n, m ≤ n ∧ r < |sqSum (t n) (B · ω) - T|} ≤
          (ENNReal.ofReal r)⁻¹ ^ 2 * ENNReal.ofReal δ := by
      obtain ⟨m, hm'⟩ := eventually_atTop.1 (hI.eventually_le_const hδ)
      let A : ℕ → Set Ω := fun N ↦ {ω | ∃ n, m ≤ n ∧ n ≤ N ∧ r < |sqSum (t n) (B · ω) - T|}
      have hA : Monotone A := fun N N' h ω ⟨n, h1, h2, h3⟩ ↦ ⟨n, h1, h2.trans h, h3⟩
      calc _ ≤ P (⋃ N, A N) := measure_mono fun ω hω ↦ by
            obtain ⟨n, h1, h2⟩ := hω m
            exact Set.mem_iUnion.2 ⟨n, n, h1, le_rfl, h2⟩
        _ = ⨆ N, P (A N) := hA.measure_iUnion
        _ ≤ _ := iSup_le fun N ↦ measure_exists_sqSum_le hB hm hmono hfirst hlast hnested m N
            (fun n hn ↦ ENNReal.ofReal_le_ofReal (hm' n hn)) hr
    have hlim : Tendsto (fun n : ℕ ↦ (ENNReal.ofReal r)⁻¹ ^ 2 *
        ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 := ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        (Or.inr hc)
      simpa using h1
    exact le_antisymm (ge_of_tendsto hlim (Eventually.of_forall fun n ↦
      hbound _ (by positivity))) zero_le
  have hae : ∀ᵐ ω ∂P, ∀ i : ℕ, ¬ ∀ m, ∃ n, m ≤ n ∧ 1 / ((i : ℝ) + 1) <
      |sqSum (t n) (B · ω) - T| := by
    refine ae_all_iff.2 fun i ↦ ?_
    rw [ae_iff]
    simp only [not_not]
    exact hnull _ (by positivity)
  filter_upwards [hae] with ω hω
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
  have h1 := hω i
  push Not at h1
  obtain ⟨m, h2⟩ := h1
  exact ⟨m, fun n hn ↦ (h2 n hn).trans_lt hi⟩

/-- [kallenberg2021], Theorem 14.9 (Lévy), last assertion: for nested partitions of `[0, T]` with
mesh tending to `0`, the sums of the squared increments of a Brownian motion tend to `T` almost
surely. -/
theorem ae_tendsto_sum_sq_sub_of_nested [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) {T : ℝ≥0}
    {k : ℕ → ℕ} {t : (n : ℕ) → Fin (k n + 1) → ℝ≥0} (hmono : ∀ n, StrictMono (t n))
    (hfirst : ∀ n, t n 0 = 0) (hlast : ∀ n, t n (Fin.last (k n)) = T)
    (hmesh : Tendsto (fun n ↦ Finset.univ.sup fun j : Fin (k n) ↦ t n j.succ - t n j.castSucc)
      atTop (𝓝 0))
    (hnested : ∀ n, Set.range (t n) ⊆ Set.range (t (n + 1))) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ ∑ j : Fin (k n), (B (t n j.succ) ω - B (t n j.castSucc) ω) ^ 2) atTop (𝓝 (T : ℝ)) := by
  let Y : ℝ≥0 → Ω → ℝ := fun s ↦ (hB.aemeasurable s).mk
  have hYB (s : ℝ≥0) : B s =ᵐ[P] Y s := (hB.aemeasurable s).ae_eq_mk
  have hY : IsPreBrownianReal Y P := hB.congr hYB
  have hgrid : ∀ᵐ ω ∂P, ∀ n, ∀ j : Fin (k n + 1), B (t n j) ω = Y (t n j) ω :=
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun j ↦ hYB _
  filter_upwards [hgrid, ae_tendsto_sqSum_of_measurable hY
    (fun s ↦ (hB.aemeasurable s).measurable_mk) hmono hfirst hlast hmesh hnested] with ω h1 h2
  refine h2.congr fun n ↦ ?_
  simp only [sqSum, h1]

end Kallenberg.Internal.Brownian
