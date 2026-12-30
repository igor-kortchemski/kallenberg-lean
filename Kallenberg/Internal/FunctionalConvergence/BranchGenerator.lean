/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.Internal.JumpProcess.Yaglom
public import Kallenberg.StochasticEquations.Definitions

/-! # Auxiliary results: Diffusion generator in Laplace coordinates

Lemmas for the proofs of the statements of
`Kallenberg.FunctionalConvergence.BranchingProcessLimits`. For a critical offspring law with
variance `1`, the one-step kernel of the Bienaymé process and its powers are computed on the
exponential tests `l ↦ exp (-a l / n)`. By the branching property the value at `j` is the `j`-th
power of an iterate of the generating function `f`, so that it has the form `exp (-b j / n)`, and
only the exponent `b` has to be controlled. The iterates of `f` are linearised by
`1 / (1 - f(s)) = 1 / (1 - s) + D(s)`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence.BranchGenerator

/-! ### Elementary estimates -/

private theorem mul_exp_neg_le {m x : ℝ} (hm : 0 < m) : x * Real.exp (-m * x) ≤ 1 / m := by
  rw [le_div_iff₀ hm]
  have h := Real.mul_exp_neg_le_exp_neg_one (m * x)
  rw [neg_mul]
  calc x * Real.exp (-(m * x)) * m = m * x * Real.exp (-(m * x)) := by ring
    _ ≤ Real.exp (-1) := h
    _ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr zero_le_one)

private theorem exp_sub_exp_le {m b c x : ℝ} (hb : m ≤ b) (hbc : b ≤ c) (hx : 0 ≤ x) :
    Real.exp (-b * x) - Real.exp (-c * x) ≤ (c - b) * (x * Real.exp (-m * x)) := by
  have h1 : Real.exp (-c * x) = Real.exp (-b * x) * Real.exp (-((c - b) * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 := Real.add_one_le_exp (-((c - b) * x))
  have h3 : Real.exp (-b * x) ≤ Real.exp (-m * x) := Real.exp_le_exp.2 (by nlinarith)
  have h4 : 0 ≤ (c - b) * x := mul_nonneg (sub_nonneg.2 hbc) hx
  calc Real.exp (-b * x) - Real.exp (-c * x) = Real.exp (-b * x) * (1 - Real.exp (-((c - b) * x))) := by
        rw [h1]; ring
    _ ≤ Real.exp (-b * x) * ((c - b) * x) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ ≤ Real.exp (-m * x) * ((c - b) * x) := mul_le_mul_of_nonneg_right h3 h4
    _ = (c - b) * (x * Real.exp (-m * x)) := by ring

private theorem abs_exp_sub_exp_le {m b c x : ℝ} (hm : 0 < m) (hb : m ≤ b) (hc : m ≤ c) (hx : 0 ≤ x) :
    |Real.exp (-b * x) - Real.exp (-c * x)| ≤ |b - c| * (1 / m) := by
  wlog h : b ≤ c generalizing b c
  · rw [abs_sub_comm, abs_sub_comm b c]
    exact this hc hb (le_of_not_ge h)
  have h1 : Real.exp (-c * x) ≤ Real.exp (-b * x) := Real.exp_le_exp.2 (by nlinarith)
  rw [abs_of_nonneg (sub_nonneg.2 h1), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
  exact (exp_sub_exp_le hb h hx).trans (mul_le_mul_of_nonneg_left (mul_exp_neg_le hm) (sub_nonneg.2 h))

private theorem sq_mul_exp_neg_le {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-(a / 2) * x) ≤ (1 / (a / 4)) ^ 2 := by
  have h1 : x ^ 2 * Real.exp (-(a / 2) * x) = (x * Real.exp (-(a / 4) * x)) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [h1]
  exact pow_le_pow_left₀ (by positivity) (mul_exp_neg_le (by positivity)) 2

/-- If `n (1 - q n) → β` and `q n → 1`, then `-n log (q n) → β`. -/
private theorem tendsto_neg_mul_log {q : ℕ → ℝ} {β : ℝ} (hq : Tendsto q atTop (𝓝 1))
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - q n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ ↦ -((n : ℝ) * Real.log (q n))) atTop (𝓝 β) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - q n) / q n) atTop (𝓝 β) := by
    have h0 := h.div hq one_ne_zero
    rw [div_one] at h0
    exact h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h h1 ?_ ?_
  · filter_upwards [hq.eventually (lt_mem_nhds zero_lt_one)] with n hn
    have h2 := Real.log_le_sub_one_of_pos hn
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · filter_upwards [hq.eventually (lt_mem_nhds zero_lt_one)] with n hn
    have h2 := Real.one_sub_inv_le_log_of_pos hn
    have h3 : (n : ℝ) * (1 - q n) / q n = n * ((q n)⁻¹ - 1) := by
      field_simp
    rw [h3]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem tendsto_base (a : ℝ) : Tendsto (fun n : ℕ ↦ Real.exp (-(a / n))) atTop (𝓝 1) := by
  simpa using (tendsto_const_div_atTop_nhds_zero_nat a).neg.rexp

private theorem tendsto_mul_one_sub_base (a : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - Real.exp (-(a / n)))) atTop (𝓝 a) := by
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-(a * x))) a 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul a).neg.exp).const_sub 1
    simpa using h
  have h := hd.tendsto_slope_zero_right.comp
    (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine h.congr fun n ↦ ?_
  simp [div_eq_mul_inv]

private theorem base_mem {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) : Real.exp (-(a / n)) ∈ Set.Ico (0 : ℝ) 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))⟩

/-! ### The kernel on power tests -/

section Kernel

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

private theorem pgf_mem {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : pgf (id : ℕ → ℕ) ν s ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Internal.JumpProcess.pgf_nonneg _ hs.1, (Internal.JumpProcess.pgf_le_pgf measurable_id hs.1 hs.2 le_rfl).trans ?_⟩
  simp [pgf]

/-- On the test `l ↦ s ^ l`, with `0 ≤ s ≤ 1`, the `m`-th power of the one-step kernel gives at `j`
the `j`-th power of the `m`-th iterate of the generating function of the offspring law at `s`. -/
theorem transitionOp_pow_eq {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (m j : ℕ) :
    (bienaymeKernel ν ^ m).transitionOp (fun l ↦ s ^ l) j = ((pgf (id : ℕ → ℕ) ν)^[m] s) ^ j := by
  have hmem (m : ℕ) : (pgf (id : ℕ → ℕ) ν)^[m] s ∈ Set.Icc (0 : ℝ) 1 := by
    induction m with
    | zero => exact hs
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact pgf_mem ih
  have h1 (m : ℕ) : ∫⁻ y, ENNReal.ofReal s ^ y ∂((bienaymeKernel ν ^ m) 1) =
      ENNReal.ofReal ((pgf (id : ℕ → ℕ) ν)^[m] s) := by
    induction m with
    | zero =>
      have h : (bienaymeKernel ν ^ 0) 1 = Measure.dirac 1 := by
        rw [pow_zero]; exact Kernel.id_apply 1
      rw [h]
      simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', Internal.JumpProcess.ofReal_pgf_eq_lintegral measurable_id (hmem m), add_comm m 1,
        Internal.JumpProcess.lintegral_kernel_pow_add,
        lintegral_congr fun b ↦ Internal.JumpProcess.lintegral_pow_bienaymeKernel_pow ν _ m b, pow_one,
        Internal.JumpProcess.bienaymeKernel_one_eq, ih]
      rfl
  rw [Kernel.transitionOp, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun l ↦ pow_nonneg hs.1 l)
    (measurable_of_countable _).aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_pow hs.1]
  rw [Internal.JumpProcess.lintegral_pow_bienaymeKernel_pow, h1, ENNReal.toReal_pow, ENNReal.toReal_ofReal (hmem m).1]

private theorem exp_test_eq (a : ℝ) (n : ℕ) :
    (fun l : ℕ ↦ Real.exp (-a * ((l : ℝ) / n))) = fun l ↦ Real.exp (-(a / n)) ^ l := by
  funext l
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- A power of a positive number, written as an exponential test. -/
private theorem pow_eq_exp {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    q ^ j = Real.exp (-(-((n : ℝ) * Real.log q)) * ((j : ℝ) / n)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h : -(-((n : ℝ) * Real.log q)) * ((j : ℝ) / n) = j * Real.log q := by
    field_simp
  rw [h, Real.exp_nat_mul, Real.exp_log hq]

/-! ### The generating function near `1` -/

private theorem memLp_two (hv : Var[fun k : ℕ ↦ (k : ℝ); ν] = 1) : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν :=
  memLp_two_of_variance_ne_zero (measurable_of_countable _).aestronglyMeasurable (ne_of_eq_of_ne hv one_ne_zero)

private theorem exists_remainder (hm : ∫ k, (k : ℝ) ∂ν = 1) (hv : Var[fun k : ℕ ↦ (k : ℝ); ν] = 1) :
    ∃ R : ℝ → ℝ, Tendsto R (𝓝[Set.Icc 0 1] 1) (𝓝 (1 / 2)) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ R s ∧ pgf (id : ℕ → ℕ) ν s = s + (1 - s) ^ 2 * R s := by
  obtain ⟨R, hR, hR1, hR0, h⟩ := Internal.JumpProcess.exists_pgf_eq_add_sq_mul (P := ν) (Y := id) measurable_id hm (memLp_two hv)
    (c := 1 / 2) (hv.trans (by norm_num))
  exact ⟨R, hR1 ▸ hR 1 ⟨zero_le_one, le_rfl⟩, fun s hs ↦ ⟨(hR0 s hs).1, h s hs⟩⟩

private theorem exists_increment (hm : ∫ k, (k : ℝ) ∂ν = 1) (hv : Var[fun k : ℕ ↦ (k : ℝ); ν] = 1) :
    ∃ D : ℝ → ℝ, Tendsto D (𝓝[Set.Icc 0 1] 1) (𝓝 (1 / 2)) ∧
      ∀ s ∈ Set.Ico (0 : ℝ) 1, 1 / (1 - pgf (id : ℕ → ℕ) ν s) = 1 / (1 - s) + D s := by
  obtain ⟨D, hD, hD1, -, h⟩ := Internal.JumpProcess.exists_one_div_one_sub_pgf (P := ν) (Y := id) measurable_id hm (memLp_two hv)
    (c := 1 / 2) (hv.trans (by norm_num))
  exact ⟨D, hD1 ▸ hD 1 ⟨zero_le_one, le_rfl⟩, h⟩

private theorem le_pgf_and_lt_one (hm : ∫ k, (k : ℝ) ∂ν = 1) (hv : Var[fun k : ℕ ↦ (k : ℝ); ν] = 1) {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) 1) : s ≤ pgf (id : ℕ → ℕ) ν s ∧ pgf (id : ℕ → ℕ) ν s < 1 := by
  constructor
  · obtain ⟨R, -, hR⟩ := exists_remainder hm hv
    obtain ⟨h0, h1⟩ := hR s ⟨hs.1, hs.2.le⟩
    rw [h1]
    have := mul_nonneg (sq_nonneg (1 - s)) h0
    linarith
  · refine Internal.JumpProcess.pgf_lt_one_of_not_ae_eq_zero measurable_id (fun h ↦ ?_) hs
    rw [integral_congr_ae (g := fun _ ↦ 0) (h.mono fun k hk ↦ by simpa using hk)] at hm
    simp at hm

private theorem iterate_bounds (hm : ∫ k, (k : ℝ) ∂ν = 1) (hv : Var[fun k : ℕ ↦ (k : ℝ); ν] = 1) {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) 1) (m : ℕ) : s ≤ (pgf (id : ℕ → ℕ) ν)^[m] s ∧ (pgf (id : ℕ → ℕ) ν)^[m] s < 1 := by
  induction m with
  | zero => exact ⟨le_rfl, hs.2⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have h := le_pgf_and_lt_one hm hv ⟨hs.1.trans ih.1, ih.2⟩
    exact ⟨ih.1.trans h.1, h.2⟩

/-- The iterates of the generating function in the scaling limit:
`n (1 - f^{(k n)}(exp (-a / n))) → a / (1 + a t / 2)` if `k n / n → t`. -/
private theorem tendsto_mul_one_sub_iterate (hm : ∫ k, (k : ℝ) ∂ν = 1) (hv : Var[fun k : ℕ ↦ (k : ℝ); ν] = 1) {a : ℝ}
    (ha : 0 < a) {k : ℕ → ℕ} {t : ℝ} (ht : 0 ≤ t) (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (pgf (id : ℕ → ℕ) ν)^[k n] (Real.exp (-(a / n))))) atTop
      (𝓝 (a / (1 + a * t / 2))) := by
  obtain ⟨D, hD1, hD⟩ := exists_increment hm hv
  have hsum {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) (m : ℕ) : 1 / (1 - (pgf (id : ℕ → ℕ) ν)^[m] s) =
      1 / (1 - s) + ∑ i ∈ Finset.range m, D ((pgf (id : ℕ → ℕ) ν)^[i] s) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := iterate_bounds hm hv hs m
      rw [Function.iterate_succ_apply', hD _ ⟨hs.1.trans h.1, h.2⟩, ih, Finset.sum_range_succ]
      ring
  have herr : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range (k n),
      (D ((pgf (id : ℕ → ℕ) ν)^[i] (Real.exp (-(a / n)))) - 1 / 2)) / n) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hδ : 0 < ε / (t + 1) := by positivity
    obtain ⟨η, hη, hDη⟩ := Metric.tendsto_nhdsWithin_nhds.1 hD1 _ hδ
    filter_upwards [eventually_gt_atTop 0, hk.eventually (gt_mem_nhds (lt_add_one t)),
      (tendsto_base a).eventually (lt_mem_nhds (sub_lt_self 1 hη))] with n hn hkn hsn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs := base_mem ha hn
    have h1 : |∑ i ∈ Finset.range (k n), (D ((pgf (id : ℕ → ℕ) ν)^[i] (Real.exp (-(a / n)))) - 1 / 2)| ≤
        k n * (ε / (t + 1)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ε / (t + 1)) fun i _ ↦ ?_).trans_eq
        (by rw [Finset.card_range, nsmul_eq_mul]))
      have h := iterate_bounds hm hv hs i
      have h2 := hDη (x := (pgf (id : ℕ → ℕ) ν)^[i] (Real.exp (-(a / n)))) ⟨hs.1.trans h.1, h.2.le⟩ (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [h.1, h.2])
      rw [Real.dist_eq] at h2
      exact h2.le
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn']
    calc _ ≤ k n * (ε / (t + 1)) / n := div_le_div_of_nonneg_right h1 hn'.le
      _ = (k n : ℝ) / n * (ε / (t + 1)) := by ring
      _ < (t + 1) * (ε / (t + 1)) := mul_lt_mul_of_pos_right hkn hδ
      _ = ε := by field_simp
  have h1 := (((tendsto_mul_one_sub_base a).inv₀ ha.ne').add (herr.add (hk.mul_const (1 / 2)))).inv₀
    (show a⁻¹ + (0 + t * (1 / 2)) ≠ 0 by positivity)
  have h2 : (a⁻¹ + (0 + t * (1 / 2)))⁻¹ = a / (1 + a * t / 2) := by
    rw [zero_add]
    have : 1 + a * t / 2 ≠ 0 := by positivity
    have : a⁻¹ + t * (1 / 2) ≠ 0 := by positivity
    field_simp
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h3 := hsum (base_mem ha hn) (k n)
  rw [inv_eq_iff_eq_inv, mul_inv, mul_inv, ← one_div (1 - (pgf (id : ℕ → ℕ) ν)^[k n] (Real.exp (-(a / n)))), h3,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

/-! ### The two limits -/

/-- For a critical offspring law with variance `1`, let `k n / n → t`. Then the `k n`-th power of
the one-step kernel of the Bienaymé process, on the exponential test `l ↦ exp (-a l / n)`, is close
to `j ↦ exp (-(a / (1 + a t / 2)) j / n)`, uniformly in the starting point `j`. -/
theorem powers (hm : ∫ k, (k : ℝ) ∂ν = 1) (hv : Var[fun k : ℕ ↦ (k : ℝ); ν] = 1) {a : ℝ} (ha : 0 < a) {k : ℕ → ℕ}
    {t : ℝ} (ht : 0 ≤ t) (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 t)) :
    TendstoUniformly (fun n j ↦ (bienaymeKernel ν ^ k n).transitionOp (fun l ↦ Real.exp (-a * ((l : ℝ) / n))) j -
      Real.exp (-(a / (1 + a * t / 2)) * ((j : ℝ) / n))) (fun _ ↦ 0) atTop := by
  have hβ : 0 < a / (1 + a * t / 2) := by positivity
  have h1 := tendsto_mul_one_sub_iterate hm hv ha ht hk
  generalize a / (1 + a * t / 2) = β at hβ h1 ⊢
  have hq : Tendsto (fun n ↦ (pgf (id : ℕ → ℕ) ν)^[k n] (Real.exp (-(a / n)))) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_base a) tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn using (iterate_bounds hm hv (base_mem ha hn) _).1
    · filter_upwards [eventually_gt_atTop 0] with n hn using (iterate_bounds hm hv (base_mem ha hn) _).2.le
  have h2 := tendsto_neg_mul_log hq h1
  have h3 := ((h2.sub_const β).abs.mul_const (1 / (β / 2)))
  rw [sub_self, abs_zero, zero_mul] at h3
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  filter_upwards [eventually_gt_atTop 0, h3.eventually (gt_mem_nhds hε),
    h2.eventually (lt_mem_nhds (half_lt_self hβ))] with n hn hnε hnβ j
  have hs := base_mem ha hn
  have hpos := (Real.exp_pos (-(a / n))).trans_le (iterate_bounds hm hv hs (k n)).1
  rw [dist_comm, Real.dist_eq, sub_zero, exp_test_eq, transitionOp_pow_eq ⟨hs.1, hs.2.le⟩, pow_eq_exp hpos hn]
  exact (abs_exp_sub_exp_le (half_pos hβ) hnβ.le (half_le_self hβ.le) (by positivity)).trans_lt hnε

/-- For a critical offspring law with variance `1`, the rescaled generator `n (κ - 1)` of the
Bienaymé process, on the exponential test `g(x) = exp (-a x)` at `x = j / n`, is close to
`(x / 2) g''(x) = (a² / 2) x exp (-a x)`, uniformly in the starting point `j`. -/
theorem generator (hm : ∫ k, (k : ℝ) ∂ν = 1) (hv : Var[fun k : ℕ ↦ (k : ℝ); ν] = 1) {a : ℝ} (ha : 0 < a) :
    TendstoUniformly (fun (n j : ℕ) ↦ (n : ℝ) * ((bienaymeKernel ν).transitionOp (fun l ↦ Real.exp (-a * ((l : ℝ) / n))) j -
      Real.exp (-a * ((j : ℝ) / n))) - (a ^ 2 / 2) * ((j : ℝ) / n) * Real.exp (-a * ((j : ℝ) / n))) (fun _ ↦ 0) atTop := by
  obtain ⟨R, hR1, hR⟩ := exists_remainder hm hv
  have hs1 := tendsto_base a
  -- the generating function at `exp (-a / n)`, and the scaled difference of the exponents
  let s : ℕ → ℝ := fun n ↦ Real.exp (-(a / n))
  let q : ℕ → ℝ := fun n ↦ pgf (id : ℕ → ℕ) ν (s n)
  let δ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 2 * (Real.log (q n) - Real.log (s n))
  have hs (n : ℕ) (hn : 0 < n) : s n ∈ Set.Ico (0 : ℝ) 1 := base_mem ha hn
  have hsq (n : ℕ) (hn : 0 < n) : s n ≤ q n ∧ q n < 1 := le_pgf_and_lt_one hm hv (hs n hn)
  have hs0 (n : ℕ) : 0 < s n := Real.exp_pos _
  have hq1 : Tendsto q atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hs1 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn using (hsq n hn).1
    · filter_upwards [eventually_gt_atTop 0] with n hn using (hsq n hn).2.le
  have hRs : Tendsto (fun n ↦ R (s n)) atTop (𝓝 (1 / 2)) := by
    refine hR1.comp (tendsto_nhdsWithin_iff.2 ⟨hs1, ?_⟩)
    filter_upwards [eventually_gt_atTop 0] with n hn using ⟨(hs n hn).1, (hs n hn).2.le⟩
  have hdiff : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (q n - s n)) atTop (𝓝 (a ^ 2 / 2)) := by
    have h := ((tendsto_mul_one_sub_base a).pow 2).mul hRs
    rw [mul_one_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 : q n = s n + (1 - s n) ^ 2 * R (s n) := (hR (s n) ⟨(hs n hn).1, (hs n hn).2.le⟩).2
    rw [h1]
    ring
  have hδ : Tendsto δ atTop (𝓝 (a ^ 2 / 2)) := by
    have hlo : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (q n - s n) / q n) atTop (𝓝 (a ^ 2 / 2)) := by
      have h0 := hdiff.div hq1 one_ne_zero
      rw [div_one] at h0
      exact h0
    have hhi : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (q n - s n) / s n) atTop (𝓝 (a ^ 2 / 2)) := by
      have h0 := hdiff.div hs1 one_ne_zero
      rw [div_one] at h0
      exact h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hq0 : 0 < q n := (hs0 n).trans_le (hsq n hn).1
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hq0 (hs0 n))
      rw [Real.log_div hq0.ne' (hs0 n).ne', inv_div] at h1
      have h2 : (n : ℝ) ^ 2 * (q n - s n) / q n = n ^ 2 * (1 - s n / q n) := by
        field_simp
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hq0 : 0 < q n := (hs0 n).trans_le (hsq n hn).1
      have h1 := Real.log_le_sub_one_of_pos (div_pos hq0 (hs0 n))
      rw [Real.log_div hq0.ne' (hs0 n).ne'] at h1
      have h2 : (n : ℝ) ^ 2 * (q n - s n) / s n = n ^ 2 * (q n / s n - 1) := by
        have := (hs0 n).ne'
        field_simp
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have hδn : Tendsto (fun n : ℕ ↦ δ n / n) atTop (𝓝 0) := hδ.div_atTop tendsto_natCast_atTop_atTop
  have hbound : Tendsto (fun n : ℕ ↦ δ n * (δ n / n) * (1 / (a / 4)) ^ 2 + |δ n - a ^ 2 / 2| * (1 / a)) atTop (𝓝 0) := by
    have h0 := ((hδ.mul hδn).mul_const ((1 / (a / 4)) ^ 2)).add ((hδ.sub_const (a ^ 2 / 2)).abs.mul_const (1 / a))
    rw [sub_self, abs_zero, mul_zero, zero_mul, zero_mul, add_zero] at h0
    exact h0
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  filter_upwards [eventually_gt_atTop 0, hbound.eventually (gt_mem_nhds hε),
    hδn.eventually (gt_mem_nhds (half_pos ha))] with n hn hnε hna j
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : 0 < q n := (hs0 n).trans_le (hsq n hn).1
  have hop : (bienaymeKernel ν).transitionOp (fun l ↦ Real.exp (-a * ((l : ℝ) / n))) j =
      Real.exp (-(a - δ n / n) * ((j : ℝ) / n)) := by
    have h1 := transitionOp_pow_eq (ν := ν) ⟨(hs n hn).1, (hs n hn).2.le⟩ 1 j
    rw [pow_one, Function.iterate_one] at h1
    rw [exp_test_eq]
    refine h1.trans ((pow_eq_exp hq0 hn j).trans ?_)
    have h2 : Real.log (s n) = -(a / n) := Real.log_exp _
    have h3 : -((n : ℝ) * Real.log (q n)) = a - δ n / n := by
      simp only [δ, h2]
      field_simp
      ring
    rw [h3]
  have hδ0 : 0 ≤ δ n := mul_nonneg (sq_nonneg _) (sub_nonneg.2 (Real.log_le_log (hs0 n) (hsq n hn).1))
  have hx : 0 ≤ (j : ℝ) / n := by positivity
  rw [dist_comm, Real.dist_eq, sub_zero, hop]
  refine lt_of_le_of_lt ?_ hnε
  generalize (j : ℝ) / n = x at hx
  generalize δ n = d at hδ0 hna
  have hdn : 0 ≤ d / n := by positivity
  have hnd : (n : ℝ) * (d / n) = d := by field_simp
  generalize hu : d / (n : ℝ) = u at hdn hna hnd
  -- the two exponentials, compared by convexity
  have hE : Real.exp (-(a - u) * x) = Real.exp (-a * x) * Real.exp (u * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hlow : u * x * Real.exp (-a * x) ≤ Real.exp (-(a - u) * x) - Real.exp (-a * x) := by
    have := Real.add_one_le_exp (u * x)
    rw [hE]
    nlinarith [Real.exp_pos (-a * x)]
  have hupp : Real.exp (-(a - u) * x) - Real.exp (-a * x) ≤ u * x * Real.exp (-(a - u) * x) := by
    have h := exp_sub_exp_le (m := a - u) (b := a - u) (c := a) (x := x) le_rfl (by linarith) hx
    linarith
  have hgap : Real.exp (-(a - u) * x) - Real.exp (-a * x) ≤ u * (x * Real.exp (-(a / 2) * x)) := by
    have h := exp_sub_exp_le (m := a / 2) (b := a - u) (c := a) (x := x) (by linarith) (by linarith) hx
    linarith
  have hsqx := sq_mul_exp_neg_le ha hx
  have h1 : |n * (Real.exp (-(a - u) * x) - Real.exp (-a * x)) - d * x * Real.exp (-a * x)| ≤
      d * u * (1 / (a / 4)) ^ 2 := by
    have h2 : 0 ≤ n * (Real.exp (-(a - u) * x) - Real.exp (-a * x)) - d * x * Real.exp (-a * x) := by
      have := mul_le_mul_of_nonneg_left hlow hn'.le
      rw [← hnd]
      linarith
    rw [abs_of_nonneg h2]
    calc _ ≤ n * (u * x * Real.exp (-(a - u) * x)) - d * x * Real.exp (-a * x) :=
          sub_le_sub_right (mul_le_mul_of_nonneg_left hupp hn'.le) _
      _ = d * x * (Real.exp (-(a - u) * x) - Real.exp (-a * x)) := by rw [← hnd]; ring
      _ ≤ d * x * (u * (x * Real.exp (-(a / 2) * x))) := mul_le_mul_of_nonneg_left hgap (by positivity)
      _ = d * u * (x ^ 2 * Real.exp (-(a / 2) * x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsqx (by positivity)
  have h3 : |(d - a ^ 2 / 2) * (x * Real.exp (-a * x))| ≤ |d - a ^ 2 / 2| * (1 / a) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x * Real.exp (-a * x))]
    exact mul_le_mul_of_nonneg_left (mul_exp_neg_le ha) (abs_nonneg _)
  calc _ = |(n * (Real.exp (-(a - u) * x) - Real.exp (-a * x)) - d * x * Real.exp (-a * x)) +
        (d - a ^ 2 / 2) * (x * Real.exp (-a * x))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h3)

end Kernel

end Kallenberg.Internal.FunctionalConvergence.BranchGenerator
