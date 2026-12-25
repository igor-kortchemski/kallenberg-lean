/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.InfinitelyDivisible.Exponents
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Auxiliary results ([kallenberg2021], 7.12)

Lemmas for the proofs of the statements of `Kallenberg.InfinitelyDivisible.NullArrays`. -/

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.style.longFile 2300

open Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology ENNReal NNReal RealInnerProductSpace Nat

namespace Kallenberg.Internal.InfinitelyDivisible

/-- A universal comparison between truncated squares and a negative exponential. -/
private theorem half_mul_min_le_one_sub_exp_neg {s : ℝ} (hs : 0 ≤ s) :
    (1 / 2 : ℝ) * min s 1 ≤ 1 - Real.exp (-s) := by
  have hexp : 1 + s ≤ Real.exp s := by simpa [add_comm] using Real.add_one_le_exp s
  have hpos : (0 : ℝ) < 1 + s := by linarith
  have hinv : Real.exp (-s) ≤ (1 + s)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_le_inv₀ (Real.exp_pos _) hpos |>.2 hexp
  rcases le_total s 1 with hs1 | hs1
  · rw [min_eq_left hs1]
    have hfrac : s / 2 ≤ 1 - (1 + s)⁻¹ := by
      rw [show 1 - (1 + s)⁻¹ = s / (1 + s) by field_simp; ring]
      rw [div_le_div_iff₀ (by norm_num) hpos]
      nlinarith [sq_nonneg s]
    linarith
  · rw [min_eq_right hs1]
    have he1 : Real.exp (-s) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have hehalf : Real.exp (-1) ≤ 1 / 2 := by
      have h := Real.add_one_le_exp 1
      rw [Real.exp_neg]
      have hp : (0 : ℝ) < 1 + (1 : ℝ) := by norm_num
      have := inv_le_inv₀ (Real.exp_pos (1 : ℝ)) hp |>.2 h
      norm_num at this ⊢
      exact this
    linarith

/-- Gaussian frequency averaging turns a characteristic function into a negative exponential of
the squared norm. -/
private theorem integral_charFun_smul_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (ν : Measure E) [IsProbabilityMeasure ν] (δ : ℝ) :
    ∫ u, charFun ν (δ • u) ∂(stdGaussian E) =
      ∫ x, (Real.exp (-(δ ^ 2 * ‖x‖ ^ 2 / 2)) : ℂ) ∂ν := by
  let G : Measure E := stdGaussian E
  let f : E → E → ℂ := fun u x ↦ cexp (⟪x, δ • u⟫ * I)
  have hfint : Integrable (Function.uncurry f) (G.prod ν) := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with p
    change ‖cexp (⟪p.2, δ • p.1⟫ * I)‖ ≤ 1
    simp
  calc
    (∫ u, charFun ν (δ • u) ∂G) = ∫ u, ∫ x, f u x ∂ν ∂G := by
      simp only [charFun_apply, f]
    _ = ∫ x, ∫ u, f u x ∂G ∂ν := integral_integral_swap hfint
    _ = ∫ x, charFun G (δ • x) ∂ν := by
      congr 1
      ext x
      rw [charFun_apply]
      congr 1
      ext u
      simp only [f]
      congr 2
      rw [real_inner_smul_right, real_inner_comm, real_inner_smul_right]
    _ = ∫ x, (Real.exp (-(δ ^ 2 * ‖x‖ ^ 2 / 2)) : ℂ) ∂ν := by
      congr 1
      ext x
      rw [show G = stdGaussian E from rfl, charFun_stdGaussian]
      simp only [norm_smul, Real.norm_eq_abs]
      rw [Complex.ofReal_exp]
      apply congrArg cexp
      push_cast
      have hδ : ((|δ| : ℝ) : ℂ) ^ 2 = (δ : ℂ) ^ 2 := by
        norm_cast
        exact sq_abs δ
      rw [mul_pow, hδ]
      ring

/-- The real form of Gaussian frequency averaging. -/
private theorem integral_one_sub_re_charFun_smul_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (ν : Measure E) [IsProbabilityMeasure ν] (δ : ℝ) :
    ∫ u, (1 - charFun ν (δ • u)).re ∂(stdGaussian E) =
      ∫ x, 1 - Real.exp (-(δ ^ 2 * ‖x‖ ^ 2 / 2)) ∂ν := by
  have hchar : Integrable (fun u ↦ charFun ν (δ • u)) (stdGaussian E) := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with u
    exact norm_charFun_le_one _
  have hexp : Integrable (fun x ↦ (Real.exp (-(δ ^ 2 * ‖x‖ ^ 2 / 2)) : ℂ)) ν := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with x
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hcharRe : Integrable (fun u ↦ (charFun ν (δ • u)).re) (stdGaussian E) := by
    simpa only [RCLike.re_eq_complex_re] using hchar.re
  have hexpReal : Integrable (fun x ↦ Real.exp (-(δ ^ 2 * ‖x‖ ^ 2 / 2))) ν := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hid := integral_charFun_smul_stdGaussian ν δ
  have hre := congrArg Complex.re hid
  simp only [integral_complex_ofReal, Complex.ofReal_re] at hre
  rw [← RCLike.re_eq_complex_re, ← integral_re hchar] at hre
  have hre' : (∫ u, (charFun ν (δ • u)).re ∂(stdGaussian E)) =
      ∫ x, Real.exp (-(δ ^ 2 * ‖x‖ ^ 2 / 2)) ∂ν := by
    exact_mod_cast hre
  rw [show (fun u ↦ (1 - charFun ν (δ • u)).re) =
      (fun u ↦ 1 - (charFun ν (δ • u)).re) by funext u; simp]
  rw [integral_sub (integrable_const _) hcharRe, integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hre', integral_sub (integrable_const _) hexpReal, integral_const]
  simp

/-- Gaussian frequency averaging bounds the truncated second moment of a probability law. -/
private theorem gaussian_avg_min_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (ν : Measure E) [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (δ ^ 2 / 4) * (∫ x, min (‖x‖ ^ 2) 1 ∂ν) ≤
      ∫ u, (1 - charFun ν (δ • u)).re ∂(stdGaussian E) := by
  rw [integral_one_sub_re_charFun_smul_stdGaussian, ← integral_const_mul]
  apply integral_mono_of_nonneg
  · exact Eventually.of_forall fun x ↦ by positivity
  · apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with x
    have hexp0 : 0 < Real.exp (-(δ ^ 2 * ‖x‖ ^ 2 / 2)) := Real.exp_pos _
    have hexp1 : Real.exp (-(δ ^ 2 * ‖x‖ ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  · filter_upwards with x
    have ha : 0 ≤ δ ^ 2 / 2 := by positivity
    have ha1 : δ ^ 2 / 2 ≤ 1 := by nlinarith [sq_nonneg δ]
    have hbase := half_mul_min_le_one_sub_exp_neg
      (mul_nonneg ha (sq_nonneg ‖x‖))
    have hmin : (δ ^ 2 / 2) * min (‖x‖ ^ 2) 1 ≤ min (δ ^ 2 / 2 * ‖x‖ ^ 2) 1 := by
      rcases le_total (‖x‖ ^ 2) 1 with hx | hx
      · rw [min_eq_left hx, min_eq_left (by nlinarith [sq_nonneg ‖x‖])]
      · rw [min_eq_right hx]
        exact le_min (by nlinarith [sq_nonneg ‖x‖]) (by simpa using ha1)
    rw [show δ ^ 2 * ‖x‖ ^ 2 / 2 = δ ^ 2 / 2 * ‖x‖ ^ 2 by ring]
    nlinarith

/-- The elementary estimate `‖z^q - 1 - q(z - 1)‖ ≤ q(q-1)/2 ‖z - 1‖^2` for `|z| = 1`. -/
private theorem norm_pow_sub_one_sub_mul_sub_one_le {z : ℂ} (hz : ‖z‖ = 1) {q : ℕ} (hq : 0 < q) :
    ‖z ^ q - 1 - (q : ℂ) * (z - 1)‖ ≤
      (q : ℝ) * ((q : ℝ) - 1) / 2 * ‖z - 1‖ ^ 2 := by
  have hgeom : ∀ j : ℕ, z ^ j - 1 = (z - 1) * ∑ i ∈ Finset.range j, z ^ i := by
    intro j
    rw [← geom_sum_mul, mul_comm]
  have hterm : ∀ j : ℕ, ‖z ^ j - 1‖ ≤ (j : ℝ) * ‖z - 1‖ := by
    intro j
    rw [hgeom j, norm_mul]
    calc
      ‖z - 1‖ * ‖∑ i ∈ Finset.range j, z ^ i‖ ≤ ‖z - 1‖ * ∑ i ∈ Finset.range j, ‖z ^ i‖ := by
        gcongr
        exact norm_sum_le _ _
      _ = ‖z - 1‖ * (j : ℝ) := by
        congr 1
        calc
          ∑ i ∈ Finset.range j, ‖z ^ i‖ = ∑ i ∈ Finset.range j, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_pow, hz, one_pow]
          _ = j := by simp
      _ = (j : ℝ) * ‖z - 1‖ := by ring
  have hsum : ∑ j ∈ Finset.range q, (z ^ j - 1) = (∑ j ∈ Finset.range q, z ^ j) - q := by
    rw [Finset.sum_sub_distrib]
    simp
  have hid : z ^ q - 1 - (q : ℂ) * (z - 1) = (z - 1) * ∑ j ∈ Finset.range q, (z ^ j - 1) := by
    rw [hsum, ← geom_sum_mul]
    ring
  rw [hid, norm_mul]
  have hsum_bound : ‖∑ j ∈ Finset.range q, (z ^ j - 1)‖ ≤
      (q : ℝ) * ((q : ℝ) - 1) / 2 * ‖z - 1‖ := by
    calc
      ‖∑ j ∈ Finset.range q, (z ^ j - 1)‖ ≤ ∑ j ∈ Finset.range q, ‖z ^ j - 1‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range q, (j : ℝ) * ‖z - 1‖ := by
        refine Finset.sum_le_sum fun j _ => hterm j
      _ = (∑ j ∈ Finset.range q, (j : ℝ)) * ‖z - 1‖ := by rw [Finset.sum_mul]
      _ = (q : ℝ) * ((q : ℝ) - 1) / 2 * ‖z - 1‖ := by
        have hq1 : 1 ≤ q := hq
        have h2 : (∑ j ∈ Finset.range q, (j : ℝ)) * 2 = (q : ℝ) * ((q : ℝ) - 1) := by
          have h := congrArg (fun n : ℕ => (n : ℝ)) (Finset.sum_range_id_mul_two q)
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_sum] at h
          simpa using h
        have hsum_id : (∑ j ∈ Finset.range q, (j : ℝ)) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
          linarith
        rw [hsum_id]
  calc
    ‖z - 1‖ * ‖∑ j ∈ Finset.range q, (z ^ j - 1)‖
        ≤ ‖z - 1‖ * ((q : ℝ) * ((q : ℝ) - 1) / 2 * ‖z - 1‖) := by
          gcongr
    _ = (q : ℝ) * ((q : ℝ) - 1) / 2 * ‖z - 1‖ ^ 2 := by ring

/-- The real characteristic deficit grows at most quadratically at integer frequencies. -/
private theorem one_sub_re_charFun_smul_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsProbabilityMeasure μ] (v : E) {q : ℕ} (hq : 0 < q) :
    1 - (charFun μ ((q : ℝ) • v)).re ≤
      (q : ℝ) ^ 2 * (1 - (charFun μ v).re) := by
  let Z : E → ℂ := fun x => cexp (⟪x, v⟫ * I)
  have hZ_norm (x : E) : ‖Z x‖ = 1 := by simp [Z, Complex.norm_exp_ofReal_mul_I]
  have hZ_int : Integrable Z μ := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)
    rw [hZ_norm x]
  have hZq_int : Integrable (fun x : E => (Z x) ^ q) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)
    rw [norm_pow, hZ_norm x, one_pow]
  have hconst : Integrable (fun _ : E => (1 : ℂ)) μ := integrable_const _
  have hZminus : Integrable (fun x : E => Z x - 1) μ := hZ_int.sub hconst
  have hZq_char : ∫ x, (Z x) ^ q ∂μ = charFun μ ((q : ℝ) • v) := by
    have hpow : ∀ x : E, (Z x) ^ q = cexp (⟪x, (q : ℝ) • v⟫ * I) := by
      intro x
      change (cexp (⟪x, v⟫ * I)) ^ q = cexp (⟪x, (q : ℝ) • v⟫ * I)
      rw [← Complex.exp_nat_mul]
      congr 1
      rw [inner_smul_right]
      push_cast
      ring
    simp_rw [hpow]
    rw [charFun_apply]
  have hZ_char : ∫ x, Z x ∂μ = charFun μ v := by
    rw [charFun_apply]
  have hnorm_sq_pt (x : E) : ‖Z x - 1‖ ^ 2 = 2 * (1 - (Z x).re) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    have hZns : Complex.normSq (Z x) = 1 := by
      rw [← Complex.sq_norm, hZ_norm x]
      norm_num
    simp [hZns]
    ring
  have hnorm_sq_int : ∫ x, ‖Z x - 1‖ ^ 2 ∂μ = 2 * (1 - (charFun μ v).re) := by
    simp_rw [hnorm_sq_pt]
    rw [integral_const_mul]
    have hre_int : ∫ x, (Z x).re ∂μ = (charFun μ v).re := by
      have hcomm := integral_re hZ_int
      rw [hZ_char] at hcomm
      simpa [RCLike.re_eq_complex_re] using hcomm
    have hint_re : Integrable (fun x => (Z x).re) μ :=
      Complex.reCLM.integrable_comp hZ_int
    rw [integral_sub (integrable_const 1) hint_re]
    have hre_const : ∫ _x : E, (1 : ℝ) ∂μ = 1 := by
      rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one]
      simp
    rw [hre_const, hre_int]
  have hpoint : ∀ x : E, ‖(Z x) ^ q - 1 - (q : ℂ) * (Z x - 1)‖ ≤
      (q : ℝ) * ((q : ℝ) - 1) / 2 * ‖Z x - 1‖ ^ 2 :=
    fun x => norm_pow_sub_one_sub_mul_sub_one_le (hZ_norm x) hq
  have hint_f : Integrable (fun x : E => (Z x) ^ q - 1 - (q : ℂ) * (Z x - 1)) μ := by
    refine Integrable.of_bound (by fun_prop) (2 + 2 * (q : ℝ)) (ae_of_all _ fun x => ?_)
    have h1 : ‖(Z x) ^ q - 1‖ ≤ 2 := by
      calc
        ‖(Z x) ^ q - 1‖ ≤ ‖(Z x) ^ q‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hZ_norm x, one_pow]; norm_num
    have h2 : ‖(q : ℂ) * (Z x - 1)‖ ≤ 2 * (q : ℝ) := by
      rw [norm_mul]
      have hqnorm : ‖(q : ℂ)‖ = (q : ℝ) := by
        rw [show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg q)]
      rw [hqnorm]
      have hZn : ‖Z x - 1‖ ≤ 2 := by
        calc
          ‖Z x - 1‖ ≤ ‖Z x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [hZ_norm x]; norm_num
      exact (mul_le_mul_of_nonneg_left hZn (show (0 : ℝ) ≤ (q : ℝ) from Nat.cast_nonneg q)).trans_eq
        (by ring)
    calc
      ‖(Z x) ^ q - 1 - (q : ℂ) * (Z x - 1)‖ ≤ ‖(Z x) ^ q - 1‖ + ‖(q : ℂ) * (Z x - 1)‖ :=
        norm_sub_le _ _
      _ ≤ 2 + 2 * (q : ℝ) := by linarith
  have hint_norm : Integrable (fun x : E => ‖(Z x) ^ q - 1 - (q : ℂ) * (Z x - 1)‖) μ :=
    hint_f.norm
  have hint_g : Integrable (fun x : E => (q : ℝ) * ((q : ℝ) - 1) / 2 * ‖Z x - 1‖ ^ 2) μ := by
    refine Integrable.of_bound (by fun_prop) (2 * (q : ℝ) ^ 2) (ae_of_all _ fun x => ?_)
    have hZn : ‖Z x - 1‖ ≤ 2 := by
      calc
        ‖Z x - 1‖ ≤ ‖Z x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [hZ_norm x]; norm_num
    have hsq : ‖Z x - 1‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (Z x - 1)]
    have hq1 : 1 ≤ q := hq
    have hcoef : 0 ≤ (q : ℝ) * ((q : ℝ) - 1) / 2 := by
      have : (0 : ℝ) ≤ (q : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        linarith
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcoef (sq_nonneg _))]
    have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    calc
      (q : ℝ) * ((q : ℝ) - 1) / 2 * ‖Z x - 1‖ ^ 2
          ≤ (q : ℝ) * ((q : ℝ) - 1) / 2 * 4 := by
            gcongr
      _ = 2 * ((q : ℝ) * ((q : ℝ) - 1)) := by ring
      _ ≤ 2 * (q : ℝ) ^ 2 := by nlinarith
  have hbound : ‖∫ x, ((Z x) ^ q - 1 - (q : ℂ) * (Z x - 1)) ∂μ‖ ≤
      (q : ℝ) * ((q : ℝ) - 1) * (1 - (charFun μ v).re) := by
    have h1 := norm_integral_le_integral_norm (μ := μ) (fun x : E => (Z x) ^ q - 1 - (q : ℂ) * (Z x - 1))
    have h2 : ∫ x, ‖(Z x) ^ q - 1 - (q : ℂ) * (Z x - 1)‖ ∂μ ≤
        ∫ x, ((q : ℝ) * ((q : ℝ) - 1) / 2 * ‖Z x - 1‖ ^ 2) ∂μ :=
      integral_mono hint_norm hint_g (fun x => hpoint x)
    have h3 : ∫ x, ((q : ℝ) * ((q : ℝ) - 1) / 2 * ‖Z x - 1‖ ^ 2) ∂μ =
        (q : ℝ) * ((q : ℝ) - 1) * (1 - (charFun μ v).re) := by
      rw [integral_const_mul, hnorm_sq_int]
      ring
    calc
      ‖∫ x, ((Z x) ^ q - 1 - (q : ℂ) * (Z x - 1)) ∂μ‖
          ≤ ∫ x, ‖(Z x) ^ q - 1 - (q : ℂ) * (Z x - 1)‖ ∂μ := h1
      _ ≤ ∫ x, ((q : ℝ) * ((q : ℝ) - 1) / 2 * ‖Z x - 1‖ ^ 2) ∂μ := h2
      _ = (q : ℝ) * ((q : ℝ) - 1) * (1 - (charFun μ v).re) := h3
  have hLHS : ∫ x, ((Z x) ^ q - 1 - (q : ℂ) * (Z x - 1)) ∂μ =
      charFun μ ((q : ℝ) • v) - 1 - (q : ℂ) * (charFun μ v - 1) := by
    have hint_q : Integrable (fun x : E => (q : ℂ) * (Z x - 1)) μ :=
      hZminus.const_mul (q : ℂ)
    calc
      ∫ x, ((Z x) ^ q - 1 - (q : ℂ) * (Z x - 1)) ∂μ =
          (∫ x, ((Z x) ^ q - 1) ∂μ) - ∫ x, (q : ℂ) * (Z x - 1) ∂μ :=
        integral_sub (hZq_int.sub hconst) hint_q
      _ = (∫ x, (Z x) ^ q ∂μ - ∫ x, (1 : ℂ) ∂μ) -
          (q : ℂ) * ∫ x, (Z x - 1) ∂μ := by
        have h1 : ∫ x, ((Z x) ^ q - 1) ∂μ = ∫ x, (Z x) ^ q ∂μ - ∫ x, (1 : ℂ) ∂μ :=
          integral_sub hZq_int hconst
        have h2 : ∫ x, (q : ℂ) * (Z x - 1) ∂μ = (q : ℂ) * ∫ x, (Z x - 1) ∂μ :=
          integral_const_mul _ _
        rw [h1, h2]
      _ = (charFun μ ((q : ℝ) • v) - 1) - (q : ℂ) * (charFun μ v - 1) := by
        have hint_one : ∫ x, (1 : ℂ) ∂μ = 1 := by
          rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one]
          simp
        have h3 : ∫ x, (Z x - 1) ∂μ = ∫ x, Z x ∂μ - ∫ x, (1 : ℂ) ∂μ :=
          integral_sub hZ_int hconst
        rw [hZq_char, hint_one, h3, hZ_char, hint_one]
      _ = charFun μ ((q : ℝ) • v) - 1 - (q : ℂ) * (charFun μ v - 1) := by ring
  have hres : ‖charFun μ ((q : ℝ) • v) - 1 - (q : ℂ) * (charFun μ v - 1)‖ ≤
      (q : ℝ) * ((q : ℝ) - 1) * (1 - (charFun μ v).re) := by
    rw [← hLHS]
    exact hbound
  have hup : (1 - (charFun μ ((q : ℝ) • v)).re) -
      (q : ℝ) * (1 - (charFun μ v).re) ≤
      ‖charFun μ ((q : ℝ) • v) - 1 - (q : ℂ) * (charFun μ v - 1)‖ := by
    calc
      (1 - (charFun μ ((q : ℝ) • v)).re) - (q : ℝ) * (1 - (charFun μ v).re) =
          -(charFun μ ((q : ℝ) • v) - 1 - (q : ℂ) * (charFun μ v - 1)).re := by
        simp [Complex.sub_re, Complex.mul_re] ; ring
      _ ≤ |(charFun μ ((q : ℝ) • v) - 1 - (q : ℂ) * (charFun μ v - 1)).re| :=
        neg_le_abs _
      _ ≤ _ := Complex.abs_re_le_norm _
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  nlinarith

/-- The characteristic function at zero of a probability law is one. -/
private theorem charFun_zero_prob {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] : charFun μ 0 = 1 := by
  rw [charFun_zero, measureReal_def, measure_univ, ENNReal.toReal_one]
  norm_num

/-- Weak convergence gives a fixed small ball on which the characteristic functions are eventually
close to one, uniformly over the sequence and the ball. -/
private theorem exists_eventually_charFun_near_one {d : ℕ}
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {ρ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} (hμ : Tendsto μ atTop (𝓝 ρ)) :
    ∃ r > 0, ∀ᶠ n in atTop, ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ r →
      ‖charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) v - 1‖ < 1 / 2 := by
  have hcont : ContinuousAt (charFun (ρ : Measure (EuclideanSpace ℝ (Fin d)))) 0 :=
    continuous_charFun.continuousAt
  obtain ⟨δ, hδ, hδball⟩ := Metric.continuousAt_iff.mp hcont (1 / 4) (by norm_num)
  have hρsmall : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ δ / 2 →
      ‖charFun (ρ : Measure (EuclideanSpace ℝ (Fin d))) v - 1‖ < 1 / 4 := by
    intro v hv
    have h := hδball (x := v) (by rw [dist_zero_right]; linarith)
    rwa [dist_eq_norm', charFun_zero_prob, norm_sub_rev] at h
  have hunif := (Metric.tendstoUniformlyOn_iff.mp
    (Kallenberg.uniformOn_charFun_of_weak_convergence μ ρ hμ
      (s := Metric.closedBall 0 (δ / 2)) Metric.isBounded_closedBall)) (1 / 4) (by norm_num)
  refine ⟨δ / 2, by positivity, ?_⟩
  filter_upwards [hunif] with n hn v hv
  have hvball : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (δ / 2) := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  have h1 := hn v hvball
  rw [dist_eq_norm'] at h1
  have h2 := hρsmall v hv
  calc
    ‖charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) v - 1‖ ≤
        ‖charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) v -
          charFun (ρ : Measure (EuclideanSpace ℝ (Fin d))) v‖ +
        ‖charFun (ρ : Measure (EuclideanSpace ℝ (Fin d))) v - 1‖ := by
      rw [show charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) v - 1 =
        (charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) v -
          charFun (ρ : Measure (EuclideanSpace ℝ (Fin d))) v) +
        (charFun (ρ : Measure (EuclideanSpace ℝ (Fin d))) v - 1) by ring]
      exact norm_add_le _ _
    _ < 1 / 4 + 1 / 4 := add_lt_add h1 h2
    _ = 1 / 2 := by norm_num

/-- The image of a probability measure under an almost-everywhere measurable map is a probability
measure. -/
private theorem isProbabilityMeasure_map_of_aemeasurable {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → E}
    (hf : AEMeasurable f P) : IsProbabilityMeasure (P.map f) := by
  constructor
  rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ]
  simp

/-- The characteristic function of the law of a sum of independent random vectors is the product
of the term characteristic functions. -/
private theorem charFun_eq_prod_of_hasLaw_sum {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure Ω} {m : ℕ} {X : Fin m → Ω → E}
    (hX : ∀ j, AEMeasurable (X j) P) (hind : iIndepFun X P) {ν : Measure E}
    (hν : HasLaw (fun ω ↦ ∑ j, X j ω) ν P) (u : E) :
    charFun ν u = ∏ j, charFun (P.map (X j)) u := by
  rw [← hν.map_eq, hind.charFun_map_fun_sum_eq_prod hX, Finset.prod_apply]

/-- The characteristic function of a compound Poisson law whose characteristic measure is a
probability measure. -/
private theorem charFun_compoundPoisson_prob {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν : Measure E) [IsProbabilityMeasure ν] (u : E) :
    charFun ν.compoundPoisson u = cexp (charFun ν u - 1) := by
  rw [charFun_compoundPoisson]
  congr 1
  have hint : Integrable (fun x : E ↦ cexp (⟪u, x⟫ * I)) ν := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ ?_)
    simp [Complex.norm_exp_ofReal_mul_I]
  rw [integral_sub hint (integrable_const 1)]
  have h1 : (∫ x, cexp (⟪u, x⟫ * I) ∂ν) = charFun ν u := by
    rw [charFun_apply]
    congr 1
    ext x
    rw [real_inner_comm]
  rw [h1, integral_const]
  simp [measureReal_def]

/-- The law of the difference between two independent copies, expressed as a product-measure
image. -/
private noncomputable def symmLawVector {E : Type*} [MeasurableSpace E] [Sub E]
    (ν : Measure E) : Measure E := (ν.prod ν).map fun p ↦ p.1 - p.2

/-- The symmetrization of a probability law is a probability law. -/
private instance isProbabilityMeasure_symmLawVector {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [OpensMeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (symmLawVector ν) := by
  unfold symmLawVector
  infer_instance

/-- The characteristic function of a symmetrized law is the squared modulus of the original
characteristic function. -/
private theorem charFun_symmLawVector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν : Measure E) [IsProbabilityMeasure ν] (u : E) :
    charFun (symmLawVector ν) u = ((‖charFun ν u‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : charFun (symmLawVector ν) u = charFun ν u * charFun ν (-u) := by
    rw [symmLawVector, charFun_apply, integral_map (by fun_prop) (by fun_prop),
      charFun_apply, charFun_apply, ← integral_prod_mul]
    congr 1
    funext p
    rw [← Complex.exp_add]
    congr 1
    simp only [inner_sub_left, inner_neg_right, ofReal_sub, ofReal_neg]
    ring
  rw [h1, charFun_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- A finite product lower bound gives a logarithmic bound on the sum of deficits. -/
private theorem sum_one_sub_le_neg_log_prod {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha0 : ∀ i, 0 < a i) :
    ∑ i, (1 - a i) ≤ -Real.log (∏ i, a i) := by
  calc
    ∑ i, (1 - a i) ≤ ∑ i, -Real.log (a i) := by
      apply Finset.sum_le_sum
      intro i _
      linarith [Real.log_le_sub_one_of_pos (ha0 i)]
    _ = -Real.log (∏ i, a i) := by
      rw [Real.log_prod (fun i _ ↦ (ha0 i).ne')]
      simp

/-- Convergence of the original row sums gives a small-ball bound for the symmetrized term
characteristic deficits. -/
private theorem exists_eventually_sum_one_sub_norm_sq_le {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hnull : IsNullArray ξ P) (hμ : ∀ n, HasLaw (fun ω ↦ ∑ j, ξ n j ω) (μ n) P)
    {ρ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} (hconv : Tendsto μ atTop (𝓝 ρ)) :
    ∃ r > 0, ∀ᶠ n in atTop, ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ r →
      ∑ j, (1 - ‖charFun (P.map (ξ n j)) v‖ ^ 2) ≤ -Real.log (1 / 4) := by
  classical
  obtain ⟨r, hr, hn⟩ := exists_eventually_charFun_near_one hconv
  refine ⟨r, hr, ?_⟩
  filter_upwards [hn] with n hn v hv
  let z : ℂ := charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) v
  let a : Fin (m n) → ℝ := fun j ↦ ‖charFun (P.map (ξ n j)) v‖ ^ 2
  have hrow : z = ∏ j, charFun (P.map (ξ n j)) v :=
    charFun_eq_prod_of_hasLaw_sum (fun j ↦ (hnull.measurable n j).aemeasurable)
      (hnull.iIndepFun_row n) (hμ n) v
  have hprod : ∏ j, a j = ‖z‖ ^ 2 := by
    rw [hrow, norm_prod, Finset.prod_pow]
  have hz : 1 / 2 < ‖z‖ := by
    have hsmall : ‖z - 1‖ < 1 / 2 := hn v hv
    have h := norm_sub_norm_le 1 z
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hlow : 1 / 4 ≤ ∏ j, a j := by rw [hprod]; nlinarith [norm_nonneg z]
  have ha0 : ∀ j, 0 < a j := by
    intro j
    by_contra hcon
    have hj0 : a j = 0 := le_antisymm (not_lt.mp hcon) (sq_nonneg _)
    have hp0 : ∏ j, a j = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hj0
    rw [hp0] at hlow
    norm_num at hlow
  calc
    ∑ j, (1 - ‖charFun (P.map (ξ n j)) v‖ ^ 2) = ∑ j, (1 - a j) := rfl
    _ ≤ -Real.log (∏ j, a j) := sum_one_sub_le_neg_log_prod ha0
    _ ≤ -Real.log (1 / 4) := by
      have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 4) hlow
      linarith

/-- Convergence of the recentered compound-Poisson row sums gives a small-ball bound for the real
characteristic deficits of the centered terms. -/
private theorem exists_eventually_sum_one_sub_re_le {d : ℕ}
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ' : (n : ℕ) → Fin (m n) → Ω' → EuclideanSpace ℝ (Fin d)}
    {μ' : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {h : ℝ}
    (hnull : IsNullArray ξ P) (hindep : ∀ n, iIndepFun (ξ' n) P')
    (hlaw : ∀ n j, HasLaw (ξ' n j)
      (P.map fun ω ↦ ξ n j ω - truncMean ξ P h n j).compoundPoisson P')
    (hμ' : ∀ n, HasLaw (fun ω ↦ ∑ j, (ξ' n j ω + truncMean ξ P h n j)) (μ' n) P')
    {ρ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} (hconv : Tendsto μ' atTop (𝓝 ρ)) :
    ∃ r > 0, ∀ᶠ n in atTop, ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ r →
      ∑ j, (1 - (charFun (P.map fun ω ↦ ξ n j ω - truncMean ξ P h n j) v).re) ≤
        -Real.log (1 / 2) := by
  classical
  obtain ⟨r, hr, hn⟩ := exists_eventually_charFun_near_one hconv
  refine ⟨r, hr, ?_⟩
  filter_upwards [hn] with n hn v hv
  let η : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d) :=
    fun n j ω ↦ ξ n j ω - truncMean ξ P h n j
  have hindrec : iIndepFun (fun j ω ↦ ξ' n j ω + truncMean ξ P h n j) P' := by
    simpa [Function.comp_def] using (hindep n).comp
      (fun j x ↦ x + truncMean ξ P h n j) (fun j ↦ by fun_prop)
  have hrow := charFun_eq_prod_of_hasLaw_sum
    (X := fun j ω ↦ ξ' n j ω + truncMean ξ P h n j)
    (fun j ↦ (hlaw n j).aemeasurable.add_const _) hindrec (hμ' n) v
  have hmap (j : Fin (m n)) : P'.map (fun ω ↦ ξ' n j ω + truncMean ξ P h n j) =
      (P'.map (ξ' n j)).map (fun x ↦ x + truncMean ξ P h n j) := by
    simpa [Function.comp_def] using
      (AEMeasurable.map_map_of_aemeasurable
        (by fun_prop : AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
          x + truncMean ξ P h n j) (P'.map (ξ' n j))) (hlaw n j).aemeasurable).symm
  have hterm (j : Fin (m n)) :
      ‖charFun (P'.map (fun ω ↦ ξ' n j ω + truncMean ξ P h n j)) v‖ =
        Real.exp ((charFun (P.map (η n j)) v).re - 1) := by
    haveI : IsProbabilityMeasure (P.map (η n j)) :=
      isProbabilityMeasure_map_of_aemeasurable ((hnull.measurable n j).sub measurable_const).aemeasurable
    rw [hmap j, charFun_map_add_const, (hlaw n j).map_eq, charFun_compoundPoisson_prob,
      norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp]
    simp only [η, Complex.sub_re, Complex.one_re]
  have hnorm : ‖charFun (μ' n : Measure (EuclideanSpace ℝ (Fin d))) v‖ =
      Real.exp (-∑ j, (1 - (charFun (P.map (η n j)) v).re)) := by
    rw [hrow, norm_prod]
    simp_rw [hterm]
    rw [← Real.exp_sum]
    congr 1
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hz : 1 / 2 < Real.exp (-∑ j, (1 - (charFun (P.map (η n j)) v).re)) := by
    rw [← hnorm]
    have hsmall := hn v hv
    have h := norm_sub_norm_le 1 (charFun (μ' n : Measure (EuclideanSpace ℝ (Fin d))) v)
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hz.le
  rw [Real.log_exp] at hlog
  change ∑ j, (1 - (charFun (P.map (η n j)) v).re) ≤ -Real.log (1 / 2)
  linarith

/-- A small-ball bound on a row of real characteristic deficits extends to a quadratic global
bound. -/
private theorem exists_global_sum_one_sub_re_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {m : ℕ → ℕ} {ν : (n : ℕ) → Fin (m n) → Measure E}
    [∀ n j, IsProbabilityMeasure (ν n j)] {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hsmall : ∀ᶠ n in atTop, ∀ v : E, ‖v‖ ≤ r →
      ∑ j, (1 - (charFun (ν n j) v).re) ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, ∀ v : E,
      ∑ j, (1 - (charFun (ν n j) v).re) ≤ D * (1 + ‖v‖ ^ 2) := by
  classical
  refine ⟨8 * C * (1 + r⁻¹ ^ 2), by positivity, ?_⟩
  filter_upwards [hsmall] with n hn v
  let x : ℝ := ‖v‖ / r
  let q : ℕ := ⌈x⌉₊ + 1
  let w : E := (q : ℝ)⁻¹ • v
  have hx0 : 0 ≤ x := div_nonneg (norm_nonneg _) hr.le
  have hq : 0 < q := Nat.succ_pos _
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hxq : x ≤ (q : ℝ) := by
    have hceil : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have hqdef : (q : ℝ) = (⌈x⌉₊ : ℝ) + 1 := by
      dsimp [q]
      push_cast
      rfl
    rw [hqdef]
    linarith
  have hq_x : (q : ℝ) < x + 2 := by
    have hceil : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
    dsimp [q]
    push_cast
    linarith
  have hqw : (q : ℝ) • w = v := by
    dsimp [w]
    rw [smul_smul, mul_inv_cancel₀ hqR.ne', one_smul]
  have hw : ‖w‖ ≤ r := by
    rw [show ‖w‖ = (q : ℝ)⁻¹ * ‖v‖ by
      dsimp [w]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]]
    rw [inv_mul_le_iff₀ hqR]
    change ‖v‖ ≤ (q : ℝ) * r
    exact (div_le_iff₀ hr).mp hxq
  have hscale (j : Fin (m n)) := one_sub_re_charFun_smul_le (μ := ν n j) w hq
  have hrow : ∑ j, (1 - (charFun (ν n j) v).re) ≤
      (q : ℝ) ^ 2 * C := by
    rw [← hqw]
    calc
      ∑ j, (1 - (charFun (ν n j) ((q : ℝ) • w)).re) ≤
          ∑ j, (q : ℝ) ^ 2 * (1 - (charFun (ν n j) w).re) := by
        apply Finset.sum_le_sum
        intro j _
        exact hscale j
      _ = (q : ℝ) ^ 2 * ∑ j, (1 - (charFun (ν n j) w).re) := by rw [Finset.mul_sum]
      _ ≤ (q : ℝ) ^ 2 * C := mul_le_mul_of_nonneg_left (hn w hw) (sq_nonneg _)
  have hqq : (q : ℝ) * (q : ℝ) < (x + 2) * (x + 2) :=
    mul_self_lt_mul_self hqR.le hq_x
  have hq2 : (q : ℝ) ^ 2 ≤ 8 * (1 + x ^ 2) := by nlinarith [sq_nonneg x]
  calc
    ∑ j, (1 - (charFun (ν n j) v).re) ≤ (q : ℝ) ^ 2 * C := hrow
    _ ≤ (8 * (1 + x ^ 2)) * C := mul_le_mul_of_nonneg_right hq2 hC
    _ ≤ (8 * C * (1 + r⁻¹ ^ 2)) * (1 + ‖v‖ ^ 2) := by
      have hp : 0 ≤ r⁻¹ ^ 2 * ‖v‖ ^ 2 := by positivity
      have hle : 1 + r⁻¹ ^ 2 * ‖v‖ ^ 2 ≤ (1 + r⁻¹ ^ 2) * (1 + ‖v‖ ^ 2) := by
        nlinarith [sq_nonneg r⁻¹, sq_nonneg ‖v‖]
      calc
        (8 * (1 + (‖v‖ / r) ^ 2)) * C = (8 * C) * (1 + r⁻¹ ^ 2 * ‖v‖ ^ 2) := by
          field_simp
        _ ≤ (8 * C) * ((1 + r⁻¹ ^ 2) * (1 + ‖v‖ ^ 2)) := by
          exact mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (8 * C * (1 + r⁻¹ ^ 2)) * (1 + ‖v‖ ^ 2) := by ring

/-- Gaussian averaging converts a global quadratic bound on real characteristic deficits into a
bound on the row sum of truncated second moments. -/
private theorem exists_eventually_sum_min_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {m : ℕ → ℕ} {ν : (n : ℕ) → Fin (m n) → Measure E}
    [∀ n j, IsProbabilityMeasure (ν n j)] {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hsmall : ∀ᶠ n in atTop, ∀ v : E, ‖v‖ ≤ r →
      ∑ j, (1 - (charFun (ν n j) v).re) ≤ C) :
    ∃ K : ℝ, ∀ᶠ n in atTop,
      ∑ j, (∫ x, min (‖x‖ ^ 2) 1 ∂(ν n j)) ≤ K := by
  classical
  obtain ⟨D, hD, hglobal⟩ := exists_global_sum_one_sub_re_le hr hC hsmall
  let δ : ℝ := min r 1
  have hδ : 0 < δ := lt_min hr zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  let G : Measure E := stdGaussian E
  have hG2 : Integrable (fun u : E ↦ ‖u‖ ^ 2) G := by
    simpa [G, id] using (IsGaussian.memLp_two_id (μ := G)).integrable_norm_pow (by norm_num)
  let M : ℝ := ∫ u, ‖u‖ ^ 2 ∂G
  refine ⟨4 * D * (1 + δ ^ 2 * M) / δ ^ 2, ?_⟩
  filter_upwards [hglobal] with n hn
  let A : Fin (m n) → E → ℝ := fun j v ↦ 1 - (charFun (ν n j) v).re
  let Q : Fin (m n) → ℝ := fun j ↦ ∫ x, min (‖x‖ ^ 2) 1 ∂(ν n j)
  have hAδ (j : Fin (m n)) : Integrable (fun u : E ↦ A j (δ • u)) G := by
    apply Integrable.of_bound (by fun_prop) 2
    filter_upwards with u
    rw [show A j (δ • u) = (1 - charFun (ν n j) (δ • u)).re by rfl]
    simpa [Real.norm_eq_abs] using
      (Complex.abs_re_le_norm (1 - charFun (ν n j) (δ • u))).trans norm_one_sub_charFun_le_two
  have hnormsmul : (fun u : E ↦ ‖δ • u‖ ^ 2) = (fun u ↦ δ ^ 2 * ‖u‖ ^ 2) := by
    funext u
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hpoly : Integrable (fun u : E ↦ D * (1 + ‖δ • u‖ ^ 2)) G := by
    apply Integrable.const_mul
    apply Integrable.add (integrable_const _)
    rw [hnormsmul]
    exact hG2.const_mul _
  have hpolyint : (∫ u, D * (1 + ‖δ • u‖ ^ 2) ∂G) = D * (1 + δ ^ 2 * M) := by
    rw [integral_const_mul, integral_add (integrable_const _) (by rw [hnormsmul]; exact hG2.const_mul _),
      hnormsmul, integral_const_mul, integral_const]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    rfl
  have hcoef : (δ ^ 2 / 4) * ∑ j, Q j ≤ D * (1 + δ ^ 2 * M) := by
    calc
      (δ ^ 2 / 4) * ∑ j, Q j = ∑ j, (δ ^ 2 / 4) * Q j := by rw [Finset.mul_sum]
      _ ≤ ∑ j, (∫ u, A j (δ • u) ∂G) := by
        apply Finset.sum_le_sum
        intro j _
        exact gaussian_avg_min_sq_le (ν n j) hδ hδ1
      _ = ∫ u, ∑ j, A j (δ • u) ∂G := by
        rw [integral_finsetSum _ (fun j _ ↦ hAδ j)]
      _ ≤ ∫ u, D * (1 + ‖δ • u‖ ^ 2) ∂G := by
        apply integral_mono
        · exact integrable_finsetSum _ (fun j _ ↦ hAδ j)
        · exact hpoly
        · intro u
          exact hn (δ • u)
      _ = D * (1 + δ ^ 2 * M) := hpolyint
  have hδ2 : 0 < δ ^ 2 / 4 := by positivity
  rw [show 4 * D * (1 + δ ^ 2 * M) / δ ^ 2 = D * (1 + δ ^ 2 * M) / (δ ^ 2 / 4) by ring]
  change (∑ j, Q j) ≤ D * (1 + δ ^ 2 * M) / (δ ^ 2 / 4)
  exact (le_div_iff₀ hδ2).2 (by simpa [mul_comm] using hcoef)

/-- Nullness in lower-integral form also gives convergence of the row suprema of the real truncated
first moments. -/
private theorem tendsto_iSup_integral_min_norm_one {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → E} (hnull : IsNullArray ξ P) :
    Tendsto (fun n ↦ ⨆ j, ∫ ω, min ‖ξ n j ω‖ 1 ∂P) atTop (𝓝 0) := by
  have hsup_ne_top (n : ℕ) : (⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) ≠ ∞ := by
    apply ne_of_lt
    calc
      (⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂P := by
        apply iSup_le
        intro j
        exact lintegral_mono fun ω ↦ min_le_right _ _
      _ = 1 := by simp
      _ < ∞ := by simp
  have hreal := (ENNReal.tendsto_toReal_zero_iff hsup_ne_top).mpr hnull.tendsto_iSup_lintegral
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hreal
  · intro n
    cases isEmpty_or_nonempty (Fin (m n)) with
    | inl he => simp
    | inr he =>
      letI := he
      let j : Fin (m n) := Classical.arbitrary _
      have hbdd : BddAbove (Set.range fun j : Fin (m n) ↦ ∫ ω, min ‖ξ n j ω‖ 1 ∂P) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨j, rfl⟩
        have hint : Integrable (fun ω ↦ min ‖ξ n j ω‖ 1) P := by
          apply Integrable.of_bound
            ((hnull.measurable n j).norm.min measurable_const).aestronglyMeasurable 1
          filter_upwards with ω
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
          exact min_le_right _ _
        calc
          (∫ ω, min ‖ξ n j ω‖ 1 ∂P) ≤ ∫ _, (1 : ℝ) ∂P :=
            integral_mono hint (integrable_const _) fun ω ↦ min_le_right _ _
          _ = 1 := by simp
      exact (integral_nonneg fun ω ↦ le_min (norm_nonneg _) zero_le_one).trans (le_ciSup hbdd j)
  · intro n
    cases isEmpty_or_nonempty (Fin (m n)) with
    | inl he => simp
    | inr he =>
      letI := he
      apply ciSup_le
      intro j
      rw [Kallenberg.Internal.LimitTheorems.MeasureTheory.integral_min_norm_one_eq_toReal
        (hnull.measurable n j).aemeasurable]
      exact ENNReal.toReal_mono (hsup_ne_top n)
        (le_iSup (fun j ↦ ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) j)

/-- A pointwise truncation controls a tail by the real truncated first moment. -/
private theorem measureReal_norm_tail_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E} (hX : Measurable X)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε < ‖X ω‖} ≤ (min ε 1)⁻¹ * ∫ ω, min ‖X ω‖ 1 ∂P := by
  let S : Set Ω := {ω | ε < ‖X ω‖}
  let c : ℝ := (min ε 1)⁻¹
  have hS : MeasurableSet S := measurableSet_lt measurable_const hX.norm
  have hc : 0 ≤ c := inv_nonneg.mpr (le_min hε.le zero_le_one)
  have hmin : Integrable (fun ω ↦ min ‖X ω‖ 1) P := by
    apply Integrable.of_bound (hX.norm.min measurable_const).aestronglyMeasurable 1
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
    exact min_le_right _ _
  have hpoint : ∀ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ≤ c * min ‖X ω‖ 1 := by
    intro ω
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      have hle : min ε 1 ≤ min ‖X ω‖ 1 := min_le_min hω.le le_rfl
      have hpos : 0 < min ε 1 := lt_min hε zero_lt_one
      calc
        (1 : ℝ) = c * min ε 1 := by dsimp [c]; rw [inv_mul_cancel₀ hpos.ne']
        _ ≤ c * min ‖X ω‖ 1 := mul_le_mul_of_nonneg_left hle hc
    · rw [Set.indicator_of_notMem hω]
      exact mul_nonneg hc (le_min (norm_nonneg _) zero_le_one)
  calc
    P.real {ω | ε < ‖X ω‖} = ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
      rw [integral_indicator_const _ hS]
      simp [S, measureReal_def]
    _ ≤ ∫ ω, c * min ‖X ω‖ 1 ∂P :=
      integral_mono ((integrable_const _).indicator hS) (hmin.const_mul _) hpoint
    _ = c * ∫ ω, min ‖X ω‖ 1 ∂P := by rw [integral_const_mul]

/-- Every fixed tail level is uniformly small eventually along a null array. -/
private theorem eventually_measureReal_norm_tail_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → E} (hnull : IsNullArray ξ P)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ j, P.real {ω | ε < ‖ξ n j ω‖} ≤ η := by
  let a : (n : ℕ) → Fin (m n) → ℝ := fun n j ↦ ∫ ω, min ‖ξ n j ω‖ 1 ∂P
  have ha : Tendsto (fun n ↦ ⨆ j, a n j) atTop (𝓝 0) := tendsto_iSup_integral_min_norm_one hnull
  have hc : 0 < (min ε 1)⁻¹ := inv_pos.mpr (lt_min hε zero_lt_one)
  have hev : ∀ᶠ n in atTop, (min ε 1)⁻¹ * (⨆ j, a n j) < η := by
    have hlim : Tendsto (fun n ↦ (min ε 1)⁻¹ * (⨆ j, a n j)) atTop (𝓝 0) := by
      simpa using ha.const_mul (min ε 1)⁻¹
    exact hlim.eventually (Iio_mem_nhds hη)
  filter_upwards [hev] with n hn j
  have hbdd : BddAbove (Set.range (a n)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨j, rfl⟩
    have hnonneg : 0 ≤ a n j := integral_nonneg fun ω ↦ le_min (norm_nonneg _) zero_le_one
    have hint : Integrable (fun ω ↦ min ‖ξ n j ω‖ 1) P := by
      apply Integrable.of_bound ((hnull.measurable n j).norm.min measurable_const).aestronglyMeasurable 1
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
      exact min_le_right _ _
    calc
      a n j ≤ ∫ _, (1 : ℝ) ∂P := by
        apply integral_mono hint (integrable_const _)
        intro ω
        exact min_le_right _ _
      _ = 1 := by simp
  calc
    P.real {ω | ε < ‖ξ n j ω‖} ≤ (min ε 1)⁻¹ * a n j :=
      measureReal_norm_tail_le (hnull.measurable n j) hε
    _ ≤ (min ε 1)⁻¹ * (⨆ j, a n j) := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact le_ciSup hbdd j
    _ ≤ η := hn.le

/-- The truncated mean is controlled by a small-ball level and the corresponding tail. -/
private theorem norm_truncMean_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ n j, Measurable (ξ n j)) {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 < ε)
    (n : ℕ) (j : Fin (m n)) :
    ‖truncMean ξ P h n j‖ ≤ ε + h * P.real {ω | ε < ‖ξ n j ω‖} := by
  let A : Set Ω := {ω | ‖ξ n j ω‖ ≤ h}
  let S : Set Ω := {ω | ε < ‖ξ n j ω‖}
  have hA : MeasurableSet A := measurableSet_le (hX n j).norm measurable_const
  have hS : MeasurableSet S := measurableSet_lt measurable_const (hX n j).norm
  have hpoint : ∀ ω, ‖A.indicator (ξ n j) ω‖ ≤ ε + h * S.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    by_cases hSω : ω ∈ S
    · rw [Set.indicator_of_mem hSω]
      by_cases hAω : ω ∈ A
      · rw [Set.indicator_of_mem hAω]
        have hnorm : ‖ξ n j ω‖ ≤ h := hAω
        have hh : 0 ≤ h := (norm_nonneg (ξ n j ω)).trans hnorm
        linarith
      · rw [Set.indicator_of_notMem hAω, norm_zero]
        exact add_nonneg hε.le (mul_nonneg hh (by positivity))
    · rw [Set.indicator_of_notMem hSω, mul_zero, add_zero]
      by_cases hAω : ω ∈ A
      · rw [Set.indicator_of_mem hAω]
        exact not_lt.mp hSω
      · rw [Set.indicator_of_notMem hAω, norm_zero]
        exact hε.le
  calc
    ‖truncMean ξ P h n j‖ = ‖∫ ω, A.indicator (ξ n j) ω ∂P‖ := by
      rw [truncMean, integral_indicator hA]
    _ ≤ ∫ ω, (ε + h * S.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P := by
      apply norm_integral_le_of_norm_le
        ((integrable_const _).add (((integrable_const (1 : ℝ)).indicator hS).const_mul h))
      filter_upwards with ω
      exact hpoint ω
    _ = ε + h * P.real {ω | ε < ‖ξ n j ω‖} := by
      rw [integral_add (integrable_const _)
        (((integrable_const (1 : ℝ)).indicator hS).const_mul h),
        integral_const, integral_const_mul, integral_indicator_const _ hS]
      simp [S, measureReal_def]

/-- The row supremum of the norms of the truncated means tends to zero. -/
private theorem tendsto_iSup_norm_truncMean {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    (hnull : IsNullArray ξ P) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n ↦ ⨆ j, ‖truncMean ξ P h n j‖) atTop (𝓝 0) := by
  have hbdd (n : ℕ) : BddAbove (Set.range fun j : Fin (m n) ↦ ‖truncMean ξ P h n j‖) := by
    refine ⟨1 + |h|, ?_⟩
    rintro _ ⟨j, rfl⟩
    have hle := norm_truncMean_le (P := P) (ξ := ξ) (h := h) (ε := 1)
      hnull.measurable hh.le (show 0 < (1 : ℝ) by norm_num) n j
    have htail : P.real {ω | 1 < ‖ξ n j ω‖} ≤ 1 := measureReal_le_one
    have hmul := mul_le_mul_of_nonneg_left htail hh.le
    calc
      ‖truncMean ξ P h n j‖ ≤ 1 + h * P.real {ω | 1 < ‖ξ n j ω‖} := hle
      _ ≤ 1 + h * 1 := by linarith
      _ ≤ 1 + |h| := by rw [mul_one]; linarith [le_abs_self h]
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards with n
    cases isEmpty_or_nonempty (Fin (m n)) with
    | inl he => simpa using ha
    | inr he =>
      letI := he
      let j : Fin (m n) := Classical.arbitrary _
      exact ha.trans_le ((norm_nonneg _).trans (le_ciSup (hbdd n) j))
  · intro b hb
    let ε : ℝ := b / 2
    let η : ℝ := b / (4 * max 1 |h|)
    have hε : 0 < ε := half_pos hb
    have hmax : 0 < max 1 |h| := lt_max_of_lt_left zero_lt_one
    have hη : 0 < η := by dsimp [η]; positivity
    have htail := eventually_measureReal_norm_tail_le hnull hε hη
    filter_upwards [htail] with n hn
    cases isEmpty_or_nonempty (Fin (m n)) with
    | inl he => simpa using hb
    | inr he =>
      letI := he
      apply lt_of_le_of_lt (ciSup_le fun j ↦ ?_) (show 3 * b / 4 < b by linarith)
      have hbound := norm_truncMean_le (P := P) (ξ := ξ) (h := h) (ε := ε)
        hnull.measurable hh.le hε n j
      have ht := hn j
      have hhabs : h ≤ max 1 |h| := (le_abs_self h).trans (le_max_right _ _)
      have htailb : h * P.real {ω | ε < ‖ξ n j ω‖} ≤ b / 4 := by
        calc
          h * P.real {ω | ε < ‖ξ n j ω‖} ≤ h * η :=
            mul_le_mul_of_nonneg_left ht hh.le
          _ ≤ max 1 |h| * η := mul_le_mul_of_nonneg_right hhabs hη.le
          _ = b / 4 := by dsimp [η]; field_simp
      change ‖truncMean ξ P h n j‖ ≤ 3 * b / 4
      dsimp [ε] at hbound
      linarith

/-- Translation of a random vector multiplies its characteristic function by a unit-modulus phase.
-/
private theorem charFun_map_sub_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → E} (hX : Measurable X)
    (b u : E) : charFun (P.map fun ω ↦ X ω - b) u =
      charFun (P.map X) u * cexp (-⟪b, u⟫ * I) := by
  have hmap : P.map (fun ω ↦ X ω - b) = (P.map X).map (fun x ↦ x + (-b)) := by
    rw [Measure.map_map (by fun_prop) hX]
    simp only [Function.comp_def, sub_eq_add_neg]
  rw [hmap, charFun_map_add_const]
  congr 2
  simp

/-- Centering by the truncated means preserves the uniform characteristic-defect limit of a null
array. -/
private theorem tendsto_iSup_norm_one_sub_charFun_centered {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    (hnull : IsNullArray ξ P) {h : ℝ} (hh : 0 < h) (u : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ ⨆ j, ‖1 - charFun (P.map fun ω ↦ ξ n j ω - truncMean ξ P h n j) u‖)
      atTop (𝓝 0) := by
  let A : ℕ → ℝ := fun n ↦ ⨆ j, ‖1 - charFun (P.map (ξ n j)) u‖
  let B : ℕ → ℝ := fun n ↦ ⨆ j, ‖truncMean ξ P h n j‖
  let C : ℕ → ℝ := fun n ↦ ⨆ j, ‖1 - charFun (P.map fun ω ↦
    ξ n j ω - truncMean ξ P h n j) u‖
  have hA : Tendsto A atTop (𝓝 0) :=
    (Kallenberg.isNullArray_iff_tendsto_iSup_norm_one_sub_charFun
      hnull.measurable hnull.iIndepFun_row).mp hnull u
  have hB : Tendsto B atTop (𝓝 0) := tendsto_iSup_norm_truncMean hnull hh
  have hright : Tendsto (fun n ↦ A n + ‖u‖ * B n) atTop (𝓝 0) := by
    simpa using hA.add (hB.const_mul ‖u‖)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hright
  · intro n
    cases isEmpty_or_nonempty (Fin (m n)) with
    | inl he => simp
    | inr he =>
      letI := he
      let j : Fin (m n) := Classical.arbitrary _
      exact (norm_nonneg _).trans (le_ciSup
        (Set.finite_range (fun j : Fin (m n) ↦ ‖1 - charFun (P.map fun ω ↦
          ξ n j ω - truncMean ξ P h n j) u‖)).bddAbove j)
  · intro n
    cases isEmpty_or_nonempty (Fin (m n)) with
    | inl he => simp [A, B]
    | inr he =>
      letI := he
      apply ciSup_le
      intro j
      haveI : IsProbabilityMeasure (P.map (ξ n j)) :=
        isProbabilityMeasure_map_of_aemeasurable (hnull.measurable n j).aemeasurable
      let z : ℂ := charFun (P.map (ξ n j)) u
      let w : ℂ := cexp (-⟪truncMean ξ P h n j, u⟫ * I)
      have hz : ‖z‖ ≤ 1 := norm_charFun_le_one _
      have hphase : ‖1 - w‖ ≤ ‖u‖ * ‖truncMean ξ P h n j‖ := by
        have hphase0 : ‖1 - w‖ ≤ ‖-⟪truncMean ξ P h n j, u⟫‖ := by
          rw [norm_sub_rev]
          convert Real.norm_exp_I_mul_ofReal_sub_one_le
            (x := -⟪truncMean ξ P h n j, u⟫) using 1
          simp [w, mul_comm]
        calc
          ‖1 - w‖ ≤ ‖-⟪truncMean ξ P h n j, u⟫‖ := hphase0
          _ = |⟪truncMean ξ P h n j, u⟫| := by simp
          _ ≤ ‖truncMean ξ P h n j‖ * ‖u‖ := abs_real_inner_le_norm _ _
          _ = ‖u‖ * ‖truncMean ξ P h n j‖ := mul_comm _ _
      have hterm : ‖1 - charFun (P.map fun ω ↦ ξ n j ω - truncMean ξ P h n j) u‖ ≤
          ‖1 - charFun (P.map (ξ n j)) u‖ + ‖u‖ * ‖truncMean ξ P h n j‖ := by
        rw [charFun_map_sub_const (hnull.measurable n j)]
        change ‖1 - z * w‖ ≤ ‖1 - z‖ + ‖u‖ * ‖truncMean ξ P h n j‖
        calc
          ‖1 - z * w‖ = ‖(1 - z) + z * (1 - w)‖ := by ring_nf
          _ ≤ ‖1 - z‖ + ‖z * (1 - w)‖ := norm_add_le _ _
          _ ≤ ‖1 - z‖ + ‖1 - w‖ := by
            rw [norm_mul]
            exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) hz) _
          _ ≤ ‖1 - z‖ + ‖u‖ * ‖truncMean ξ P h n j‖ := add_le_add_right hphase _
      calc
        ‖1 - charFun (P.map fun ω ↦ ξ n j ω - truncMean ξ P h n j) u‖ ≤
            ‖1 - charFun (P.map (ξ n j)) u‖ + ‖u‖ * ‖truncMean ξ P h n j‖ := hterm
        _ ≤ A n + ‖u‖ * B n := by
          apply add_le_add
          · exact le_ciSup (Set.finite_range (fun j : Fin (m n) ↦
              ‖1 - charFun (P.map (ξ n j)) u‖)).bddAbove j
          · exact mul_le_mul_of_nonneg_left (le_ciSup
              (Set.finite_range (fun j : Fin (m n) ↦ ‖truncMean ξ P h n j‖)).bddAbove j)
              (norm_nonneg _)

/-- On the truncation region, a bounded recentering controls the second moment by the capped second
moment. -/
private theorem setIntegral_norm_sub_sq_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν]
    (b : E) {h : ℝ} (hh : 0 < h) (hb : ‖b‖ ≤ 1) :
    (∫ x in {x | ‖x‖ ≤ h}, ‖x - b‖ ^ 2 ∂ν) ≤
      (1 + (h + 1) ^ 2) * ∫ x, min (‖x - b‖ ^ 2) 1 ∂ν := by
  let A : Set E := {x | ‖x‖ ≤ h}
  have hA : MeasurableSet A := measurableSet_le continuous_norm.measurable measurable_const
  have hf : Integrable (A.indicator fun x ↦ ‖x - b‖ ^ 2) ν := by
    apply Integrable.of_bound
      (((continuous_id.sub continuous_const).norm.pow 2).measurable.indicator hA).aestronglyMeasurable
      ((h + 1) ^ 2)
    filter_upwards with x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hx' : ‖x‖ ≤ h := hx
      have hnorm : ‖x - b‖ ≤ h + 1 := by
        calc
          ‖x - b‖ ≤ ‖x‖ + ‖b‖ := norm_sub_le _ _
          _ ≤ h + 1 := add_le_add hx' hb
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    · rw [Set.indicator_of_notMem hx, norm_zero]
      positivity
  have hg : Integrable (fun x ↦ (1 + (h + 1) ^ 2) * min (‖x - b‖ ^ 2) 1) ν := by
    apply Integrable.const_mul
    apply Integrable.of_bound
      (((continuous_id.sub continuous_const).norm.pow 2).min continuous_const).measurable.aestronglyMeasurable 1
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]
    exact min_le_right _ _
  rw [← integral_indicator hA, ← integral_const_mul]
  apply integral_mono hf hg
  intro x
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx]
    have hx' : ‖x‖ ≤ h := hx
    have hnorm : ‖x - b‖ ≤ h + 1 := by
      calc
        ‖x - b‖ ≤ ‖x‖ + ‖b‖ := norm_sub_le _ _
        _ ≤ h + 1 := add_le_add hx' hb
    change ‖x - b‖ ^ 2 ≤ (1 + (h + 1) ^ 2) * min (‖x - b‖ ^ 2) 1
    rcases le_total (‖x - b‖ ^ 2) 1 with hs | hs
    · rw [min_eq_left hs]
      nlinarith [sq_nonneg (h + 1), sq_nonneg ‖x - b‖]
    · rw [min_eq_right hs]
      nlinarith [sq_nonneg (h + 1), pow_le_pow_left₀ (norm_nonneg _) hnorm 2]
  · rw [Set.indicator_of_notMem hx]
    positivity

/-- If the recentering is at most `h / 2`, the `h`-tail is controlled by the centered capped second
moment. -/
private theorem measureReal_tail_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν]
    (b : E) {h : ℝ} (hh : 0 < h) (hb : ‖b‖ ≤ h / 2) :
    ν.real {x | h < ‖x‖} ≤ (min (h / 2) 1)⁻¹ ^ 2 * ∫ x, min (‖x - b‖ ^ 2) 1 ∂ν := by
  let S : Set E := {x | h < ‖x‖}
  let c : ℝ := (min (h / 2) 1)⁻¹ ^ 2
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_norm.measurable
  have hc : 0 ≤ c := sq_nonneg _
  have hf : Integrable (S.indicator fun _ ↦ (1 : ℝ)) ν := (integrable_const _).indicator hS
  have hg : Integrable (fun x ↦ c * min (‖x - b‖ ^ 2) 1) ν := by
    apply Integrable.const_mul
    apply Integrable.of_bound
      (((continuous_id.sub continuous_const).norm.pow 2).min continuous_const).measurable.aestronglyMeasurable 1
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]
    exact min_le_right _ _
  calc
    ν.real {x | h < ‖x‖} = ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂ν := by
      rw [integral_indicator_const _ hS]
      simp [S, measureReal_def]
    _ ≤ ∫ x, c * min (‖x - b‖ ^ 2) 1 ∂ν := by
      apply integral_mono hf hg
      intro x
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        have hx' : h < ‖x‖ := hx
        have hnorm : h / 2 < ‖x - b‖ := by
          have htri := norm_sub_norm_le x b
          linarith
        have hmin : min (h / 2) 1 ≤ min ‖x - b‖ 1 := min_le_min hnorm.le le_rfl
        have hminpos : 0 < min (h / 2) 1 := lt_min (half_pos hh) zero_lt_one
        have hsq : (min (h / 2) 1) ^ 2 ≤ min (‖x - b‖ ^ 2) 1 := by
          have hsquare : (min (h / 2) 1) ^ 2 ≤ (min ‖x - b‖ 1) ^ 2 :=
            pow_le_pow_left₀ (le_min (by positivity) zero_le_one) hmin 2
          rcases le_total ‖x - b‖ 1 with hx1 | hx1
          · rw [min_eq_left hx1] at hsquare
            rw [min_eq_left (pow_le_one₀ (norm_nonneg _) hx1)]
            exact hsquare
          · rw [min_eq_right (show 1 ≤ ‖x - b‖ ^ 2 by nlinarith)]
            exact hsquare.trans (pow_le_one₀ (le_min (norm_nonneg _) zero_le_one)
              (min_le_right _ _))
        calc
          (1 : ℝ) = c * (min (h / 2) 1) ^ 2 := by
            dsimp [c]
            rw [← mul_pow, inv_mul_cancel₀ hminpos.ne', one_pow]
          _ ≤ c * min (‖x - b‖ ^ 2) 1 := mul_le_mul_of_nonneg_left hsq hc
      · rw [Set.indicator_of_notMem hx]
        positivity
    _ = c * ∫ x, min (‖x - b‖ ^ 2) 1 ∂ν := by rw [integral_const_mul]

/-- The real sine differs from the identity by at most twice the square, with a deliberately
non-sharp global constant. -/
private theorem abs_sub_sin_le_two_sq (x : ℝ) : |x - Real.sin x| ≤ 2 * x ^ 2 := by
  rcases le_total |x| 1 with hx | hx
  · have h := Real.abs_sub_sin_le x
    have hpow : |x| ^ 3 ≤ |x| ^ 2 := pow_le_pow_of_le_one (abs_nonneg _) hx (by omega)
    rw [← sq_abs x]
    calc
      |x - Real.sin x| ≤ |x| ^ 3 / 6 := h
      _ ≤ 2 * |x| ^ 2 := by nlinarith
  · have habs : |x - Real.sin x| ≤ |x| + 1 := by
      calc
        |x - Real.sin x| ≤ |x| + |Real.sin x| := abs_sub _ _
        _ ≤ |x| + 1 := add_le_add_right (Real.abs_sin_le_one x) _
    rw [← sq_abs x]
    nlinarith [abs_nonneg x]

/-- A global second-order bound for the unitary complex exponential. -/
private theorem norm_one_sub_exp_add_mul_le (x : ℝ) :
    ‖1 - cexp (x * I) + x * I‖ ≤ x ^ 2 / 2 + 2 * x ^ 2 := by
  have hcos : |1 - Real.cos x| ≤ x ^ 2 / 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one x))]
    linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have hsin := abs_sub_sin_le_two_sq x
  calc
    ‖1 - cexp (x * I) + x * I‖ ≤ |(1 - cexp (x * I) + x * I).re| +
        |(1 - cexp (x * I) + x * I).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = |1 - Real.cos x| + |x - Real.sin x| := by
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_zero, Complex.add_im, Complex.sub_im, Complex.one_im,
        Complex.exp_ofReal_mul_I_im]
      rw [add_zero, add_zero, show 0 - Real.sin x + x = x - Real.sin x by ring]
    _ ≤ x ^ 2 / 2 + 2 * x ^ 2 := add_le_add hcos hsin
    _ = x ^ 2 / 2 + 2 * x ^ 2 := rfl

/-- The characteristic defect of a truncated-mean-centered random vector is bounded by its truncated
second moment and tail. -/
private theorem norm_one_sub_charFun_centered_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E} (hX : Measurable X) {h : ℝ} (hh : 0 < h) (u : E) :
    let b : E := ∫ ω in {ω | ‖X ω‖ ≤ h}, X ω ∂P
    let A : Set Ω := {ω | ‖X ω‖ ≤ h}
    let q : ℝ := P.real Aᶜ
    let a : ℝ := ∫ ω in A, ‖X ω - b‖ ^ 2 ∂P
    ‖1 - charFun (P.map fun ω ↦ X ω - b) u‖ ≤
      (1 / 2 + 2) * ‖u‖ ^ 2 * a + (q * (‖u‖ * ‖b‖) + 2 * q) := by
  let A : Set Ω := {ω | ‖X ω‖ ≤ h}
  let b : E := ∫ ω in A, X ω ∂P
  let q : ℝ := P.real Aᶜ
  let a : ℝ := ∫ ω in A, ‖X ω - b‖ ^ 2 ∂P
  let θ : Ω → ℝ := fun ω ↦ ⟪u, X ω - b⟫
  let F₁ : Ω → ℂ := A.indicator fun ω ↦ 1 - cexp (θ ω * I) + θ ω * I
  let F₂ : Ω → ℂ := A.indicator fun ω ↦ -(θ ω : ℂ) * I
  let F₃ : Ω → ℂ := Aᶜ.indicator fun ω ↦ 1 - cexp (θ ω * I)
  change ‖1 - charFun (P.map fun ω ↦ X ω - b) u‖ ≤
    (1 / 2 + 2) * ‖u‖ ^ 2 * a + (q * (‖u‖ * ‖b‖) + 2 * q)
  have hA : MeasurableSet A := measurableSet_le hX.norm measurable_const
  have hq : q = 1 - P.real A := by
    dsimp [q]
    exact probReal_compl_eq_one_sub hA
  have hθmeas : Measurable θ := by fun_prop
  have hθ_bound (ω : Ω) (hω : ω ∈ A) : |θ ω| ≤ ‖u‖ * (h + ‖b‖) := by
    have hx : ‖X ω‖ ≤ h := hω
    calc
      |θ ω| ≤ ‖u‖ * ‖X ω - b‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * (h + ‖b‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        calc
          ‖X ω - b‖ ≤ ‖X ω‖ + ‖b‖ := norm_sub_le _ _
          _ ≤ h + ‖b‖ := add_le_add_left hx _
  have hF₁int : Integrable F₁ P := by
    apply Integrable.of_bound (by fun_prop) ((1 / 2 + 2) * ‖u‖ ^ 2 * (h + ‖b‖) ^ 2)
    filter_upwards with ω
    dsimp [F₁, F₂, F₃]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      calc
        ‖1 - cexp (θ ω * I) + θ ω * I‖ ≤ θ ω ^ 2 / 2 + 2 * θ ω ^ 2 :=
          norm_one_sub_exp_add_mul_le _
        _ = (1 / 2 + 2) * θ ω ^ 2 := by ring
        _ ≤ (1 / 2 + 2) * ‖u‖ ^ 2 * (h + ‖b‖) ^ 2 := by
          have ht := hθ_bound ω hω
          have hs : θ ω ^ 2 ≤ ‖u‖ ^ 2 * (h + ‖b‖) ^ 2 := by
            calc
              θ ω ^ 2 = |θ ω| ^ 2 := (sq_abs _).symm
              _ ≤ (‖u‖ * (h + ‖b‖)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
              _ = ‖u‖ ^ 2 * (h + ‖b‖) ^ 2 := mul_pow _ _ 2
          nlinarith [sq_nonneg ‖u‖, sq_nonneg (h + ‖b‖)]
    · rw [Set.indicator_of_notMem hω, norm_zero]
      positivity
  have hF₂int : Integrable F₂ P := by
    apply Integrable.of_bound (by fun_prop) (‖u‖ * (h + ‖b‖))
    filter_upwards with ω
    dsimp [F₁, F₂, F₃]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact hθ_bound ω hω
    · rw [Set.indicator_of_notMem hω, norm_zero]
      positivity
  have hF₃int : Integrable F₃ P := by
    apply Integrable.of_bound
      (((by fun_prop : Measurable fun ω ↦ 1 - cexp (θ ω * I)).indicator
        hA.compl).aestronglyMeasurable) 2
    filter_upwards with ω
    by_cases hω : ω ∈ Aᶜ
    · rw [Set.indicator_of_mem hω]
      calc
        ‖1 - cexp (θ ω * I)‖ ≤ ‖(1 : ℂ)‖ + ‖cexp (θ ω * I)‖ := norm_sub_le _ _
        _ = 2 := by simp only [norm_one, Complex.norm_exp_ofReal_mul_I]; norm_num
    · rw [Set.indicator_of_notMem hω, norm_zero]
      norm_num
  have hdecomp : (fun ω ↦ 1 - cexp (θ ω * I)) = fun ω ↦ F₁ ω + F₂ ω + F₃ ω := by
    funext ω
    by_cases hω : ω ∈ A
    · simp [F₁, F₂, F₃, hω]
    · have hω' : ω ∈ Aᶜ := hω
      simp [F₁, F₂, F₃, hω, hω']
  have hexp : Integrable (fun ω ↦ cexp (θ ω * I)) P := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with ω
    simp [Complex.norm_exp_ofReal_mul_I]
  have hchar : 1 - charFun (P.map fun ω ↦ X ω - b) u = ∫ ω, (1 - cexp (θ ω * I)) ∂P := by
    rw [charFun_apply, integral_map (f := fun x : E ↦ cexp (⟪x, u⟫ * I))
      (show Measurable (fun ω ↦ X ω - b) from hX.sub measurable_const).aemeasurable (by fun_prop), integral_sub (integrable_const _) hexp]
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
      ]
    congr 2
    ext ω
    rw [real_inner_comm]
  have hvec : IntegrableOn (fun ω ↦ X ω - b) A P := by
    apply Integrable.of_bound (by fun_prop) (h + ‖b‖)
    filter_upwards [ae_restrict_mem hA] with ω hω
    exact (norm_sub_le _ _).trans (add_le_add_left hω _)
  have hXint : IntegrableOn X A P := by
    apply Integrable.of_bound (by fun_prop) h
    filter_upwards [ae_restrict_mem hA] with ω hω
    exact hω
  have hb : (∫ ω in A, (X ω - b) ∂P) = q • b := by
    rw [integral_sub hXint (integrable_const _).restrict]
    have hb0 : (∫ ω in A, X ω ∂P) = b := rfl
    rw [hb0, integral_const]
    simp only [Measure.real, Measure.restrict_apply_univ, hq]
    module
  have hθ : (∫ ω, A.indicator θ ω ∂P) = q * ⟪u, b⟫ := by
    rw [integral_indicator hA]
    have hcomm := (innerSL ℝ u).integral_comp_comm hvec
    rw [hb] at hcomm
    simpa [θ, innerSL_apply_apply, real_inner_comm, smul_eq_mul] using hcomm
  rw [integral_indicator hA] at hθ
  have hF₁ : ‖∫ ω, F₁ ω ∂P‖ ≤ (1 / 2 + 2) * ‖u‖ ^ 2 * a := by
    let R : Ω → ℝ := A.indicator fun ω ↦ (1 / 2 + 2) * θ ω ^ 2
    have hRint : Integrable R P := by
      apply Integrable.of_bound (by fun_prop) ((1 / 2 + 2) * ‖u‖ ^ 2 * (h + ‖b‖) ^ 2)
      filter_upwards with ω
      dsimp [R]
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω, abs_of_nonneg (by positivity)]
        have ht := hθ_bound ω hω
        have hs : θ ω ^ 2 ≤ ‖u‖ ^ 2 * (h + ‖b‖) ^ 2 := by
          calc
            θ ω ^ 2 = |θ ω| ^ 2 := (sq_abs _).symm
            _ ≤ (‖u‖ * (h + ‖b‖)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
            _ = ‖u‖ ^ 2 * (h + ‖b‖) ^ 2 := mul_pow _ _ 2
        nlinarith [sq_nonneg ‖u‖, sq_nonneg (h + ‖b‖)]
      · rw [Set.indicator_of_notMem hω, abs_zero]
        positivity
    calc
      ‖∫ ω, F₁ ω ∂P‖ ≤ ∫ ω, R ω ∂P := by
        apply norm_integral_le_of_norm_le hRint
        filter_upwards with ω
        dsimp [F₁, F₂, F₃, R]
        by_cases hω : ω ∈ A
        · simp only [Set.indicator_of_mem hω]
          convert norm_one_sub_exp_add_mul_le (θ ω) using 1; ring
        · simp only [Set.indicator_of_notMem hω, norm_zero]
          positivity
      _ = (1 / 2 + 2) * ∫ ω in A, θ ω ^ 2 ∂P := by
        simp only [R, Set.indicator_const_mul]
        rw [integral_const_mul, integral_indicator hA]
      _ ≤ (1 / 2 + 2) * ‖u‖ ^ 2 * a := by
        have hle : (∫ ω in A, θ ω ^ 2 ∂P) ≤ ‖u‖ ^ 2 * a := by
          rw [← integral_const_mul]
          apply integral_mono_of_nonneg
          · exact Eventually.of_forall fun ω ↦ sq_nonneg _
          · apply Integrable.const_mul
            apply Integrable.of_bound (by fun_prop) ((h + ‖b‖) ^ 2)
            filter_upwards [ae_restrict_mem hA] with ω hω
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _)
              ((norm_sub_le _ _).trans (add_le_add_left hω _)) 2
          · filter_upwards [ae_restrict_mem hA] with ω hω
            rw [← sq_abs (θ ω)]
            calc
              |θ ω| ^ 2 ≤ (‖u‖ * ‖X ω - b‖) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
              _ = ‖u‖ ^ 2 * ‖X ω - b‖ ^ 2 := mul_pow _ _ 2
        calc
          (1 / 2 + 2) * ∫ ω in A, θ ω ^ 2 ∂P ≤ (1 / 2 + 2) * (‖u‖ ^ 2 * a) := by
            exact mul_le_mul_of_nonneg_left hle (by positivity)
          _ = (1 / 2 + 2) * ‖u‖ ^ 2 * a := by ring
  have hF₂ : ‖∫ ω, F₂ ω ∂P‖ ≤ q * (‖u‖ * ‖b‖) := by
    have hF₂eq : (∫ ω, F₂ ω ∂P) = -((q * ⟪u, b⟫ : ℝ) : ℂ) * I := by
      dsimp [F₂]
      rw [integral_indicator hA]
      simp_rw [neg_mul]
      rw [integral_neg, integral_mul_const]
      have hθc : ((∫ x in A, θ x ∂P) : ℂ) = ((q * ⟪u, b⟫ : ℝ) : ℂ) := by
        exact_mod_cast hθ
      rw [hθc]
    rw [hF₂eq, norm_mul, Complex.norm_I, mul_one]
    have hq0 : 0 ≤ q := measureReal_nonneg
    have hq1 : q ≤ 1 := by rw [hq]; linarith [measureReal_nonneg (μ := P) (s := A)]
    rw [show -((q * ⟪u, b⟫ : ℝ) : ℂ) = ((-q * ⟪u, b⟫ : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hq0]
    calc
      q * |⟪u, b⟫| ≤ q * (‖u‖ * ‖b‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hq0
      _ = q * (‖u‖ * ‖b‖) := rfl
  have hF₃ : ‖∫ ω, F₃ ω ∂P‖ ≤ 2 * q := by
    let R : Ω → ℝ := Aᶜ.indicator fun _ ↦ 2
    have hRint : Integrable R P := (integrable_const _).indicator hA.compl
    calc
      ‖∫ ω, F₃ ω ∂P‖ ≤ ∫ ω, R ω ∂P := by
        apply norm_integral_le_of_norm_le hRint
        filter_upwards with ω
        dsimp [F₁, F₂, F₃, R]
        by_cases hω : ω ∈ Aᶜ
        · simp only [Set.indicator_of_mem hω]
          calc
            ‖1 - cexp (θ ω * I)‖ ≤ ‖(1 : ℂ)‖ + ‖cexp (θ ω * I)‖ := norm_sub_le _ _
            _ = 2 := by simp only [norm_one, Complex.norm_exp_ofReal_mul_I]; norm_num
        · simp only [Set.indicator_of_notMem hω, norm_zero]
          positivity
      _ = 2 * q := by
        dsimp [R]
        rw [integral_indicator hA.compl, integral_const]
        simp only [q, measureReal_def, Measure.restrict_apply_univ]
        ring
  rw [hchar, hdecomp]
  change ‖∫ ω, (F₁ + F₂ + F₃) ω ∂P‖ ≤
    (1 / 2 + 2) * ‖u‖ ^ 2 * a + (q * (‖u‖ * ‖b‖) + 2 * q)
  simp only [Pi.add_apply]
  have h₁₂ : (∫ ω, F₁ ω + F₂ ω ∂P) = (∫ ω, F₁ ω ∂P) + ∫ ω, F₂ ω ∂P :=
    integral_add hF₁int hF₂int
  have h₁₂₃ : (∫ ω, (F₁ ω + F₂ ω) + F₃ ω ∂P) =
      (∫ ω, (F₁ ω + F₂ ω) ∂P) + ∫ ω, F₃ ω ∂P :=
    integral_add (hF₁int.add hF₂int) hF₃int
  rw [h₁₂₃, h₁₂]
  calc
    ‖(∫ ω, F₁ ω ∂P) + (∫ ω, F₂ ω ∂P) + (∫ ω, F₃ ω ∂P)‖ ≤
        ‖(∫ ω, F₁ ω ∂P) + (∫ ω, F₂ ω ∂P)‖ + ‖∫ ω, F₃ ω ∂P‖ := norm_add_le _ _
    _ ≤ (‖∫ ω, F₁ ω ∂P‖ + ‖∫ ω, F₂ ω ∂P‖) + ‖∫ ω, F₃ ω ∂P‖ := by
      exact add_le_add_left (norm_add_le _ _) _
    _ ≤ ((1 / 2 + 2) * ‖u‖ ^ 2 * a + q * (‖u‖ * ‖b‖)) + 2 * q :=
      add_le_add (add_le_add hF₁ hF₂) hF₃
  simp [add_assoc]

/-- Desymmetrization of a norm tail at twice the median scale. -/
private theorem measureReal_tail_le_symm {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ν : Measure E} [IsProbabilityMeasure ν] {ε : ℝ}
    (hmed : ν.real {x | ε < ‖x‖} ≤ 1 / 2) :
    ν.real {x | 2 * ε < ‖x‖} ≤ 2 * (symmLawVector ν).real {x | ε ≤ ‖x‖} := by
  have hA : MeasurableSet {x : E | 2 * ε < ‖x‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have hB : MeasurableSet {x : E | ε < ‖x‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have hsub : {x : E | 2 * ε < ‖x‖} ×ˢ {x : E | ε < ‖x‖}ᶜ ⊆
      (fun p : E × E ↦ p.1 - p.2) ⁻¹' {x | ε ≤ ‖x‖} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt, Set.mem_preimage] at hx hy ⊢
    have htri := norm_sub_norm_le x y
    linarith
  have hprod : (ν.prod ν).real ({x : E | 2 * ε < ‖x‖} ×ˢ {x : E | ε < ‖x‖}ᶜ) =
      ν.real {x | 2 * ε < ‖x‖} * ν.real {x | ε < ‖x‖}ᶜ := by
    simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  have hmap : (symmLawVector ν).real {x | ε ≤ ‖x‖} =
      (ν.prod ν).real ((fun p : E × E ↦ p.1 - p.2) ⁻¹' {x | ε ≤ ‖x‖}) := by
    rw [symmLawVector, map_measureReal_apply (by fun_prop)
      (measurableSet_le measurable_const continuous_norm.measurable)]
  have hBc : 1 / 2 ≤ ν.real {x : E | ε < ‖x‖}ᶜ := by
    rw [probReal_compl_eq_one_sub hB]
    linarith
  have hA0 : 0 ≤ ν.real {x : E | 2 * ε < ‖x‖} := measureReal_nonneg
  calc
    ν.real {x | 2 * ε < ‖x‖} ≤
        2 * (ν.real {x | 2 * ε < ‖x‖} * ν.real {x | ε < ‖x‖}ᶜ) := by nlinarith
    _ = 2 * (ν.prod ν).real ({x : E | 2 * ε < ‖x‖} ×ˢ {x : E | ε < ‖x‖}ᶜ) := by rw [hprod]
    _ ≤ 2 * (ν.prod ν).real ((fun p : E × E ↦ p.1 - p.2) ⁻¹' {x | ε ≤ ‖x‖}) :=
      mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _)) (by norm_num)
    _ = 2 * (symmLawVector ν).real {x | ε ≤ ‖x‖} := by rw [hmap]

/-- A symmetrized capped second moment controls the original tail when the smaller tail is at most
one half. -/
private theorem measureReal_tail_le_capped_symm {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ν : Measure E} [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε)
    (hmed : ν.real {x | ε < ‖x‖} ≤ 1 / 2) :
    ν.real {x | 2 * ε < ‖x‖} ≤
      2 * (min (ε ^ 2) 1)⁻¹ * ∫ z, min (‖z‖ ^ 2) 1 ∂(symmLawVector ν) := by
  let S : Set E := {x | ε ≤ ‖x‖}
  let c : ℝ := (min (ε ^ 2) 1)⁻¹
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_norm.measurable
  have hc : 0 ≤ c := inv_nonneg.mpr (le_min (sq_nonneg _) zero_le_one)
  have hcap : Integrable (fun z ↦ min (‖z‖ ^ 2) 1) (symmLawVector ν) := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]
    exact min_le_right _ _
  have htail : (symmLawVector ν).real S ≤ c * ∫ z, min (‖z‖ ^ 2) 1 ∂(symmLawVector ν) := by
    calc
      (symmLawVector ν).real S = ∫ z, S.indicator (fun _ ↦ (1 : ℝ)) z ∂(symmLawVector ν) := by
        rw [integral_indicator_const _ hS]
        simp [S, measureReal_def]
      _ ≤ ∫ z, c * min (‖z‖ ^ 2) 1 ∂(symmLawVector ν) := by
        apply integral_mono ((integrable_const _).indicator hS) (hcap.const_mul _)
        intro z
        by_cases hz : z ∈ S
        · rw [Set.indicator_of_mem hz]
          have hz' : ε ≤ ‖z‖ := hz
          have hmin : min (ε ^ 2) 1 ≤ min (‖z‖ ^ 2) 1 := min_le_min (pow_le_pow_left₀ hε.le hz' 2) le_rfl
          have hpos : 0 < min (ε ^ 2) 1 := lt_min (pow_pos hε _) zero_lt_one
          calc
            (1 : ℝ) = c * min (ε ^ 2) 1 := by dsimp [c]; rw [inv_mul_cancel₀ hpos.ne']
            _ ≤ c * min (‖z‖ ^ 2) 1 := mul_le_mul_of_nonneg_left hmin hc
        · rw [Set.indicator_of_notMem hz]
          positivity
      _ = c * ∫ z, min (‖z‖ ^ 2) 1 ∂(symmLawVector ν) := by rw [integral_const_mul]
  calc
    ν.real {x | 2 * ε < ‖x‖} ≤ 2 * (symmLawVector ν).real S := measureReal_tail_le_symm hmed
    _ ≤ 2 * (c * ∫ z, min (‖z‖ ^ 2) 1 ∂(symmLawVector ν)) :=
      mul_le_mul_of_nonneg_left htail (by norm_num)
    _ = 2 * (min (ε ^ 2) 1)⁻¹ * ∫ z, min (‖z‖ ^ 2) 1 ∂(symmLawVector ν) := by ring

/-- The centered truncated second moment is controlled by the symmetrized capped second moment and
the median tail. -/
private theorem centered_moment_le_symm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] {ν : Measure E} [IsProbabilityMeasure ν] {h : ℝ} (hh : 0 < h)
    (hmed : ν.real {x | h / 2 < ‖x‖} ≤ 1 / 2) :
    (∫ x in {x | ‖x‖ ≤ h}, ‖x - (∫ y in {y | ‖y‖ ≤ h}, y ∂ν)‖ ^ 2 ∂ν) ≤
      ((1 + 4 * h ^ 2) + 2 * h ^ 2 * (2 * (min ((h / 2) ^ 2) 1)⁻¹)) *
        ∫ z, min (‖z‖ ^ 2) 1 ∂(symmLawVector ν) := by
  let A : Set E := {x | ‖x‖ ≤ h}
  let ρ : Measure E := ν.restrict A
  let b : E := ∫ x, x ∂ρ
  let q : ℝ := ρ.real Set.univ
  let a₀ : ℝ := ∫ x, ‖x‖ ^ 2 ∂ρ
  let a : ℝ := ∫ x, ‖x - b‖ ^ 2 ∂ρ
  let S : ℝ := ∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂(ρ.prod ρ)
  let M : ℝ := ∫ z, min (‖z‖ ^ 2) 1 ∂(symmLawVector ν)
  have hA : MeasurableSet A := measurableSet_le continuous_norm.measurable measurable_const
  have hq : q = ν.real A := by simp [q, ρ, Measure.real]
  have htail : ν.real Aᶜ = 1 - q := by rw [probReal_compl_eq_one_sub hA, hq]
  have hI : Integrable (fun x : E ↦ x) ρ := by
    apply Integrable.of_bound (by fun_prop) h
    filter_upwards [ae_restrict_mem hA] with x hx
    exact hx
  have hSq : Integrable (fun x : E ↦ ‖x‖ ^ 2) ρ := by
    apply Integrable.of_bound (by fun_prop) (h ^ 2)
    filter_upwards [ae_restrict_mem hA] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hInner : Integrable (fun p : E × E ↦ ⟪p.1, p.2⟫) (ρ.prod ρ) :=
    hI.op_fst_snd (by fun_prop) ⟨‖innerSL ℝ‖, (innerSL ℝ).le_opNorm₂⟩ hI
  have hS0 : S = 2 * q * a₀ - 2 * ‖b‖ ^ 2 := by
    change (∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂(ρ.prod ρ)) = 2 * q * a₀ - 2 * ‖b‖ ^ 2
    simp_rw [norm_sub_sq_real]
    change (∫ p, ((fun x : E × E ↦ ‖x.1‖ ^ 2) - fun x : E × E ↦ 2 * ⟪x.1, x.2⟫) p +
      ‖p.2‖ ^ 2 ∂(ρ.prod ρ)) = _
    have hadd := integral_add ((hSq.comp_fst ρ).sub (hInner.const_mul 2)) (hSq.comp_snd ρ)
    have hsub := integral_sub (hSq.comp_fst ρ) (hInner.const_mul 2)
    rw [hadd]
    change (∫ a, ‖a.1‖ ^ 2 - 2 * ⟪a.1, a.2⟫ ∂(ρ.prod ρ)) + ∫ a, ‖a.2‖ ^ 2 ∂(ρ.prod ρ) = _
    have hFst := integral_fun_fst (μ := ρ) (ν := ρ) (fun x : E ↦ ‖x‖ ^ 2)
    have hSnd := integral_fun_snd (μ := ρ) (ν := ρ) (fun x : E ↦ ‖x‖ ^ 2)
    have hcross : (∫ a : E × E, ⟪a.1, a.2⟫ ∂(ρ.prod ρ)) = ‖b‖ ^ 2 := by
      have hc := integral_prod_bilin (innerSL ℝ) hI hI
      change (∫ z : E × E, ⟪z.1, z.2⟫ ∂(ρ.prod ρ)) = ⟪b, b⟫ at hc
      exact hc.trans (real_inner_self_eq_norm_sq _)
    rw [hsub, integral_const_mul, hFst, hSnd, hcross]
    simp only [show ρ.real Set.univ = q from rfl, hq, smul_eq_mul]
    ring
  have ha : a = a₀ + (q - 2) * ‖b‖ ^ 2 := by
    change (∫ x, ‖x - b‖ ^ 2 ∂ρ) = a₀ + (q - 2) * ‖b‖ ^ 2
    have hIb : Integrable (fun x : E ↦ ⟪x, b⟫) ρ := hI.inner_const b
    have hinner : (∫ x, ⟪x, b⟫ ∂ρ) = ‖b‖ ^ 2 := by
      have hc := (innerSL ℝ b).integral_comp_comm hI
      calc
        (∫ x, ⟪x, b⟫ ∂ρ) = ∫ x, ⟪b, x⟫ ∂ρ := by
          congr 1
          ext x
          exact real_inner_comm _ _
        _ = ⟪b, b⟫ := by simpa [b, innerSL_apply_apply] using hc
        _ = ‖b‖ ^ 2 := real_inner_self_eq_norm_sq _
    simp_rw [norm_sub_sq_real]
    change (∫ x, ((fun y : E ↦ ‖y‖ ^ 2) - fun y ↦ 2 * ⟪y, b⟫) x + ‖b‖ ^ 2 ∂ρ) = _
    have hadd := integral_add (hSq.sub (hIb.const_mul 2)) (integrable_const (‖b‖ ^ 2))
    have hsub := integral_sub hSq (hIb.const_mul 2)
    rw [hadd]
    change (∫ a, ‖a‖ ^ 2 - 2 * ⟪a, b⟫ ∂ρ) + ∫ a, ‖b‖ ^ 2 ∂ρ = _
    rw [hsub, integral_const_mul, hinner, integral_const]
    simp only [smul_eq_mul]
    change _ = a₀ + (ρ.real Set.univ - 2) * ‖b‖ ^ 2
    ring
  have hSqA : S = 2 * q * a - 2 * (1 - q) ^ 2 * ‖b‖ ^ 2 := by
    rw [hS0, ha]
    ring
  have hMmap : M = ∫ p : E × E, min (‖p.1 - p.2‖ ^ 2) 1 ∂(ν.prod ν) := by
    change (∫ z, min (‖z‖ ^ 2) 1 ∂(symmLawVector ν)) = _
    rw [symmLawVector, integral_map (by fun_prop) (by fun_prop)]
  have hSbound : S ≤ (1 + 4 * h ^ 2) * M := by
    change (∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂(ρ.prod ρ)) ≤ _
    let R : Set (E × E) := A ×ˢ A
    have hR : MeasurableSet R := hA.prod hA
    have hprodρ : ρ.prod ρ = (ν.prod ν).restrict R := by
      dsimp [R, ρ]
      rw [Measure.prod_restrict]
    rw [hprodρ, ← integral_indicator hR, hMmap, ← integral_const_mul]
    have hcap : Integrable (fun p : E × E ↦ min (‖p.1 - p.2‖ ^ 2) 1) (ν.prod ν) := by
      apply Integrable.of_bound (by fun_prop) 1
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]
      exact min_le_right _ _
    have hfi : Integrable (R.indicator fun p ↦ ‖p.1 - p.2‖ ^ 2) (ν.prod ν) := by
      apply Integrable.of_bound (by fun_prop) ((2 * h) ^ 2)
      filter_upwards with p
      by_cases hp : p ∈ R
      · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hx : ‖p.1‖ ≤ h := hp.1
        have hy : ‖p.2‖ ≤ h := hp.2
        have hd : ‖p.1 - p.2‖ ≤ 2 * h := by
          calc
            ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le _ _
            _ ≤ 2 * h := by linarith
        exact pow_le_pow_left₀ (norm_nonneg _) hd 2
      · rw [Set.indicator_of_notMem hp, norm_zero]
        positivity
    apply integral_mono hfi (hcap.const_mul _)
    intro p
    by_cases hp : p ∈ R
    · rw [Set.indicator_of_mem hp]
      have hx : ‖p.1‖ ≤ h := hp.1
      have hy : ‖p.2‖ ≤ h := hp.2
      have hd : ‖p.1 - p.2‖ ≤ 2 * h := by
        calc
          ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le _ _
          _ ≤ 2 * h := by linarith
      change ‖p.1 - p.2‖ ^ 2 ≤ (1 + 4 * h ^ 2) * min (‖p.1 - p.2‖ ^ 2) 1
      rcases le_total (‖p.1 - p.2‖ ^ 2) 1 with hs | hs
      · rw [min_eq_left hs]
        nlinarith [sq_nonneg h, sq_nonneg ‖p.1 - p.2‖]
      · rw [min_eq_right hs]
        nlinarith [sq_nonneg h, pow_le_pow_left₀ (norm_nonneg _) hd 2]
    · rw [Set.indicator_of_notMem hp]
      positivity
  have hqhalf : 1 / 2 ≤ q := by
    have hsub : Aᶜ ⊆ {x | h / 2 < ‖x‖} := by
      intro x hx
      have hx' : h < ‖x‖ := not_le.mp hx
      change h / 2 < ‖x‖
      linarith
    have hle : ν.real Aᶜ ≤ 1 / 2 :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans hmed
    rw [htail] at hle
    linarith
  have hb : ‖b‖ ≤ h * q := by
    calc
      ‖b‖ ≤ ∫ _x : E, h ∂ρ := by
        apply norm_integral_le_of_norm_le (integrable_const h)
        filter_upwards [ae_restrict_mem hA] with x hx
        exact hx
      _ = h * q := by
        rw [integral_const]
        simp only [smul_eq_mul]
        ring
  have hB : ‖b‖ ^ 2 ≤ h ^ 2 * q := by
    have hq0 : 0 ≤ q := measureReal_nonneg
    have hq1 : q ≤ 1 := by rw [hq]; exact measureReal_le_one
    have hs : ‖b‖ ^ 2 ≤ (h * q) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [mul_pow] at hs
    have hpow := pow_le_pow_of_le_one hq0 hq1 (show 1 ≤ 2 by omega)
    exact hs.trans (by nlinarith [sq_nonneg h])
  have hqa : 2 * q * a ≤ S + 2 * h ^ 2 * (1 - q) := by
    rw [hSqA]
    have hq0 : 0 ≤ 1 - q := by
      have : q ≤ 1 := by rw [hq]; exact measureReal_le_one
      linarith
    have hq1 : 1 - q ≤ 1 := by rw [← htail]; exact measureReal_le_one
    have hterm : (1 - q) ^ 2 * ‖b‖ ^ 2 ≤ h ^ 2 * (1 - q) := by
      calc
        (1 - q) ^ 2 * ‖b‖ ^ 2 ≤ (1 - q) ^ 2 * (h ^ 2 * q) := by gcongr
        _ = h ^ 2 * (q * (1 - q) ^ 2) := by ring
        _ ≤ h ^ 2 * (1 - q) := by
          have hq0' : 0 ≤ q := measureReal_nonneg
          have hq1' : q ≤ 1 := by rw [hq]; exact measureReal_le_one
          have hmul1 := mul_le_mul_of_nonneg_right hq1' (sq_nonneg (1 - q))
          have hmul2 := mul_le_mul_of_nonneg_left hq1 hq0
          have hqt : q * (1 - q) ^ 2 ≤ 1 - q := by
            calc
              q * (1 - q) ^ 2 ≤ 1 * (1 - q) ^ 2 := hmul1
              _ = (1 - q) ^ 2 := by ring
              _ ≤ 1 - q := by simpa [pow_two] using hmul2
          exact mul_le_mul_of_nonneg_left hqt (sq_nonneg h)
    linarith
  have ha0 : 0 ≤ a := integral_nonneg fun x ↦ sq_nonneg _
  have hle : a ≤ 2 * q * a := by nlinarith
  have hAfinal : a ≤ S + 2 * h ^ 2 * (1 - q) := hle.trans hqa
  have htailbound : 1 - q ≤ 2 * (min ((h / 2) ^ 2) 1)⁻¹ * M := by
    have hset : Aᶜ = {x | h < ‖x‖} := by
      ext x
      simp [A, not_le]
    have ht := measureReal_tail_le_capped_symm (ν := ν) (ε := h / 2) (half_pos hh) hmed
    rw [show (2 : ℝ) * (h / 2) = h by ring, ← hset, htail] at ht
    exact ht
  change a ≤ _ * M
  calc
    a ≤ S + 2 * h ^ 2 * (1 - q) := hAfinal
    _ ≤ ((1 + 4 * h ^ 2) * M) +
        2 * h ^ 2 * (2 * (min ((h / 2) ^ 2) 1)⁻¹ * M) := by gcongr
    _ = ((1 + 4 * h ^ 2) + 2 * h ^ 2 * (2 * (min ((h / 2) ^ 2) 1)⁻¹)) * M := by ring

/-- Truncated second-moment and tail bounds imply a uniform bound for the centered characteristic
defects of a null array. -/
private theorem exists_eventually_sum_norm_defect_le_of_moment_tail {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    (hnull : IsNullArray ξ P) {h : ℝ} (hh : 0 < h) {Ka Kp : ℝ}
    (hb : ∀ᶠ n in atTop, ∀ j, ‖truncMean ξ P h n j‖ ≤ min 1 (h / 2))
    (ha : ∀ᶠ n in atTop,
      ∑ j, (∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, ‖ξ n j ω - truncMean ξ P h n j‖ ^ 2 ∂P) ≤ Ka)
    (hp : ∀ᶠ n in atTop, ∑ j, P.real {ω | h < ‖ξ n j ω‖} ≤ Kp)
    (u : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      ∑ j, ‖1 - charFun (P.map fun ω ↦ ξ n j ω - truncMean ξ P h n j) u‖ ≤ C := by
  classical
  refine ⟨(1 / 2 + 2) * ‖u‖ ^ 2 * Ka + (2 + ‖u‖) * Kp, ?_⟩
  filter_upwards [ha, hp, hb] with n han hpn hbn
  calc
    ∑ j, ‖1 - charFun (P.map fun ω ↦ ξ n j ω - truncMean ξ P h n j) u‖ ≤
        ∑ j, ((1 / 2 + 2) * ‖u‖ ^ 2 *
          (∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, ‖ξ n j ω - truncMean ξ P h n j‖ ^ 2 ∂P) +
          (P.real {ω | h < ‖ξ n j ω‖} * (‖u‖ * ‖truncMean ξ P h n j‖) +
            2 * P.real {ω | h < ‖ξ n j ω‖})) := by
      apply Finset.sum_le_sum
      intro j _
      have ht := norm_one_sub_charFun_centered_le (P := P) (X := ξ n j) (hnull.measurable n j) hh u
      have hq : {ω | ‖ξ n j ω‖ ≤ h}ᶜ = {ω | h < ‖ξ n j ω‖} := by
        ext ω
        simp [not_le]
      dsimp only at ht
      rw [hq] at ht
      exact ht
    _ ≤ ∑ j, ((1 / 2 + 2) * ‖u‖ ^ 2 *
          (∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, ‖ξ n j ω - truncMean ξ P h n j‖ ^ 2 ∂P) +
          (2 + ‖u‖) * P.real {ω | h < ‖ξ n j ω‖}) := by
      apply Finset.sum_le_sum
      intro j _
      have hq0 : 0 ≤ P.real {ω | h < ‖ξ n j ω‖} := measureReal_nonneg
      have hb1 : ‖truncMean ξ P h n j‖ ≤ 1 := (hbn j).trans (min_le_left _ _)
      have hmul : P.real {ω | h < ‖ξ n j ω‖} * (‖u‖ * ‖truncMean ξ P h n j‖) +
          2 * P.real {ω | h < ‖ξ n j ω‖} ≤
          (2 + ‖u‖) * P.real {ω | h < ‖ξ n j ω‖} := by
        calc
          P.real {ω | h < ‖ξ n j ω‖} * (‖u‖ * ‖truncMean ξ P h n j‖) +
              2 * P.real {ω | h < ‖ξ n j ω‖} ≤
              P.real {ω | h < ‖ξ n j ω‖} * ‖u‖ + 2 * P.real {ω | h < ‖ξ n j ω‖} := by
            gcongr
            simpa using mul_le_mul_of_nonneg_left hb1 (norm_nonneg u)
          _ = (2 + ‖u‖) * P.real {ω | h < ‖ξ n j ω‖} := by ring
      exact add_le_add_right hmul _
    _ = (1 / 2 + 2) * ‖u‖ ^ 2 *
          (∑ j, ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, ‖ξ n j ω - truncMean ξ P h n j‖ ^ 2 ∂P) +
        (2 + ‖u‖) * ∑ j, P.real {ω | h < ‖ξ n j ω‖} := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (1 / 2 + 2) * ‖u‖ ^ 2 * Ka + (2 + ‖u‖) * Kp := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left han (by positivity))
        (mul_le_mul_of_nonneg_left hpn (by positivity))

/-- A centered truncated second integral pushes forward to the law of the random vector. -/
private theorem setIntegral_centered_map {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E} (hX : Measurable X) (b : E) {h : ℝ} (_hh : 0 < h) :
    (∫ x in {x | ‖x‖ ≤ h}, ‖x - b‖ ^ 2 ∂(P.map X)) =
      ∫ ω in {ω | ‖X ω‖ ≤ h}, ‖X ω - b‖ ^ 2 ∂P := by
  let A : Set E := {x | ‖x‖ ≤ h}
  let B : Set Ω := {ω | ‖X ω‖ ≤ h}
  have hA : MeasurableSet A := measurableSet_le continuous_norm.measurable measurable_const
  have hB : MeasurableSet B := measurableSet_le hX.norm measurable_const
  rw [← integral_indicator hA, integral_map hX.aemeasurable (by fun_prop), ← integral_indicator hB]
  congr 1

/-- The truncated mean pushes forward to the law of the random vector. -/
private theorem truncMean_map {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ n j, Measurable (ξ n j)) {h : ℝ} (n : ℕ) (j : Fin (m n)) :
    truncMean ξ P h n j = ∫ x in {x | ‖x‖ ≤ h}, x ∂(P.map (ξ n j)) := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ h}
  let B : Set Ω := {ω | ‖ξ n j ω‖ ≤ h}
  have hA : MeasurableSet A := measurableSet_le continuous_norm.measurable measurable_const
  have hB : MeasurableSet B := measurableSet_le (hX n j).norm measurable_const
  calc
    truncMean ξ P h n j = ∫ ω, B.indicator (fun ω ↦ ξ n j ω) ω ∂P := by
      rw [truncMean, integral_indicator hB]
    _ = ∫ x, A.indicator (fun x ↦ x) x ∂(P.map (ξ n j)) := by
      symm
      apply integral_map (hX n j).aemeasurable (by fun_prop)
    _ = ∫ x in {x | ‖x‖ ≤ h}, x ∂(P.map (ξ n j)) := by
      rw [integral_indicator hA]

/-- The capped centered second moment pushes forward to the law of the centered random vector. -/
private theorem integral_capped_centered_map {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E} (hX : Measurable X) (b : E) :
    (∫ x, min (‖x - b‖ ^ 2) 1 ∂(P.map X)) =
      ∫ x, min (‖x‖ ^ 2) 1 ∂(P.map fun ω ↦ X ω - b) := by
  have hmap : P.map (fun ω ↦ X ω - b) = (P.map X).map (fun x ↦ x - b) := by
    rw [Measure.map_map (by fun_prop) hX]
    simp only [Function.comp_def]
  rw [hmap, integral_map (f := fun x : E ↦ min (‖x‖ ^ 2) 1) (by fun_prop) (by fun_prop)]

/-- [kallenberg2021], Lemma 7.12. -/
theorem IsNullArray.exists_eventually_sum_norm_one_sub_charFun_le {d : ℕ}
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ' : (n : ℕ) → Fin (m n) → Ω' → EuclideanSpace ℝ (Fin d)}
    {μ μ' : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hnull : IsNullArray ξ P) {h : ℝ} (hh : 0 < h) (hindep : ∀ n, iIndepFun (ξ' n) P')
    (hlaw : ∀ n j, HasLaw (ξ' n j)
      (P.map fun ω ↦ ξ n j ω - truncMean ξ P h n j).compoundPoisson P')
    (hμ : ∀ n, HasLaw (fun ω ↦ ∑ j, ξ n j ω) (μ n) P)
    (hμ' : ∀ n, HasLaw (fun ω ↦ ∑ j, (ξ' n j ω + truncMean ξ P h n j)) (μ' n) P')
    (hconv : (∃ ρ, Tendsto μ atTop (𝓝 ρ)) ∨ ∃ ρ, Tendsto μ' atTop (𝓝 ρ))
    (u : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      ∑ j, ‖1 - charFun (P.map fun ω ↦ ξ n j ω - truncMean ξ P h n j) u‖ ≤ C := by
  classical
  have hb : ∀ᶠ n in atTop, ∀ j, ‖truncMean ξ P h n j‖ ≤ min 1 (h / 2) := by
    have ht := (tendsto_iSup_norm_truncMean hnull hh).eventually
      (Iio_mem_nhds (lt_min zero_lt_one (half_pos hh)))
    filter_upwards [ht] with n hn j
    exact (le_ciSup (Set.finite_range (fun j : Fin (m n) ↦
      ‖truncMean ξ P h n j‖)).bddAbove j).trans hn.le
  have hmed : ∀ᶠ n in atTop, ∀ j, P.real {ω | h / 2 < ‖ξ n j ω‖} ≤ 1 / 2 :=
    eventually_measureReal_norm_tail_le hnull (half_pos hh) (by norm_num)
  rcases hconv with ⟨ρ, hρ⟩ | ⟨ρ, hρ⟩
  · obtain ⟨r, hr, hsmall⟩ := exists_eventually_sum_one_sub_norm_sq_le hnull hμ hρ
    let ν : (n : ℕ) → Fin (m n) → Measure (EuclideanSpace ℝ (Fin d)) :=
      fun n j ↦ symmLawVector (P.map (ξ n j))
    letI (n : ℕ) (j : Fin (m n)) : IsProbabilityMeasure (P.map (ξ n j)) :=
      isProbabilityMeasure_map_of_aemeasurable (hnull.measurable n j).aemeasurable
    letI (n : ℕ) (j : Fin (m n)) : IsProbabilityMeasure (ν n j) := inferInstance
    have hs : ∀ᶠ n in atTop, ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ r →
        ∑ j, (1 - (charFun (ν n j) v).re) ≤ -Real.log (1 / 4) := by
      filter_upwards [hsmall] with n hn v hv
      simpa only [ν, charFun_symmLawVector, Complex.ofReal_re] using hn v hv
    obtain ⟨K, hK⟩ := exists_eventually_sum_min_sq_le hr (by
      have hlog := Real.log_nonpos (show (0 : ℝ) ≤ 1 / 4 by norm_num)
        (show (1 / 4 : ℝ) ≤ 1 by norm_num)
      linarith) hs
    have hK0 : 0 ≤ K := by
      obtain ⟨n, hn⟩ := hK.exists
      exact (Finset.sum_nonneg fun j _ ↦ integral_nonneg fun z ↦
        le_min (sq_nonneg _) zero_le_one).trans hn
    let Kt : ℝ := 2 * (min ((h / 2) ^ 2) 1)⁻¹
    let K1 : ℝ := (1 + 4 * h ^ 2) + 2 * h ^ 2 * Kt
    let R : ℝ := max K1 Kt
    have hKt0 : 0 ≤ Kt := by positivity
    have hR0 : 0 ≤ R := hKt0.trans (le_max_right K1 Kt)
    have ha : ∀ᶠ n in atTop,
        ∑ j, (∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, ‖ξ n j ω - truncMean ξ P h n j‖ ^ 2 ∂P) ≤
          2 * R * K := by
      filter_upwards [hK, hmed] with n hn hmn
      calc
        (∑ j, ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, ‖ξ n j ω - truncMean ξ P h n j‖ ^ 2 ∂P) ≤
            ∑ j, R * ∫ z, min (‖z‖ ^ 2) 1 ∂(ν n j) := by
          apply Finset.sum_le_sum
          intro j _
          have hmed' : (P.map (ξ n j)).real {x | h / 2 < ‖x‖} ≤ 1 / 2 := by
            rw [map_measureReal_apply (hnull.measurable n j)
              (measurableSet_lt measurable_const continuous_norm.measurable)]
            exact hmn j
          have hb1 := centered_moment_le_symm (ν := P.map (ξ n j)) hh hmed'
          rw [setIntegral_centered_map (hnull.measurable n j) _ hh,
            ← truncMean_map hnull.measurable n j] at hb1
          simpa only [R, ν, K1, Kt, Set.preimage_ofPred_eq] using hb1.trans
            (mul_le_mul_of_nonneg_right (le_max_left K1 Kt)
            (integral_nonneg fun z ↦ le_min (sq_nonneg _) zero_le_one))
        _ = R * ∑ j, (∫ z, min (‖z‖ ^ 2) 1 ∂(ν n j)) := by rw [Finset.mul_sum]
        _ ≤ R * K := mul_le_mul_of_nonneg_left hn hR0
        _ ≤ 2 * R * K := by nlinarith [mul_nonneg hR0 hK0]
    have hp : ∀ᶠ n in atTop, ∑ j, P.real {ω | h < ‖ξ n j ω‖} ≤ 2 * R * K := by
      filter_upwards [hK, hmed] with n hn hmn
      calc
        (∑ j, P.real {ω | h < ‖ξ n j ω‖}) ≤
            ∑ j, R * ∫ z, min (‖z‖ ^ 2) 1 ∂(ν n j) := by
          apply Finset.sum_le_sum
          intro j _
          have ht := measureReal_tail_le_capped_symm (ν := P.map (ξ n j)) (ε := h / 2)
            (half_pos hh) (by
              rw [map_measureReal_apply (hnull.measurable n j)
                (measurableSet_lt measurable_const continuous_norm.measurable)]
              exact hmn j)
          rw [show (2 : ℝ) * (h / 2) = h by ring,
            map_measureReal_apply (hnull.measurable n j)
              (measurableSet_lt measurable_const continuous_norm.measurable)] at ht
          simpa only [R, ν, K1, Kt, Set.preimage_ofPred_eq] using ht.trans
            (mul_le_mul_of_nonneg_right (le_max_right K1 Kt)
            (integral_nonneg fun z ↦ le_min (sq_nonneg _) zero_le_one))
        _ = R * ∑ j, (∫ z, min (‖z‖ ^ 2) 1 ∂(ν n j)) := by rw [Finset.mul_sum]
        _ ≤ R * K := mul_le_mul_of_nonneg_left hn hR0
        _ ≤ 2 * R * K := by nlinarith [mul_nonneg hR0 hK0]
    exact exists_eventually_sum_norm_defect_le_of_moment_tail hnull hh hb ha hp u
  · obtain ⟨r, hr, hsmall⟩ := exists_eventually_sum_one_sub_re_le hnull hindep hlaw hμ' hρ
    let ν : (n : ℕ) → Fin (m n) → Measure (EuclideanSpace ℝ (Fin d)) :=
      fun n j ↦ P.map fun ω ↦ ξ n j ω - truncMean ξ P h n j
    letI (n : ℕ) (j : Fin (m n)) : IsProbabilityMeasure (ν n j) :=
      isProbabilityMeasure_map_of_aemeasurable
        ((hnull.measurable n j).sub measurable_const).aemeasurable
    obtain ⟨K, hK⟩ := exists_eventually_sum_min_sq_le hr (by
      have hlog := Real.log_nonpos (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) ≤ 1 by norm_num)
      linarith) hsmall
    have hK0 : 0 ≤ K := by
      obtain ⟨n, hn⟩ := hK.exists
      exact (Finset.sum_nonneg fun j _ ↦ integral_nonneg fun z ↦
        le_min (sq_nonneg _) zero_le_one).trans hn
    let K1 : ℝ := 1 + (h + 1) ^ 2
    let Kt : ℝ := (min (h / 2) 1)⁻¹ ^ 2
    let R : ℝ := max K1 Kt
    have hKt0 : 0 ≤ Kt := by positivity
    have hR0 : 0 ≤ R := hKt0.trans (le_max_right K1 Kt)
    have ha : ∀ᶠ n in atTop,
        ∑ j, (∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, ‖ξ n j ω - truncMean ξ P h n j‖ ^ 2 ∂P) ≤
          2 * R * K := by
      filter_upwards [hK, hb] with n hn hbn
      calc
        (∑ j, ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, ‖ξ n j ω - truncMean ξ P h n j‖ ^ 2 ∂P) ≤
            ∑ j, R * ∫ z, min (‖z‖ ^ 2) 1 ∂(ν n j) := by
          apply Finset.sum_le_sum
          intro j _
          have hb1 := setIntegral_norm_sub_sq_le (ν := P.map (ξ n j))
            (truncMean ξ P h n j) hh ((hbn j).trans (min_le_left _ _))
          rw [setIntegral_centered_map (hnull.measurable n j) _ hh,
            integral_capped_centered_map (hnull.measurable n j)] at hb1
          simpa only [R, ν, K1, Kt, Set.preimage_ofPred_eq] using hb1.trans
            (mul_le_mul_of_nonneg_right (le_max_left K1 Kt)
            (integral_nonneg fun z ↦ le_min (sq_nonneg _) zero_le_one))
        _ = R * ∑ j, (∫ z, min (‖z‖ ^ 2) 1 ∂(ν n j)) := by rw [Finset.mul_sum]
        _ ≤ R * K := mul_le_mul_of_nonneg_left hn hR0
        _ ≤ 2 * R * K := by nlinarith [mul_nonneg hR0 hK0]
    have hp : ∀ᶠ n in atTop, ∑ j, P.real {ω | h < ‖ξ n j ω‖} ≤ 2 * R * K := by
      filter_upwards [hK, hb] with n hn hbn
      calc
        (∑ j, P.real {ω | h < ‖ξ n j ω‖}) ≤
            ∑ j, R * ∫ z, min (‖z‖ ^ 2) 1 ∂(ν n j) := by
          apply Finset.sum_le_sum
          intro j _
          have ht := measureReal_tail_norm_sub_le (ν := P.map (ξ n j))
            (truncMean ξ P h n j) hh ((hbn j).trans (min_le_right _ _))
          rw [map_measureReal_apply (hnull.measurable n j)
            (measurableSet_lt measurable_const continuous_norm.measurable),
            integral_capped_centered_map (hnull.measurable n j)] at ht
          simpa only [R, ν, K1, Kt, Set.preimage_ofPred_eq] using ht.trans
            (mul_le_mul_of_nonneg_right (le_max_right K1 Kt)
            (integral_nonneg fun z ↦ le_min (sq_nonneg _) zero_le_one))
        _ = R * ∑ j, (∫ z, min (‖z‖ ^ 2) 1 ∂(ν n j)) := by rw [Finset.mul_sum]
        _ ≤ R * K := mul_le_mul_of_nonneg_left hn hR0
        _ ≤ 2 * R * K := by nlinarith [mul_nonneg hR0 hK0]
    exact exists_eventually_sum_norm_defect_le_of_moment_tail hnull hh hb ha hp u

/-- A difference of two unit-ball products is bounded by the sum of the term differences. -/
private lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (z w : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) (hw : ∀ i ∈ s, ‖w i‖ ≤ 1) :
    ‖(∏ i ∈ s, z i) - (∏ i ∈ s, w i)‖ ≤ ∑ i ∈ s, ‖z i - w i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
      have hza : ‖z a‖ ≤ 1 := hz a (Finset.mem_insert_self a s)
      have hwa : ‖w a‖ ≤ 1 := hw a (Finset.mem_insert_self a s)
      have hzs : ∀ i ∈ s, ‖z i‖ ≤ 1 := fun i hi => hz i (Finset.mem_insert_of_mem hi)
      have hws : ∀ i ∈ s, ‖w i‖ ≤ 1 := fun i hi => hw i (Finset.mem_insert_of_mem hi)
      have hprodw : ‖(∏ i ∈ s, w i)‖ ≤ 1 := by
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) hws
      have hprod_diff :
          ‖(∏ i ∈ s, z i) - (∏ i ∈ s, w i)‖ ≤ ∑ i ∈ s, ‖z i - w i‖ := ih hzs hws
      calc
        ‖z a * (∏ i ∈ s, z i) - w a * (∏ i ∈ s, w i)‖
            = ‖z a * ((∏ i ∈ s, z i) - (∏ i ∈ s, w i)) +
                (z a - w a) * (∏ i ∈ s, w i)‖ := by
              congr 1
              ring
        _ ≤ ‖z a * ((∏ i ∈ s, z i) - (∏ i ∈ s, w i))‖ +
              ‖(z a - w a) * (∏ i ∈ s, w i)‖ := norm_add_le _ _
        _ = ‖z a‖ * ‖(∏ i ∈ s, z i) - (∏ i ∈ s, w i)‖ +
              ‖z a - w a‖ * ‖(∏ i ∈ s, w i)‖ := by rw [norm_mul, norm_mul]
        _ ≤ 1 * ‖(∏ i ∈ s, z i) - (∏ i ∈ s, w i)‖ + ‖z a - w a‖ * 1 :=
          add_le_add
            (mul_le_mul_of_nonneg_right hza (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hprodw (norm_nonneg _))
        _ = ‖(∏ i ∈ s, z i) - (∏ i ∈ s, w i)‖ + ‖z a - w a‖ := by
          rw [one_mul, mul_one]
        _ ≤ (∑ i ∈ s, ‖z i - w i‖) + ‖z a - w a‖ := add_le_add hprod_diff le_rfl
        _ = ‖z a - w a‖ + ∑ i ∈ s, ‖z i - w i‖ := by rw [add_comm]

/-- [kallenberg2021], Proposition 7.11. -/
theorem IsNullArray.subseqEquiv_compoundPoisson {d : ℕ}
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ' : (n : ℕ) → Fin (m n) → Ω' → EuclideanSpace ℝ (Fin d)}
    {μ μ' : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hnull : IsNullArray ξ P) {h : ℝ} (hh : 0 < h) (hindep : ∀ n, iIndepFun (ξ' n) P')
    (hlaw : ∀ n j, HasLaw (ξ' n j)
      (P.map fun ω ↦ ξ n j ω - truncMean ξ P h n j).compoundPoisson P')
    (hμ : ∀ n, HasLaw (fun ω ↦ ∑ j, ξ n j ω) (μ n) P)
    (hμ' : ∀ n, HasLaw (fun ω ↦ ∑ j, (ξ' n j ω + truncMean ξ P h n j)) (μ' n) P') :
    SubseqEquiv μ μ' := by
  classical
  intro k hk ρ
  let mk : ℕ → ℕ := fun n => m (k n)
  let ξk : (n : ℕ) → Fin (mk n) → Ω → EuclideanSpace ℝ (Fin d) := fun n j => ξ (k n) j
  have hnullk : IsNullArray ξk P := by
    refine ⟨fun n j => hnull.measurable (k n) j, fun n => hnull.iIndepFun_row (k n), ?_⟩
    simpa [ξk, mk, Function.comp_def] using
      hnull.tendsto_iSup_lintegral.comp hk.tendsto_atTop
  have hlawk : ∀ n j, HasLaw (ξ' (k n) j)
      ((P.map fun ω ↦ ξk n j ω - truncMean ξk P h n j).compoundPoisson) P' := by
    intro n j
    exact hlaw (k n) j
  have hμk_law : ∀ n, HasLaw (fun ω ↦ ∑ j : Fin (mk n), ξk n j ω) ((μ ∘ k) n) P := by
    intro n
    simpa [ξk, mk, Function.comp_def] using hμ (k n)
  have hμ'k_law : ∀ n, HasLaw
      (fun ω ↦ ∑ j : Fin (mk n), (ξ' (k n) j ω + truncMean ξk P h n j)) ((μ' ∘ k) n) P' := by
    intro n
    exact hμ' (k n)
  letI c7SummableProb (n : ℕ) (j : Fin (mk n)) :
      IsProbabilityMeasure (P.map fun ω ↦ ξk n j ω - truncMean ξk P h n j) :=
    isProbabilityMeasure_map_of_aemeasurable
      ((hnullk.measurable n j).sub measurable_const).aemeasurable
  have hdiff (u : EuclideanSpace ℝ (Fin d)) :
      ((∃ ρ, Tendsto (μ ∘ k) atTop (𝓝 ρ)) ∨ ∃ ρ, Tendsto (μ' ∘ k) atTop (𝓝 ρ)) →
      Tendsto (fun n =>
        charFun ((μ ∘ k) n : Measure (EuclideanSpace ℝ (Fin d))) u -
          charFun ((μ' ∘ k) n : Measure (EuclideanSpace ℝ (Fin d))) u) atTop (𝓝 0) := by
    intro hconv
    let chi : (n : ℕ) → Fin (mk n) → ℂ := fun n j =>
      charFun (P.map fun ω ↦ ξk n j ω - truncMean ξk P h n j) u
    obtain ⟨C, hC⟩ := IsNullArray.exists_eventually_sum_norm_one_sub_charFun_le
      (ξ := ξk) (ξ' := fun n j => ξ' (k n) j) (μ := μ ∘ k) (μ' := μ' ∘ k)
      hnullk hh (fun n => hindep (k n)) hlawk hμk_law hμ'k_law hconv u
    have hC' : ∀ᶠ n in atTop, ∑ j : Fin (mk n), ‖1 - chi n j‖ ≤ C := hC
    have hmax : Tendsto (fun n => ⨆ j : Fin (mk n), ‖1 - chi n j‖) atTop (𝓝 0) :=
      (tendsto_iSup_norm_one_sub_charFun_centered hnull hh u).comp hk.tendsto_atTop
    have hbdd (n : ℕ) : BddAbove (Set.range fun j : Fin (mk n) => ‖1 - chi n j‖) :=
      (Set.finite_range (fun j : Fin (mk n) => ‖1 - chi n j‖)).bddAbove
    have hterm_μ (n : ℕ) (j : Fin (mk n)) :
        charFun (P.map (ξk n j)) u =
          chi n j * cexp (⟪truncMean ξk P h n j, u⟫ * I) := by
      have hphase : cexp (-⟪truncMean ξk P h n j, u⟫ * I) *
          cexp (⟪truncMean ξk P h n j, u⟫ * I) = 1 := by
        rw [← Complex.exp_add]
        have hzero : (-⟪truncMean ξk P h n j, u⟫ : ℂ) * I +
            (⟪truncMean ξk P h n j, u⟫ : ℂ) * I = 0 := by ring
        rw [hzero, Complex.exp_zero]
      calc
        charFun (P.map (ξk n j)) u = charFun (P.map (ξk n j)) u * 1 := by rw [mul_one]
        _ = charFun (P.map (ξk n j)) u *
              (cexp (-⟪truncMean ξk P h n j, u⟫ * I) *
                cexp (⟪truncMean ξk P h n j, u⟫ * I)) := by rw [hphase]
        _ = (charFun (P.map (ξk n j)) u *
              cexp (-⟪truncMean ξk P h n j, u⟫ * I)) *
              cexp (⟪truncMean ξk P h n j, u⟫ * I) := by rw [mul_assoc]
        _ = chi n j * cexp (⟪truncMean ξk P h n j, u⟫ * I) := by
          rw [← charFun_map_sub_const (hnullk.measurable n j)]
    have hμ_eq (n : ℕ) :
        charFun ((μ ∘ k) n : Measure (EuclideanSpace ℝ (Fin d))) u =
          (∏ j : Fin (mk n), chi n j) *
            ∏ j : Fin (mk n), cexp (⟪truncMean ξk P h n j, u⟫ * I) := by
      have hprod := charFun_eq_prod_of_hasLaw_sum (X := ξk n)
        (fun j => (hnullk.measurable n j).aemeasurable) (hnullk.iIndepFun_row n)
        (hμk_law n) u
      rw [hprod]
      calc
        ∏ j : Fin (mk n), charFun (P.map (ξk n j)) u
            = ∏ j : Fin (mk n), (chi n j * cexp (⟪truncMean ξk P h n j, u⟫ * I)) := by
              exact Finset.prod_congr rfl fun j _ => hterm_μ n j
        _ = (∏ j : Fin (mk n), chi n j) *
              ∏ j : Fin (mk n), cexp (⟪truncMean ξk P h n j, u⟫ * I) :=
              Finset.prod_mul_distrib
    have hμ'_eq (n : ℕ) :
        charFun ((μ' ∘ k) n : Measure (EuclideanSpace ℝ (Fin d))) u =
          (∏ j : Fin (mk n), cexp (chi n j - 1)) *
            ∏ j : Fin (mk n), cexp (⟪truncMean ξk P h n j, u⟫ * I) := by
      let b : Fin (mk n) → EuclideanSpace ℝ (Fin d) := fun j => truncMean ξk P h n j
      have hX : ∀ j : Fin (mk n), AEMeasurable (fun ω => ξ' (k n) j ω + b j) P' :=
        fun j => (hlaw (k n) j).aemeasurable.add_const (b j)
      have hind : iIndepFun (fun j : Fin (mk n) => fun ω => ξ' (k n) j ω + b j) P' := by
        simpa [b, Function.comp_def] using (hindep (k n)).comp
          (fun j x => x + b j) (fun j => by fun_prop)
      have hprod := charFun_eq_prod_of_hasLaw_sum
        (X := fun j : Fin (mk n) => fun ω => ξ' (k n) j ω + b j)
        hX hind (hμ'k_law n) u
      rw [hprod]
      have hterm' (j : Fin (mk n)) :
          charFun (P'.map fun ω => ξ' (k n) j ω + b j) u =
            cexp (chi n j - 1) * cexp (⟪b j, u⟫ * I) := by
        have hmap : P'.map (fun ω => ξ' (k n) j ω + b j) =
            (P'.map (ξ' (k n) j)).map (fun x : EuclideanSpace ℝ (Fin d) => x + b j) := by
          simpa [Function.comp_def] using
            (AEMeasurable.map_map_of_aemeasurable
              (by fun_prop : AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) => x + b j)
                (P'.map (ξ' (k n) j))) ((hlaw (k n) j).aemeasurable)).symm
        rw [hmap, charFun_map_add_const]
        have hcp : charFun (P'.map (ξ' (k n) j)) u = cexp (chi n j - 1) := by
          rw [(hlaw (k n) j).map_eq, charFun_compoundPoisson_prob]
          rfl
        rw [hcp]
      calc
        ∏ j : Fin (mk n), charFun (P'.map fun ω => ξ' (k n) j ω + b j) u
            = ∏ j : Fin (mk n), (cexp (chi n j - 1) * cexp (⟪b j, u⟫ * I)) := by
              exact Finset.prod_congr rfl fun j _ => hterm' j
        _ = (∏ j : Fin (mk n), cexp (chi n j - 1)) *
              ∏ j : Fin (mk n), cexp (⟪b j, u⟫ * I) := Finset.prod_mul_distrib
        _ = (∏ j : Fin (mk n), cexp (chi n j - 1)) *
              ∏ j : Fin (mk n), cexp (⟪truncMean ξk P h n j, u⟫ * I) := by
              simp only [b]
    have hdiff_eq (n : ℕ) :
        charFun ((μ ∘ k) n : Measure (EuclideanSpace ℝ (Fin d))) u -
          charFun ((μ' ∘ k) n : Measure (EuclideanSpace ℝ (Fin d))) u =
          (∏ j : Fin (mk n), cexp (⟪truncMean ξk P h n j, u⟫ * I)) *
            ((∏ j : Fin (mk n), chi n j) -
              ∏ j : Fin (mk n), cexp (chi n j - 1)) := by
      rw [hμ_eq n, hμ'_eq n]
      ring
    have hphase_norm (n : ℕ) :
        ‖∏ j : Fin (mk n), cexp (⟪truncMean ξk P h n j, u⟫ * I)‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun j _ => Complex.norm_exp_ofReal_mul_I _
    have hevent_max : ∀ᶠ n in atTop, ∀ j : Fin (mk n), ‖1 - chi n j‖ ≤ 1 := by
      filter_upwards [hmax.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn j
      exact (le_ciSup (hbdd n) j).trans hn.le
    have hevent_bound : ∀ᶠ n in atTop,
        ‖charFun ((μ ∘ k) n : Measure (EuclideanSpace ℝ (Fin d))) u -
          charFun ((μ' ∘ k) n : Measure (EuclideanSpace ℝ (Fin d))) u‖ ≤
          (⨆ j : Fin (mk n), ‖1 - chi n j‖) * C := by
      filter_upwards [hC', hevent_max] with n hn hsmall
      have hz : ∀ j ∈ (Finset.univ : Finset (Fin (mk n))), ‖chi n j‖ ≤ 1 := by
        intro j _
        exact norm_charFun_le_one (μ := P.map fun ω ↦ ξk n j ω - truncMean ξk P h n j) u
      have hw : ∀ j ∈ (Finset.univ : Finset (Fin (mk n))), ‖cexp (chi n j - 1)‖ ≤ 1 := by
        intro j _
        rw [Complex.norm_exp]
        refine Real.exp_le_one_iff.mpr ?_
        have hre : (chi n j - 1).re = (chi n j).re - 1 := by simp
        rw [hre]
        have hre_le : (chi n j).re ≤ ‖chi n j‖ := Complex.re_le_norm _
        linarith [hz j (Finset.mem_univ j)]
      have hprod_le := norm_prod_sub_prod_le (Finset.univ : Finset (Fin (mk n)))
        (fun j => chi n j) (fun j => cexp (chi n j - 1)) hz hw
      have hterm_diff : ∀ j : Fin (mk n),
          ‖chi n j - cexp (chi n j - 1)‖ ≤ ‖1 - chi n j‖ ^ 2 := by
        intro j
        have hsmallj : ‖chi n j - 1‖ ≤ 1 := by
          have : chi n j - 1 = -(1 - chi n j) := by ring
          rw [this, norm_neg]
          exact hsmall j
        have h := Complex.norm_exp_sub_one_sub_id_le hsmallj
        have hrew : chi n j - cexp (chi n j - 1) = -(cexp (chi n j - 1) - 1 - (chi n j - 1)) := by
          ring
        rw [hrew, norm_neg]
        calc
          ‖cexp (chi n j - 1) - 1 - (chi n j - 1)‖ ≤ ‖chi n j - 1‖ ^ 2 := h
          _ = ‖1 - chi n j‖ ^ 2 := by
            congr 1
            rw [show chi n j - 1 = -(1 - chi n j) by ring, norm_neg]
      have hsum_le : ∑ j : Fin (mk n), ‖chi n j - cexp (chi n j - 1)‖ ≤
          ∑ j : Fin (mk n), ‖1 - chi n j‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => hterm_diff j
      have hsq_le : ∑ j : Fin (mk n), ‖1 - chi n j‖ ^ 2 ≤
          (⨆ j : Fin (mk n), ‖1 - chi n j‖) * ∑ j : Fin (mk n), ‖1 - chi n j‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hj : ‖1 - chi n j‖ ≤ ⨆ j : Fin (mk n), ‖1 - chi n j‖ := le_ciSup (hbdd n) j
        nlinarith [norm_nonneg (1 - chi n j)]
      calc
        ‖charFun ((μ ∘ k) n : Measure (EuclideanSpace ℝ (Fin d))) u -
            charFun ((μ' ∘ k) n : Measure (EuclideanSpace ℝ (Fin d))) u‖
            = ‖(∏ j : Fin (mk n), chi n j) -
                ∏ j : Fin (mk n), cexp (chi n j - 1)‖ := by
              rw [hdiff_eq n, norm_mul, hphase_norm n, one_mul]
        _ ≤ ∑ j : Fin (mk n), ‖chi n j - cexp (chi n j - 1)‖ := hprod_le
        _ ≤ ∑ j : Fin (mk n), ‖1 - chi n j‖ ^ 2 := hsum_le
        _ ≤ (⨆ j : Fin (mk n), ‖1 - chi n j‖) * ∑ j : Fin (mk n), ‖1 - chi n j‖ := hsq_le
        _ ≤ (⨆ j : Fin (mk n), ‖1 - chi n j‖) * C := by
          apply mul_le_mul_of_nonneg_left hn
          exact Real.iSup_nonneg (fun j : Fin (mk n) => norm_nonneg (1 - chi n j))
    have hmul : Tendsto (fun n => (⨆ j : Fin (mk n), ‖1 - chi n j‖) * C) atTop (𝓝 0) := by
      simpa using hmax.mul_const C
    have hnorm : Tendsto (fun n =>
        ‖charFun ((μ ∘ k) n : Measure (EuclideanSpace ℝ (Fin d))) u -
          charFun ((μ' ∘ k) n : Measure (EuclideanSpace ℝ (Fin d))) u‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
        (Eventually.of_forall fun n => norm_nonneg _) hevent_bound
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  constructor
  · intro hμk
    rw [Kallenberg.weak_convergence_iff_charFun (μ' ∘ k) ρ]
    intro u
    have h1 := (Kallenberg.weak_convergence_iff_charFun (μ ∘ k) ρ).mp hμk u
    have h2 := hdiff u (Or.inl ⟨ρ, hμk⟩)
    simpa [sub_sub_cancel] using h1.sub h2
  · intro hμ'k
    rw [Kallenberg.weak_convergence_iff_charFun (μ ∘ k) ρ]
    intro u
    have h1 := (Kallenberg.weak_convergence_iff_charFun (μ' ∘ k) ρ).mp hμ'k u
    have h2 := hdiff u (Or.inr ⟨ρ, hμ'k⟩)
    simpa [sub_add_cancel] using h2.add h1

end Kallenberg.Internal.InfinitelyDivisible
