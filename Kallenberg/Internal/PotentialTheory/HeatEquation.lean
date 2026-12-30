/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.LocalTime.BrownianDensities
public import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! # Auxiliary results: The heat equation for bounded continuous data

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.ExitTimes`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Laplacian

namespace Kallenberg.Internal.PotentialTheory

/-! ### The heat kernel and its derivatives -/

/-- The heat kernel `G(t, z) = (2 π t)^(-d/2) exp(-|z|² / (2t))` in `ℝ^d`, as a real function. -/
private noncomputable def heatKernel (d : ℕ) {E : Type*} [NormedAddCommGroup E] (t : ℝ) (z : E) : ℝ :=
  (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * t))

/-- The continuous linear map `v ↦ (w ↦ ⟪v, w⟫)` coming from the inner product. -/
private noncomputable def innerSLCLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →L[ℝ] (E →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun v => (innerSL ℝ v : E →L[ℝ] ℝ)
      map_add' := by
        intro v w
        ext u
        simp [innerSL_apply_apply]
      map_smul' := by
        intro c v
        ext u
        simp [innerSL_apply_apply] }
    1
    (by intro v; rw [one_mul]; exact le_of_eq (innerSL_apply_norm ℝ v))

private lemma innerSLCLM_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v u : E) : innerSLCLM E v u = inner ℝ v u :=
  innerSL_apply_apply ℝ v u

private lemma norm_innerSLCLM_le_one (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ‖innerSLCLM E‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_
  intro v
  rw [one_mul]
  exact le_of_eq (innerSL_apply_norm ℝ v)

/-- The spatial derivative of the heat kernel. -/
private noncomputable def heatKernelD1 (d : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (t : ℝ) (z : E) : E →L[ℝ] ℝ :=
  (-(heatKernel d t z / t)) • (innerSL ℝ z : E →L[ℝ] ℝ)

/-- The second spatial derivative of the heat kernel, as a curried bilinear form. -/
private noncomputable def heatKernelD2 (d : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (t : ℝ) (z : E) : E →L[ℝ] (E →L[ℝ] ℝ) :=
  (heatKernel d t z / t ^ 2) •
      ((innerSL ℝ z : E →L[ℝ] ℝ).smulRight (innerSL ℝ z : E →L[ℝ] ℝ)) +
    (-(heatKernel d t z / t)) • innerSLCLM E

/-- The time derivative of the heat kernel. -/
private noncomputable def heatKernelTimeDeriv (d : ℕ) {E : Type*} [NormedAddCommGroup E]
    (t : ℝ) (z : E) : ℝ :=
  (‖z‖ ^ 2 / (2 * t ^ 2) - (d : ℝ) / (2 * t)) * heatKernel d t z

private lemma heatKernel_pos {d : ℕ} {E : Type*} [NormedAddCommGroup E] {t : ℝ} (ht : 0 < t) (z : E) :
    0 < heatKernel d t z := by
  unfold heatKernel
  have hbase : 0 < 2 * Real.pi * t := by positivity
  positivity

private lemma brownianDensity_toReal_eq_heatKernel {d : ℕ} {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin d)) :
    (brownianDensity d t.toNNReal z).toReal = heatKernel d t z := by
  have ht' : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t (le_of_lt ht)
  have hnn : 0 ≤ (2 * Real.pi * (t.toNNReal : ℝ)) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖z‖ ^ 2 / (2 * (t.toNNReal : ℝ))) := by
    have hbase : 0 < 2 * Real.pi * (t.toNNReal : ℝ) := by positivity
    positivity
  rw [brownianDensity, ENNReal.toReal_ofReal hnn, heatKernel]
  simp only [ht']

private lemma hasFDerivAt_heatKernel {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (ht : 0 < t) (z : E) :
    HasFDerivAt (heatKernel d t) (heatKernelD1 d t z) z := by
  have hsq : HasFDerivAt (fun z : E => -‖z‖ ^ 2 / (2 * t))
      ((-(1 / t)) • (innerSL ℝ z : E →L[ℝ] ℝ)) z := by
    have h1 : HasFDerivAt (fun z : E => ‖z‖ ^ 2) (2 • (innerSL ℝ z : E →L[ℝ] ℝ)) z :=
      (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    have h2 : HasFDerivAt (fun z : E => -‖z‖ ^ 2 / (2 * t))
        ((-(1 / (2 * t))) • (2 • (innerSL ℝ z : E →L[ℝ] ℝ))) z := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        h1.const_mul (-(1 / (2 * t)))
    convert h2 using 1
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    module
  have hexp : HasFDerivAt (fun z : E => Real.exp (-‖z‖ ^ 2 / (2 * t)))
      (Real.exp (-‖z‖ ^ 2 / (2 * t)) • ((-(1 / t)) • (innerSL ℝ z : E →L[ℝ] ℝ))) z := hsq.exp
  have hmul := hexp.const_mul ((2 * Real.pi * t) ^ (-(d : ℝ) / 2))
  unfold heatKernel
  convert hmul using 1
  ext v
  simp only [heatKernelD1, heatKernel, smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [ht.ne']

private lemma hasFDerivAt_heatKernelD1 {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (ht : 0 < t) (z : E) :
    HasFDerivAt (heatKernelD1 d t) (heatKernelD2 d t z) z := by
  have hG : HasFDerivAt (heatKernel d t) (heatKernelD1 d t z) z :=
    hasFDerivAt_heatKernel ht z
  have ha : HasFDerivAt (fun z : E => -(heatKernel d t z / t))
      ((-(1 / t)) • heatKernelD1 d t z) z := by
    have h := (hG.const_mul (1 / t)).neg
    convert h using 1
    · ext z
      simp [div_eq_mul_inv, mul_comm]
    · simp
  have hL : HasFDerivAt (fun z : E => (innerSL ℝ z : E →L[ℝ] ℝ)) (innerSLCLM E) z :=
    (innerSLCLM E).hasFDerivAt
  have hprod := ha.smul hL
  unfold heatKernelD1
  convert hprod using 1
  ext v w
  simp only [heatKernelD2, heatKernelD1, ContinuousLinearMap.smulRight_apply,
    smul_apply, add_apply, innerSL_apply_apply, innerSLCLM_apply, smul_eq_mul]
  field_simp [ht.ne']
  ring

private lemma hasDerivAt_heatKernel {d : ℕ} {E : Type*} [NormedAddCommGroup E] {t : ℝ} (ht : 0 < t)
    (z : E) :
    HasDerivAt (fun s : ℝ => heatKernel d s z)
      (heatKernelTimeDeriv d t z) t := by
  have hbase : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using HasDerivAt.const_mul (2 * Real.pi) (hasDerivAt_id t)
  have hne : 2 * Real.pi * t ≠ 0 := by positivity
  have hpow : HasDerivAt (fun s : ℝ => (2 * Real.pi * s) ^ (-(d : ℝ) / 2))
      ((2 * Real.pi) * (-(d : ℝ) / 2) * (2 * Real.pi * t) ^ (-(d : ℝ) / 2 - 1)) t :=
    hbase.rpow_const (Or.inl hne)
  have harg : HasDerivAt (fun s : ℝ => -‖z‖ ^ 2 / (2 * s)) (‖z‖ ^ 2 / (2 * t ^ 2)) t := by
    have hden : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id t)
    have hdiv := (hasDerivAt_const t (-‖z‖ ^ 2)).div hden (mul_ne_zero two_ne_zero ht.ne')
    convert hdiv using 1
    field_simp
    ring
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-‖z‖ ^ 2 / (2 * s)))
      (Real.exp (-‖z‖ ^ 2 / (2 * t)) * (‖z‖ ^ 2 / (2 * t ^ 2))) t := by
    simpa [mul_comm] using harg.exp
  have hprod : HasDerivAt (fun s : ℝ => (2 * Real.pi * s) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖z‖ ^ 2 / (2 * s)))
      (((2 * Real.pi) * (-(d : ℝ) / 2) * (2 * Real.pi * t) ^ (-(d : ℝ) / 2 - 1)) *
          Real.exp (-‖z‖ ^ 2 / (2 * t)) +
        (2 * Real.pi * t) ^ (-(d : ℝ) / 2) *
          (Real.exp (-‖z‖ ^ 2 / (2 * t)) * (‖z‖ ^ 2 / (2 * t ^ 2)))) t :=
    hpow.mul hexp
  unfold heatKernel heatKernelTimeDeriv
  convert hprod using 1
  unfold heatKernel
  have hbase_ne : 2 * Real.pi * t ≠ 0 := by positivity
  rw [Real.rpow_sub_one hbase_ne]
  ring_nf
  field_simp [ht.ne']

/-! ### Gaussian domination -/

/-- A gaussian bound used to dominate the heat kernel and its derivatives. -/
private noncomputable def gaussBound {E : Type*} [NormedAddCommGroup E] (b : ℝ) (x0 z : E) : ℝ :=
  (1 + ‖z - x0‖ ^ 2) * Real.exp (-(1 / (4 * b)) * ‖z - x0‖ ^ 2)

private lemma one_add_sq_mul_exp_le {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    (1 + u) * Real.exp (-c * u) ≤ (1 + 2 / c) * Real.exp (-(c / 2) * u) := by
  have hv : 0 ≤ c * u / 2 := by positivity
  have h1 : 1 + c * u / 2 ≤ Real.exp (c * u / 2) := by
    linarith [Real.add_one_le_exp (c * u / 2)]
  have hmul : (2 / c) * (c * u / 2) = u := by field_simp [hc.ne']
  have h2 : 1 + u ≤ (1 + 2 / c) * (1 + c * u / 2) := by
    have hcpos : 0 < 2 / c := by positivity
    nlinarith [h1, hv, hmul, hcpos]
  have h3 : 1 + u ≤ (1 + 2 / c) * Real.exp (c * u / 2) := by
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hexp : Real.exp (-c * u) * Real.exp (c * u / 2) = Real.exp (-(c / 2) * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc (1 + u) * Real.exp (-c * u)
      ≤ (1 + 2 / c) * Real.exp (c * u / 2) * Real.exp (-c * u) := by
        exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = (1 + 2 / c) * (Real.exp (-c * u) * Real.exp (c * u / 2)) := by ring
    _ = (1 + 2 / c) * Real.exp (-(c / 2) * u) := by rw [hexp]

private lemma integrable_exp_neg_mul_sq_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {c : ℝ} (hc : 0 < c) (x0 : E) :
    Integrable (fun z : E => Real.exp (-c * ‖z - x0‖ ^ 2)) volume := by
  have hbase : Integrable (fun v : E => Real.exp (-c * ‖v‖ ^ 2)) volume := by
    have hcC : 0 < (c : ℂ).re := by simpa using hc
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E)
      (b := (c : ℂ)) (c := 0) (w := 0) hcC
    have h' : Integrable (fun v : E => Complex.exp (-(c : ℂ) * (‖v‖ : ℂ) ^ 2)) volume := by
      simpa using h
    have hre := Integrable.re h'
    have hfun : (fun v : E => RCLike.re (Complex.exp (-(c : ℂ) * (‖v‖ : ℂ) ^ 2))) =
        fun v => Real.exp (-c * ‖v‖ ^ 2) := by
      funext v
      have hneg : -(c : ℂ) * (‖v‖ : ℂ) ^ 2 = ((-c * ‖v‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hneg]
      change (Complex.exp ((-c * ‖v‖ ^ 2 : ℝ) : ℂ)).re = Real.exp (-c * ‖v‖ ^ 2)
      rw [Complex.exp_ofReal_re]
    rwa [hfun] at hre
  have hmp : MeasurePreserving (fun z : E => z + (-x0)) volume volume :=
    measurePreserving_add_right volume (-x0)
  have htrans : Integrable (fun z : E => Real.exp (-c * ‖z + (-x0)‖ ^ 2)) volume :=
    hmp.integrable_comp_of_integrable hbase
  simpa [sub_eq_add_neg] using htrans

private lemma integrable_gaussBound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {b : ℝ} (hb : 0 < b) (x0 : E) :
    Integrable (gaussBound b x0) volume := by
  have hc : 0 < 1 / (4 * b) := by positivity
  have hdom : Integrable (fun z : E =>
      (1 + 8 * b) * Real.exp (-(1 / (8 * b)) * ‖z - x0‖ ^ 2)) volume := by
    exact (integrable_exp_neg_mul_sq_norm (c := 1 / (8 * b)) (by positivity) x0).const_mul (1 + 8 * b)
  refine hdom.mono' ?_ ?_
  · have hcont : Continuous (gaussBound b x0) := by
      unfold gaussBound
      fun_prop
    exact hcont.aestronglyMeasurable
  · filter_upwards with z
    have hle := one_add_sq_mul_exp_le (c := 1 / (4 * b)) hc (sq_nonneg ‖z - x0‖)
    have hle' : (1 + ‖z - x0‖ ^ 2) * Real.exp (-(1 / (4 * b)) * ‖z - x0‖ ^ 2) ≤
        (1 + 8 * b) * Real.exp (-(1 / (8 * b)) * ‖z - x0‖ ^ 2) := by
      have hc' : 2 / (1 / (4 * b)) = 8 * b := by field_simp [hb.ne']; norm_num
      have hc'' : (1 / (4 * b)) / 2 = 1 / (8 * b) := by field_simp [hb.ne']; norm_num
      calc (1 + ‖z - x0‖ ^ 2) * Real.exp (-(1 / (4 * b)) * ‖z - x0‖ ^ 2)
          ≤ (1 + 2 / (1 / (4 * b))) * Real.exp (-((1 / (4 * b)) / 2) * ‖z - x0‖ ^ 2) := hle
        _ = (1 + 8 * b) * Real.exp (-(1 / (8 * b)) * ‖z - x0‖ ^ 2) := by
              rw [hc', hc'']
    have hnn : 0 ≤ gaussBound b x0 z := by
      unfold gaussBound
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    simpa [gaussBound] using hle'

private lemma exists_bound_heatKernel_derivs {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b : ℝ} (ha : 0 < a) (x0 : E) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc a b, ∀ x ∈ Metric.closedBall x0 1,
      ∀ z : E,
        |heatKernel d t (z - x)| ≤ C * gaussBound b x0 z ∧
        ‖heatKernelD1 d t (z - x)‖ ≤ C * gaussBound b x0 z ∧
        ‖heatKernelD2 d t (z - x)‖ ≤ C * gaussBound b x0 z ∧
        |heatKernelTimeDeriv d t (z - x)| ≤ C * gaussBound b x0 z := by
  let C0 : ℝ := (2 * Real.pi * a) ^ (-(d : ℝ) / 2)
  have hC0 : 0 < C0 := by
    have hbase : 0 < 2 * Real.pi * a := by positivity
    positivity
  let Cb : ℝ := C0 * Real.exp (1 / (2 * a))
  have hCb : 0 < Cb := by positivity
  let C : ℝ := max Cb (max (2 * Cb / a)
    (Cb * (2 / a ^ 2 + 1 / a + 1 / a ^ 2 + (d : ℝ) / (2 * a))))
  have hC : 0 < C := lt_of_lt_of_le hCb (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro t ht x hx z
  have hta : a ≤ t := ht.1
  have htb : t ≤ b := ht.2
  have ht0 : 0 < t := lt_of_lt_of_le ha hta
  have hx1 : ‖x - x0‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  let w : E := z - x
  let s : ℝ := ‖z - x0‖
  have hw_eq : w = (z - x0) - (x - x0) := by dsimp [w]; abel
  have hz_eq : z - x0 = w + (x - x0) := by dsimp [w]; abel
  have hs_def : s = ‖z - x0‖ := rfl
  have hws : ‖w‖ ≤ s + 1 := by
    rw [hw_eq]
    have h := norm_sub_le (z - x0) (x - x0)
    rw [hs_def]
    linarith only [h, hx1]
  have hsle : s ≤ ‖w‖ + 1 := by
    have h := norm_add_le w (x - x0)
    rw [hs_def, hz_eq]
    linarith only [h, hx1]
  have hwsq : s ^ 2 / 2 - 1 ≤ ‖w‖ ^ 2 := by
    have hs2 : s ^ 2 ≤ (‖w‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsle 2
    have hb2 : (‖w‖ + 1) ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 := by
      nlinarith only [sq_nonneg (‖w‖ - 1)]
    linarith only [hs2, hb2]
  have hwsq2 : ‖w‖ ^ 2 ≤ 2 * (1 + s ^ 2) := by
    have hs2 : ‖w‖ ^ 2 ≤ (s + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hws 2
    have hb2 : (s + 1) ^ 2 ≤ 2 * (1 + s ^ 2) := by nlinarith only [sq_nonneg (s - 1)]
    linarith only [hs2, hb2]
  have hcoeff : (2 * Real.pi * t) ^ (-(d : ℝ) / 2) ≤ C0 := by
    have hbasepos : 0 < 2 * Real.pi * a := by positivity
    have hle : 2 * Real.pi * a ≤ 2 * Real.pi * t := by nlinarith only [Real.pi_pos, hta]
    have hzexp : -(d : ℝ) / 2 ≤ 0 := by
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith only [hd0]
    exact Real.rpow_le_rpow_of_nonpos hbasepos hle hzexp
  have hneg : -‖w‖ ^ 2 / (2 * t) ≤ 1 / (2 * a) - s ^ 2 / (4 * b) := by
    have h1 : -‖w‖ ^ 2 / (2 * t) ≤ -s ^ 2 / (4 * t) + 1 / (2 * t) := by
      have h' : -‖w‖ ^ 2 ≤ -(s ^ 2 / 2 - 1) := by linarith only [hwsq]
      have hdiv := div_le_div_of_nonneg_right h' (by positivity : (0 : ℝ) ≤ 2 * t)
      have heq : -(s ^ 2 / 2 - 1) / (2 * t) = -s ^ 2 / (4 * t) + 1 / (2 * t) := by ring
      linarith only [hdiv, heq]
    have h2 : -s ^ 2 / (4 * t) ≤ -s ^ 2 / (4 * b) := by
      have hle : s ^ 2 / (4 * b) ≤ s ^ 2 / (4 * t) := by
        refine div_le_div_of_nonneg_left (sq_nonneg s) (by positivity) ?_
        linarith only [htb]
      have := neg_le_neg hle
      simpa [neg_div] using this
    have h3 : 1 / (2 * t) ≤ 1 / (2 * a) := by
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hta])
    have h4 : -s ^ 2 / (4 * t) + 1 / (2 * t) ≤ -s ^ 2 / (4 * b) + 1 / (2 * a) :=
      add_le_add h2 h3
    calc -‖w‖ ^ 2 / (2 * t)
        ≤ -s ^ 2 / (4 * t) + 1 / (2 * t) := h1
      _ ≤ -s ^ 2 / (4 * b) + 1 / (2 * a) := h4
      _ = 1 / (2 * a) - s ^ 2 / (4 * b) := by ring
  have hexp : Real.exp (-‖w‖ ^ 2 / (2 * t)) ≤
      Real.exp (1 / (2 * a)) * Real.exp (-(1 / (4 * b)) * s ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hre : 1 / (2 * a) + -(1 / (4 * b)) * s ^ 2 = 1 / (2 * a) - s ^ 2 / (4 * b) := by ring
    rw [hre]
    exact hneg
  have hGpos : 0 < heatKernel d t w := heatKernel_pos ht0 w
  have hG_eq : |heatKernel d t w| = heatKernel d t w := abs_of_pos hGpos
  have hG_bound : |heatKernel d t w| ≤ Cb * Real.exp (-(1 / (4 * b)) * s ^ 2) := by
    rw [hG_eq]
    unfold heatKernel
    have hmul : (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / (2 * t)) ≤
        C0 * (Real.exp (1 / (2 * a)) * Real.exp (-(1 / (4 * b)) * s ^ 2)) :=
      mul_le_mul hcoeff hexp (by positivity) hC0.le
    calc (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / (2 * t))
        ≤ C0 * (Real.exp (1 / (2 * a)) * Real.exp (-(1 / (4 * b)) * s ^ 2)) := hmul
      _ = Cb * Real.exp (-(1 / (4 * b)) * s ^ 2) := by unfold Cb; ring
  have hgb_eq : gaussBound b x0 z = (1 + s ^ 2) * Real.exp (-(1 / (4 * b)) * s ^ 2) := by
    unfold gaussBound
    dsimp [s]
  have hGB : |heatKernel d t w| ≤ Cb * gaussBound b x0 z := by
    rw [hgb_eq]
    have hone : 1 ≤ 1 + s ^ 2 := by linarith only [sq_nonneg s]
    have hle : Real.exp (-(1 / (4 * b)) * s ^ 2) ≤
        (1 + s ^ 2) * Real.exp (-(1 / (4 * b)) * s ^ 2) := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hone (Real.exp_pos _).le
    exact hG_bound.trans (mul_le_mul_of_nonneg_left hle hCb.le)
  have hD1_eq : ‖heatKernelD1 d t w‖ = |heatKernel d t w| / t * ‖w‖ := by
    unfold heatKernelD1
    rw [norm_smul, norm_neg, norm_div, Real.norm_eq_abs, abs_of_pos hGpos,
      Real.norm_eq_abs, abs_of_pos ht0, innerSL_apply_norm]
  have hD1_le : ‖heatKernelD1 d t w‖ ≤ (2 * Cb / a) * gaussBound b x0 z := by
    rw [hD1_eq, hgb_eq]
    have hdiv : |heatKernel d t w| / t ≤
        (Cb * Real.exp (-(1 / (4 * b)) * s ^ 2)) / a :=
      div_le_div₀ (by positivity) hG_bound ha hta
    have hwle : ‖w‖ ≤ 2 * (1 + s ^ 2) := by
      have hs1 : s + 1 ≤ 2 * (1 + s ^ 2) := by
        nlinarith only [sq_nonneg s, sq_nonneg (s - 1 / 2)]
      linarith only [hws, hs1]
    calc |heatKernel d t w| / t * ‖w‖
        ≤ ((Cb * Real.exp (-(1 / (4 * b)) * s ^ 2)) / a) * (2 * (1 + s ^ 2)) :=
          mul_le_mul hdiv hwle (norm_nonneg w) (by positivity)
      _ = (2 * Cb / a) * ((1 + s ^ 2) * Real.exp (-(1 / (4 * b)) * s ^ 2)) := by
          field_simp [ha.ne']
  have hD2_norm : ‖heatKernelD2 d t w‖ ≤
      |heatKernel d t w| / t ^ 2 * ‖w‖ ^ 2 + |heatKernel d t w| / t := by
    unfold heatKernelD2
    calc ‖(heatKernel d t w / t ^ 2) •
            ((innerSL ℝ w : E →L[ℝ] ℝ).smulRight (innerSL ℝ w : E →L[ℝ] ℝ)) +
            (-(heatKernel d t w / t)) • innerSLCLM E‖
        ≤ ‖(heatKernel d t w / t ^ 2) •
              ((innerSL ℝ w : E →L[ℝ] ℝ).smulRight (innerSL ℝ w : E →L[ℝ] ℝ))‖ +
            ‖(-(heatKernel d t w / t)) • innerSLCLM E‖ := norm_add_le _ _
      _ = |heatKernel d t w| / t ^ 2 * ‖w‖ ^ 2 +
            |heatKernel d t w| / t * ‖innerSLCLM E‖ := by
            simp only [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm,
              norm_smul, norm_neg, norm_div, norm_pow, Real.norm_eq_abs,
              abs_of_pos hGpos, abs_of_pos ht0]
            ring
      _ ≤ |heatKernel d t w| / t ^ 2 * ‖w‖ ^ 2 + |heatKernel d t w| / t * 1 := by
            gcongr
            exact norm_innerSLCLM_le_one E
      _ = |heatKernel d t w| / t ^ 2 * ‖w‖ ^ 2 + |heatKernel d t w| / t := by ring
  have hD2_le : ‖heatKernelD2 d t w‖ ≤ Cb * (2 / a ^ 2 + 1 / a) * gaussBound b x0 z := by
    refine hD2_norm.trans ?_
    rw [hgb_eq]
    have hdiv2 : |heatKernel d t w| / t ^ 2 ≤
        (Cb * Real.exp (-(1 / (4 * b)) * s ^ 2)) / a ^ 2 := by
      refine div_le_div₀ (by positivity) hG_bound (by positivity) ?_
      have hpow : a ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ ha.le hta 2
      linarith only [hpow]
    have hdiv1 : |heatKernel d t w| / t ≤
        (Cb * Real.exp (-(1 / (4 * b)) * s ^ 2)) / a :=
      div_le_div₀ (by positivity) hG_bound ha hta
    have hterm1 : |heatKernel d t w| / t ^ 2 * ‖w‖ ^ 2 ≤
        ((Cb * Real.exp (-(1 / (4 * b)) * s ^ 2)) / a ^ 2) * (2 * (1 + s ^ 2)) :=
      mul_le_mul hdiv2 hwsq2 (sq_nonneg _) (by positivity)
    have hterm2 : |heatKernel d t w| / t ≤
        ((Cb * Real.exp (-(1 / (4 * b)) * s ^ 2)) / a) * (1 + s ^ 2) := by
      have hone : 1 ≤ 1 + s ^ 2 := by linarith only [sq_nonneg s]
      calc |heatKernel d t w| / t
          ≤ (Cb * Real.exp (-(1 / (4 * b)) * s ^ 2)) / a := hdiv1
        _ ≤ ((Cb * Real.exp (-(1 / (4 * b)) * s ^ 2)) / a) * (1 + s ^ 2) := by
            simpa [mul_one] using mul_le_mul_of_nonneg_left hone (by positivity)
    calc |heatKernel d t w| / t ^ 2 * ‖w‖ ^ 2 + |heatKernel d t w| / t
        ≤ ((Cb * Real.exp (-(1 / (4 * b)) * s ^ 2)) / a ^ 2) * (2 * (1 + s ^ 2)) +
            ((Cb * Real.exp (-(1 / (4 * b)) * s ^ 2)) / a) * (1 + s ^ 2) :=
          add_le_add hterm1 hterm2
      _ = Cb * (2 / a ^ 2 + 1 / a) * ((1 + s ^ 2) * Real.exp (-(1 / (4 * b)) * s ^ 2)) := by
          field_simp [ha.ne']
  have hTime_le : |heatKernelTimeDeriv d t w| ≤
      Cb * (1 / a ^ 2 + (d : ℝ) / (2 * a)) * gaussBound b x0 z := by
    rw [hgb_eq]
    unfold heatKernelTimeDeriv
    rw [abs_mul]
    have hcoef : |‖w‖ ^ 2 / (2 * t ^ 2) - (d : ℝ) / (2 * t)| ≤
        ‖w‖ ^ 2 / (2 * a ^ 2) + (d : ℝ) / (2 * a) := by
      have h1 : ‖w‖ ^ 2 / (2 * t ^ 2) ≤ ‖w‖ ^ 2 / (2 * a ^ 2) := by
        refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
        have hpow : a ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ ha.le hta 2
        linarith only [hpow]
      have h2 : (d : ℝ) / (2 * t) ≤ (d : ℝ) / (2 * a) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        linarith only [hta]
      have hb0 : 0 ≤ (d : ℝ) / (2 * t) := by positivity
      have hc20 : 0 ≤ (d : ℝ) / (2 * a) := by positivity
      have hc1t : 0 ≤ ‖w‖ ^ 2 / (2 * t ^ 2) := by positivity
      have hc10 : 0 ≤ ‖w‖ ^ 2 / (2 * a ^ 2) := by positivity
      exact abs_sub_le_iff.mpr ⟨by linarith only [h1, hb0, hc20], by linarith only [h2, hc1t, hc10, hc20]⟩
    have hcoef2 : |‖w‖ ^ 2 / (2 * t ^ 2) - (d : ℝ) / (2 * t)| ≤
        (1 / a ^ 2 + (d : ℝ) / (2 * a)) * (1 + s ^ 2) := by
      have h1 : ‖w‖ ^ 2 / (2 * a ^ 2) ≤ (1 / a ^ 2) * (1 + s ^ 2) := by
        have hle : ‖w‖ ^ 2 / (2 * a ^ 2) ≤ (1 + s ^ 2) / a ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hwsq2, sq_nonneg a]
        have heq : (1 + s ^ 2) / a ^ 2 = (1 / a ^ 2) * (1 + s ^ 2) := by ring
        rwa [heq] at hle
      have h2 : (d : ℝ) / (2 * a) ≤ ((d : ℝ) / (2 * a)) * (1 + s ^ 2) := by
        have hone : 1 ≤ 1 + s ^ 2 := by linarith only [sq_nonneg s]
        simpa [mul_one] using mul_le_mul_of_nonneg_left hone (by positivity)
      calc |‖w‖ ^ 2 / (2 * t ^ 2) - (d : ℝ) / (2 * t)|
          ≤ ‖w‖ ^ 2 / (2 * a ^ 2) + (d : ℝ) / (2 * a) := hcoef
        _ ≤ (1 / a ^ 2) * (1 + s ^ 2) + ((d : ℝ) / (2 * a)) * (1 + s ^ 2) :=
            add_le_add h1 h2
        _ = (1 / a ^ 2 + (d : ℝ) / (2 * a)) * (1 + s ^ 2) := by ring
    calc |‖w‖ ^ 2 / (2 * t ^ 2) - (d : ℝ) / (2 * t)| * |heatKernel d t w|
        ≤ ((1 / a ^ 2 + (d : ℝ) / (2 * a)) * (1 + s ^ 2)) *
            (Cb * Real.exp (-(1 / (4 * b)) * s ^ 2)) :=
          mul_le_mul hcoef2 hG_bound (abs_nonneg _) (by positivity)
      _ = Cb * (1 / a ^ 2 + (d : ℝ) / (2 * a)) *
            ((1 + s ^ 2) * Real.exp (-(1 / (4 * b)) * s ^ 2)) := by ring
  have hgb_nn : 0 ≤ gaussBound b x0 z := by
    unfold gaussBound
    positivity
  have hC_Cb : Cb ≤ C := le_max_left _ _
  have hC_D1 : 2 * Cb / a ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC_D2 : Cb * (2 / a ^ 2 + 1 / a) ≤ C := by
    refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
    refine mul_le_mul_of_nonneg_left ?_ hCb.le
    have hnn : 0 ≤ 1 / a ^ 2 + (d : ℝ) / (2 * a) := by positivity
    linarith only [hnn]
  have hC_T : Cb * (1 / a ^ 2 + (d : ℝ) / (2 * a)) ≤ C := by
    refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
    refine mul_le_mul_of_nonneg_left ?_ hCb.le
    have hnn : 0 ≤ 2 / a ^ 2 + 1 / a := by positivity
    linarith only [hnn]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hGB.trans (mul_le_mul_of_nonneg_right hC_Cb hgb_nn)
  · exact hD1_le.trans (mul_le_mul_of_nonneg_right hC_D1 hgb_nn)
  · exact hD2_le.trans (mul_le_mul_of_nonneg_right hC_D2 hgb_nn)
  · exact hTime_le.trans (mul_le_mul_of_nonneg_right hC_T hgb_nn)

/-! ### Continuity of the heat kernel and its derivatives -/

private lemma continuousAt_heatKernel {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (p : ℝ × E) (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × E => heatKernel d q.1 q.2) p := by
  unfold heatKernel
  have hbase : ContinuousAt (fun q : ℝ × E => 2 * Real.pi * q.1) p := by fun_prop
  have hpow : ContinuousAt (fun q : ℝ × E => (2 * Real.pi * q.1) ^ (-(d : ℝ) / 2)) p := by
    refine hbase.rpow_const (Or.inl ?_)
    exact ne_of_gt (mul_pos (mul_pos (by norm_num) Real.pi_pos) hp)
  have hnum : ContinuousAt (fun q : ℝ × E => -‖q.2‖ ^ 2) p := by fun_prop
  have hden : ContinuousAt (fun q : ℝ × E => 2 * q.1) p := by fun_prop
  have harg : ContinuousAt (fun q : ℝ × E => -‖q.2‖ ^ 2 / (2 * q.1)) p :=
    hnum.div hden (mul_ne_zero two_ne_zero hp.ne')
  have hexp : ContinuousAt (fun q : ℝ × E => Real.exp (-‖q.2‖ ^ 2 / (2 * q.1))) p :=
    Real.continuous_exp.continuousAt.comp harg
  exact hpow.mul hexp

private lemma continuousAt_heatKernelD1 {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : ℝ × E) (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × E => heatKernelD1 d q.1 q.2) p := by
  unfold heatKernelD1
  have hG : ContinuousAt (fun q : ℝ × E => heatKernel d q.1 q.2) p :=
    continuousAt_heatKernel p hp
  have hscalar : ContinuousAt (fun q : ℝ × E => -(heatKernel d q.1 q.2 / q.1)) p :=
    (hG.div continuousAt_fst hp.ne').neg
  have hinner : ContinuousAt (fun q : ℝ × E => (innerSL ℝ q.2 : E →L[ℝ] ℝ)) p := by
    have hcont : Continuous (fun q : ℝ × E => (innerSL ℝ q.2 : E →L[ℝ] ℝ)) :=
      (innerSLCLM E).continuous.comp continuous_snd
    exact hcont.continuousAt
  exact hscalar.smul hinner

private lemma continuousAt_heatKernelD2 {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : ℝ × E) (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × E => heatKernelD2 d q.1 q.2) p := by
  unfold heatKernelD2
  have hG : ContinuousAt (fun q : ℝ × E => heatKernel d q.1 q.2) p :=
    continuousAt_heatKernel p hp
  have hscalar2 : ContinuousAt (fun q : ℝ × E => heatKernel d q.1 q.2 / q.1 ^ 2) p :=
    hG.div (continuousAt_fst.pow 2) (pow_ne_zero 2 hp.ne')
  have hscalar1 : ContinuousAt (fun q : ℝ × E => -(heatKernel d q.1 q.2 / q.1)) p :=
    (hG.div continuousAt_fst hp.ne').neg
  have hinner_cont : Continuous (fun q : ℝ × E => (innerSL ℝ q.2 : E →L[ℝ] ℝ)) :=
    (innerSLCLM E).continuous.comp continuous_snd
  have hsmul : ContinuousAt (fun q : ℝ × E =>
      ((innerSL ℝ q.2 : E →L[ℝ] ℝ).smulRight (innerSL ℝ q.2 : E →L[ℝ] ℝ))) p := by
    have hbilin : Continuous (fun q : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) =>
        (ContinuousLinearMap.smulRight q.1 q.2 : E →L[ℝ] (E →L[ℝ] ℝ))) :=
      (isBoundedBilinearMap_smulRight : IsBoundedBilinearMap ℝ _).continuous
    exact (hbilin.comp (hinner_cont.prodMk hinner_cont)).continuousAt
  exact (hscalar2.smul hsmul).add (hscalar1.smul continuousAt_const)

private lemma continuousAt_heatKernelTimeDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (p : ℝ × E) (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × E => heatKernelTimeDeriv d q.1 q.2) p := by
  unfold heatKernelTimeDeriv
  have hG : ContinuousAt (fun q : ℝ × E => heatKernel d q.1 q.2) p :=
    continuousAt_heatKernel p hp
  have hnum : ContinuousAt (fun q : ℝ × E => ‖q.2‖ ^ 2) p := by fun_prop
  have hden1 : ContinuousAt (fun q : ℝ × E => 2 * q.1 ^ 2) p := by fun_prop
  have hden2 : ContinuousAt (fun q : ℝ × E => 2 * q.1) p := by fun_prop
  have hc1 : ContinuousAt (fun q : ℝ × E => ‖q.2‖ ^ 2 / (2 * q.1 ^ 2)) p :=
    hnum.div hden1 (mul_ne_zero two_ne_zero (pow_ne_zero 2 hp.ne'))
  have hc2 : ContinuousAt (fun q : ℝ × E => (d : ℝ) / (2 * q.1)) p :=
    continuousAt_const.div hden2 (mul_ne_zero two_ne_zero hp.ne')
  exact (hc1.sub hc2).mul hG

/-! ### Convolution with the heat kernel -/

private noncomputable def heatConv (d : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  ∫ z, f z * heatKernel d t (z - x) ∂volume

private noncomputable def heatConvD1 (d : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (t : ℝ) (x : E) : E →L[ℝ] ℝ :=
  ∫ z, f z • (-(heatKernelD1 d t (z - x))) ∂volume

private noncomputable def heatConvD2 (d : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (t : ℝ) (x : E) : E →L[ℝ] (E →L[ℝ] ℝ) :=
  ∫ z, f z • heatKernelD2 d t (z - x) ∂volume

private noncomputable def heatConvTimeDeriv (d : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  ∫ z, f z * heatKernelTimeDeriv d t (z - x) ∂volume

private lemma exists_pos_abs_bound {α : Type*} {f : α → ℝ} (h : ∃ C, ∀ x, |f x| ≤ C) :
    ∃ C, 0 < C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := h
  exact ⟨|C| + 1, by positivity, fun x => (hC x).trans (by linarith [le_abs_self C])⟩

/-- The kernel `K t z` is continuous in `(t, z)` for `t > 0`, and `K t (z - x)` is dominated by a
multiple of `gaussBound b x0 z`, uniformly for `t` in a compact interval `[a, b]` with `a > 0` and
`x` in the unit ball of center `x0`. -/
private structure IsGaussDominated {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V] (K : ℝ → E → V) : Prop where
  continuousAt : ∀ p : ℝ × E, 0 < p.1 → ContinuousAt (fun q : ℝ × E ↦ K q.1 q.2) p
  bound : ∀ (a b : ℝ), 0 < a → ∀ x0 : E, ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x ∈ Metric.closedBall x0 1, ∀ z : E,
    ‖K t (z - x)‖ ≤ C * gaussBound b x0 z

private lemma isGaussDominated_heatKernel {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsGaussDominated (heatKernel d : ℝ → E → ℝ) :=
  ⟨continuousAt_heatKernel, fun _ _ ha x0 ↦
    let ⟨C, _, hC⟩ := exists_bound_heatKernel_derivs ha x0
    ⟨C, fun t ht x hx z ↦ (hC t ht x hx z).1⟩⟩

private lemma isGaussDominated_neg_heatKernelD1 {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsGaussDominated (fun t (z : E) ↦ -(heatKernelD1 d t z)) :=
  ⟨fun p hp ↦ (continuousAt_heatKernelD1 p hp).neg, fun _ _ ha x0 ↦
    let ⟨C, _, hC⟩ := exists_bound_heatKernel_derivs ha x0
    ⟨C, fun t ht x hx z ↦ (norm_neg _).trans_le (hC t ht x hx z).2.1⟩⟩

private lemma isGaussDominated_heatKernelD2 {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsGaussDominated (fun t (z : E) ↦ heatKernelD2 d t z) :=
  ⟨continuousAt_heatKernelD2, fun _ _ ha x0 ↦
    let ⟨C, _, hC⟩ := exists_bound_heatKernel_derivs ha x0
    ⟨C, fun t ht x hx z ↦ (hC t ht x hx z).2.2.1⟩⟩

private lemma isGaussDominated_heatKernelTimeDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsGaussDominated (heatKernelTimeDeriv d : ℝ → E → ℝ) :=
  ⟨continuousAt_heatKernelTimeDeriv, fun _ _ ha x0 ↦
    let ⟨C, _, hC⟩ := exists_bound_heatKernel_derivs ha x0
    ⟨C, fun t ht x hx z ↦ (hC t ht x hx z).2.2.2⟩⟩

private lemma norm_smul_le_gaussBound {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a A C b : ℝ} {x0 z : E} {v : V} (ha : |a| ≤ A) (hv : ‖v‖ ≤ C * gaussBound b x0 z) :
    ‖a • v‖ ≤ A * C * gaussBound b x0 z := by
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul ha hv (norm_nonneg _) ((abs_nonneg _).trans ha)

/-- A bounded continuous function times a dominated kernel is integrable. -/
private lemma IsGaussDominated.integrable {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : ℝ → E → V} (hK : IsGaussDominated K) {f : E → ℝ} (hf : Continuous f) (hfb : ∃ C, ∀ x, |f x| ≤ C)
    {t : ℝ} (ht : 0 < t) (x0 : E) : Integrable (fun z : E ↦ f z • K t (z - x0)) volume := by
  obtain ⟨C, hC⟩ := hK.bound t t ht x0
  obtain ⟨A, hA⟩ := hfb
  have hcont : Continuous fun z : E ↦ K t (z - x0) := continuous_iff_continuousAt.2 fun z ↦
    (hK.continuousAt (t, z - x0) ht).comp' (f := fun z : E ↦ (t, z - x0)) (x := z) (by fun_prop)
  exact ((integrable_gaussBound ht x0).const_mul (A * C)).mono' (hf.smul hcont).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ norm_smul_le_gaussBound (hA z)
      (hC t ⟨le_rfl, le_rfl⟩ x0 (Metric.mem_closedBall_self zero_le_one) z))

/-- The integral of a bounded continuous function against a dominated kernel `K t (z - x)` is
continuous in `(t, x)` for `t > 0`. -/
private lemma IsGaussDominated.continuousOn_integral {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : ℝ → E → V} (hK : IsGaussDominated K) {f : E → ℝ} (hf : Continuous f) (hfb : ∃ C, ∀ x, |f x| ≤ C) :
    ContinuousOn (fun p : ℝ × E ↦ ∫ z, f z • K p.1 (z - p.2)) (Set.Ioi 0 ×ˢ Set.univ) := by
  intro p0 hp
  have hp0 : 0 < p0.1 := hp.1
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨C, hC⟩ := hK.bound (p0.1 / 2) (3 * p0.1 / 2) (half_pos hp0) p0.2
  obtain ⟨A, hA⟩ := hfb
  have hnhds : Set.Ioo (p0.1 / 2) (3 * p0.1 / 2) ×ˢ Metric.ball p0.2 1 ∈ 𝓝 p0 :=
    (isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds
      ⟨⟨by linarith, by linarith⟩, Metric.mem_ball_self zero_lt_one⟩
  refine continuousAt_of_dominated (bound := fun z ↦ A * C * gaussBound (3 * p0.1 / 2) p0.2 z) ?_ ?_
    ((integrable_gaussBound (by positivity) _).const_mul _) (Eventually.of_forall fun z ↦ ?_)
  · filter_upwards [hnhds] with p hp
    exact (hK.integrable hf ⟨A, hA⟩ ((half_pos hp0).trans hp.1.1) p.2).aestronglyMeasurable
  · filter_upwards [hnhds] with p hp
    exact Eventually.of_forall fun z ↦ norm_smul_le_gaussBound (hA z)
      (hC p.1 ⟨hp.1.1.le, hp.1.2.le⟩ p.2 (Metric.ball_subset_closedBall hp.2) z)
  · exact continuousAt_const.smul ((hK.continuousAt (p0.1, z - p0.2) hp0).comp'
      (f := fun p : ℝ × E ↦ (p.1, z - p.2)) (x := p0) (by fun_prop))

/-- Differentiation under the integral sign in the space variable, for a dominated kernel whose
derivative is dominated. -/
private lemma IsGaussDominated.hasFDerivAt_integral {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : ℝ → E → V} (hK : IsGaussDominated K) {K' : ℝ → E → E →L[ℝ] V} (hK' : IsGaussDominated K')
    {f : E → ℝ} (hf : Continuous f) (hfb : ∃ C, ∀ x, |f x| ≤ C) {t : ℝ} (ht : 0 < t)
    (hderiv : ∀ z x, HasFDerivAt (fun x ↦ K t (z - x)) (K' t (z - x)) x) (x0 : E) :
    HasFDerivAt (fun x ↦ ∫ z, f z • K t (z - x)) (∫ z, f z • K' t (z - x0)) x0 := by
  obtain ⟨C, hC⟩ := hK'.bound t t ht x0
  have hfb' := hfb
  obtain ⟨A, hA⟩ := hfb
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x z ↦ f z • K t (z - x)) (F' := fun x z ↦ f z • K' t (z - x))
    (bound := fun z ↦ A * C * gaussBound t x0 z) (Metric.ball_mem_nhds x0 zero_lt_one)
    (Eventually.of_forall fun x ↦ (hK.integrable hf hfb' ht x).aestronglyMeasurable)
    (hK.integrable hf hfb' ht x0) (hK'.integrable hf hfb' ht x0).aestronglyMeasurable
    (Eventually.of_forall fun z x hx ↦ norm_smul_le_gaussBound (hA z)
      (hC t ⟨le_rfl, le_rfl⟩ x (Metric.ball_subset_closedBall hx) z))
    ((integrable_gaussBound ht x0).const_mul _)
    (Eventually.of_forall fun z x _ ↦ (hderiv z x).const_smul (f z))

/-! ### The heat kernel representation of the Brownian semigroup -/

private lemma map_withDensity_add_right_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g : E → ℝ≥0∞) (hg : Measurable g) (x : E) :
    (volume.withDensity g).map (fun y : E => y + x) =
      volume.withDensity (fun z : E => g (z - x)) := by
  ext s hs
  rw [Measure.map_apply (measurable_add_const x) hs]
  calc (volume.withDensity g) ((fun y : E => y + x) ⁻¹' s)
      = ∫⁻ y in (fun y : E => y + x) ⁻¹' s, g y ∂volume :=
        withDensity_apply g ((measurable_add_const x) hs)
    _ = ∫⁻ y in (fun y : E => y + x) ⁻¹' s, (fun z => g (z - x)) (y + x) ∂volume := by
        simp
    _ = ∫⁻ z in s, g (z - x) ∂volume := by
        have hmp : MeasurePreserving (fun y : E => y + x) volume volume :=
          measurePreserving_add_right volume x
        exact hmp.setLIntegral_comp_preimage hs
          (hg.comp (measurable_id.sub measurable_const))
    _ = (volume.withDensity (fun z : E => g (z - x))) s := by
        rw [withDensity_apply _ hs]

private lemma map_eval_eq_withDensity_brownianDensity {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ≥0} (ht : 0 < t) :
    (Q x).map (fun ω => ω.1 t) =
      volume.withDensity (fun z => brownianDensity d t (z - x)) := by
  have hmap0 := Kallenberg.Internal.LocalTime.map_eq_withDensity_brownianDensity_of_isBrownianVec (hQ x) ht
  have hm1 : Measurable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) => ω.1 t - x) :=
    (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval t).sub_const x
  have hm2 : Measurable (fun y : EuclideanSpace ℝ (Fin d) => y + x) := measurable_add_const x
  calc (Q x).map (fun ω => ω.1 t)
      = (Q x).map ((fun y : EuclideanSpace ℝ (Fin d) => y + x) ∘
            fun ω => ω.1 t - x) := by
          congr 1
          funext ω
          simp
    _ = ((Q x).map (fun ω => ω.1 t - x)).map (fun y => y + x) := by
          rw [Measure.map_map hm2 hm1]
    _ = (volume.withDensity (brownianDensity d t)).map (fun y => y + x) := by rw [hmap0]
    _ = volume.withDensity (fun z => brownianDensity d t (z - x)) :=
          map_withDensity_add_right_eq (brownianDensity d t)
            (Kallenberg.Internal.LocalTime.measurable_brownianDensity_right d t) x

private lemma integral_brownian_eq_heatConv {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, f (ω.1 t.toNNReal) ∂Q x = heatConv d f t x := by
  have ht0 : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hmeas : AEMeasurable
      (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) => ω.1 t.toNNReal) (Q x) :=
    (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval t.toNNReal).aemeasurable
  rw [← integral_map hmeas hf.aestronglyMeasurable]
  rw [map_eval_eq_withDensity_brownianDensity hQ x ht0]
  have hdens : Measurable (fun z : EuclideanSpace ℝ (Fin d) =>
      brownianDensity d t.toNNReal (z - x)) :=
    (Kallenberg.Internal.LocalTime.measurable_brownianDensity_right d t.toNNReal).comp
      (measurable_id.sub measurable_const)
  rw [integral_withDensity_eq_integral_toReal_smul hdens
    (Eventually.of_forall fun z => by simp [brownianDensity]) f]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [brownianDensity_toReal_eq_heatKernel ht (z - x)]
  simp [smul_eq_mul, mul_comm]

private lemma hasFDerivAt_heatKernel_sub {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (ht : 0 < t) (z x : E) :
    HasFDerivAt (fun x : E => heatKernel d t (z - x)) (-(heatKernelD1 d t (z - x))) x := by
  have hsub : HasFDerivAt (fun x : E => z - x) (-(ContinuousLinearMap.id ℝ E)) x := (hasFDerivAt_id x).const_sub z
  have hcomp := (hasFDerivAt_heatKernel (d := d) ht (z - x)).comp x hsub
  convert hcomp using 1
  · ext v
    simp
  · ext v
    simp

private lemma hasFDerivAt_neg_heatKernelD1_sub {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (ht : 0 < t) (z x : E) :
    HasFDerivAt (fun x : E => -(heatKernelD1 d t (z - x))) (heatKernelD2 d t (z - x)) x := by
  have hsub : HasFDerivAt (fun x : E => z - x) (-(ContinuousLinearMap.id ℝ E)) x := (hasFDerivAt_id x).const_sub z
  have hcomp := ((hasFDerivAt_heatKernelD1 (d := d) ht (z - x)).comp x hsub).neg
  convert hcomp using 1
  · ext v
    simp
  · ext v w
    simp

private lemma hasFDerivAt_heatConv {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) (hfb : ∃ C, ∀ x, |f x| ≤ C)
    {t : ℝ} (ht : 0 < t) (x0 : E) :
    HasFDerivAt (heatConv d f t) (heatConvD1 d f t x0) x0 :=
  isGaussDominated_heatKernel.hasFDerivAt_integral isGaussDominated_neg_heatKernelD1 hf hfb ht (hasFDerivAt_heatKernel_sub ht) x0

private lemma hasFDerivAt_heatConvD1 {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) (hfb : ∃ C, ∀ x, |f x| ≤ C)
    {t : ℝ} (ht : 0 < t) (x0 : E) :
    HasFDerivAt (heatConvD1 d f t) (heatConvD2 d f t x0) x0 :=
  isGaussDominated_neg_heatKernelD1.hasFDerivAt_integral isGaussDominated_heatKernelD2 hf hfb ht (hasFDerivAt_neg_heatKernelD1_sub ht) x0

private lemma hasDerivAt_heatConv {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) (hfb : ∃ C, ∀ x, |f x| ≤ C)
    {t : ℝ} (ht : 0 < t) (x0 : E) :
    HasDerivAt (fun s : ℝ => heatConv d f s x0) (heatConvTimeDeriv d f t x0) t := by
  obtain ⟨C, hC⟩ := (isGaussDominated_heatKernelTimeDeriv (d := d)).bound (t / 2) (3 * t / 2) (half_pos ht) x0
  have hfb' := hfb
  obtain ⟨A, hA⟩ := hfb
  have hball : ∀ s ∈ Metric.ball t (t / 2), s ∈ Set.Ioo (t / 2) (3 * t / 2) := fun s hs ↦ by
    rw [Real.ball_eq_Ioo] at hs
    constructor <;> linarith [hs.1, hs.2]
  have hnhds : Metric.ball t (t / 2) ∈ 𝓝 t := Metric.ball_mem_nhds t (half_pos ht)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s z ↦ f z * heatKernel d s (z - x0))
    (F' := fun s z ↦ f z * heatKernelTimeDeriv d s (z - x0)) (bound := fun z ↦ A * C * gaussBound (3 * t / 2) x0 z) hnhds
    (by
      filter_upwards [hnhds] with s hs
      exact (isGaussDominated_heatKernel.integrable hf hfb' ((half_pos ht).trans (hball s hs).1) x0).aestronglyMeasurable)
    (isGaussDominated_heatKernel.integrable hf hfb' ht x0)
    (isGaussDominated_heatKernelTimeDeriv.integrable hf hfb' ht x0).aestronglyMeasurable
    (Eventually.of_forall fun z s hs ↦ norm_smul_le_gaussBound (hA z)
      (hC s ⟨(hball s hs).1.le, (hball s hs).2.le⟩ x0 (Metric.mem_closedBall_self zero_le_one) z))
    ((integrable_gaussBound (by positivity) x0).const_mul _)
    (Eventually.of_forall fun z s hs ↦
      (hasDerivAt_heatKernel (d := d) ((half_pos ht).trans (hball s hs).1) (z - x0)).const_mul (f z))).2

/-! ### Joint continuity of the convolution and its derivatives -/

private lemma continuousOn_heatConvD1 {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) (hfb : ∃ C, ∀ x, |f x| ≤ C) :
    ContinuousOn (fun p : ℝ × E => heatConvD1 d f p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) :=
  isGaussDominated_neg_heatKernelD1.continuousOn_integral hf hfb

private lemma continuousOn_heatConvD2 {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) (hfb : ∃ C, ∀ x, |f x| ≤ C) :
    ContinuousOn (fun p : ℝ × E => heatConvD2 d f p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) :=
  isGaussDominated_heatKernelD2.continuousOn_integral hf hfb

private lemma continuousOn_heatConvTimeDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) (hfb : ∃ C, ∀ x, |f x| ≤ C) :
    ContinuousOn (fun p : ℝ × E => heatConvTimeDeriv d f p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) :=
  isGaussDominated_heatKernelTimeDeriv.continuousOn_integral hf hfb

private lemma continuous_heatConvD2_fst {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) (hfb : ∃ C, ∀ x, |f x| ≤ C)
    {t : ℝ} (ht : 0 < t) : Continuous (heatConvD2 d f t) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hs : Set.Ioi 0 ×ˢ (Set.univ : Set E) ∈ 𝓝 (t, x) := by
    refine (isOpen_Ioi.prod isOpen_univ).mem_nhds ?_
    simp [ht]
  have hca : ContinuousAt (fun p : ℝ × E => heatConvD2 d f p.1 p.2) (t, x) :=
    (continuousOn_heatConvD2 hf hfb).continuousAt hs
  exact (hca.comp' (f := fun y : E => (t, y)) (x := x)
    (continuousAt_const.prodMk continuousAt_id))

private lemma contDiff_heatConvD1 {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) (hfb : ∃ C, ∀ x, |f x| ≤ C)
    {t : ℝ} (ht : 0 < t) : ContDiff ℝ 1 (heatConvD1 d f t) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (hasFDerivAt_heatConvD1 hf hfb ht x).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ (heatConvD1 d f t) = heatConvD2 d f t :=
    funext fun x => (hasFDerivAt_heatConvD1 hf hfb ht x).fderiv
  rw [hfderiv]
  exact continuous_heatConvD2_fst hf hfb ht

private lemma contDiff_heatConv {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) (hfb : ∃ C, ∀ x, |f x| ≤ C)
    {t : ℝ} (ht : 0 < t) : ContDiff ℝ 2 (heatConv d f t) := by
  refine (contDiff_succ_iff_fderiv (n := 1) (f := heatConv d f t)).2 ?_
  refine ⟨fun x => (hasFDerivAt_heatConv hf hfb ht x).differentiableAt, ?_, ?_⟩
  · simp
  · have hfderiv : fderiv ℝ (heatConv d f t) = heatConvD1 d f t :=
      funext fun x => (hasFDerivAt_heatConv hf hfb ht x).fderiv
    rw [hfderiv]
    exact contDiff_heatConvD1 hf hfb ht

/-! ### The Laplacian of the convolution -/

private lemma heatKernelD2_apply {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (w v u : E) :
    heatKernelD2 d t w v u =
      (heatKernel d t w / t ^ 2) * (inner ℝ w v * inner ℝ w u) -
        (heatKernel d t w / t) * inner ℝ v u := by
  unfold heatKernelD2
  simp [ContinuousLinearMap.smulRight_apply, innerSLCLM_apply, innerSL_apply_apply]
  ring

private lemma sum_heatKernelD2_basisFun {d : ℕ} {t : ℝ} (ht : 0 < t)
    (w : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, heatKernelD2 d t w (EuclideanSpace.basisFun (Fin d) ℝ i)
      (EuclideanSpace.basisFun (Fin d) ℝ i) = 2 * heatKernelTimeDeriv d t w := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have horth : ∀ i j : Fin d, inner ℝ (b i) (b j) = if i = j then 1 else 0 := by
    intro i j
    simpa [b] using orthonormal_iff_ite.mp b.orthonormal i j
  have hsum_inner : ∑ i : Fin d, inner ℝ w (b i) ^ 2 = ‖w‖ ^ 2 :=
    OrthonormalBasis.sum_sq_inner_left b w
  have hsum_one : ∑ i : Fin d, inner ℝ (b i) (b i) = (d : ℝ) := by
    have h1 : ∀ i : Fin d, inner ℝ (b i) (b i) = (1 : ℝ) := fun i => by simp
    rw [Finset.sum_congr rfl (fun i _ => h1 i)]
    simp
  calc ∑ i : Fin d, heatKernelD2 d t w (b i) (b i)
      = ∑ i : Fin d, ((heatKernel d t w / t ^ 2) *
            (inner ℝ w (b i) * inner ℝ w (b i)) -
          (heatKernel d t w / t) * inner ℝ (b i) (b i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [heatKernelD2_apply]
    _ = (heatKernel d t w / t ^ 2) * (∑ i : Fin d, inner ℝ w (b i) ^ 2) -
          (heatKernel d t w / t) * (∑ i : Fin d, inner ℝ (b i) (b i)) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hsq : (∑ i : Fin d, inner ℝ w (b i) * inner ℝ w (b i)) =
            ∑ i : Fin d, inner ℝ w (b i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [hsq]
    _ = (heatKernel d t w / t ^ 2) * ‖w‖ ^ 2 -
          (heatKernel d t w / t) * (d : ℝ) := by rw [hsum_inner, hsum_one]
    _ = 2 * heatKernelTimeDeriv d t w := by
        unfold heatKernelTimeDeriv
        field_simp [ht.ne']

private lemma heatConvD2_apply_integral {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) (hfb : ∃ C, ∀ x, |f x| ≤ C)
    {t : ℝ} (ht : 0 < t) (x : E) (v u : E) :
    heatConvD2 d f t x v u = ∫ z, f z * heatKernelD2 d t (z - x) v u ∂volume := by
  have hD2_int : Integrable (fun z : E => f z • heatKernelD2 d t (z - x)) volume :=
    isGaussDominated_heatKernelD2.integrable hf hfb ht x
  have hstep1 : (∫ z : E, f z • heatKernelD2 d t (z - x) ∂volume) v =
      ∫ z : E, (f z • heatKernelD2 d t (z - x)) v ∂volume :=
    ContinuousLinearMap.integral_apply hD2_int v
  have hv_int : Integrable (fun z : E => (f z • heatKernelD2 d t (z - x)) v) volume :=
    hD2_int.apply_continuousLinearMap v
  unfold heatConvD2
  rw [hstep1, ContinuousLinearMap.integral_apply hv_int u]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp [smul_eq_mul]

private lemma heatConvTimeDeriv_eq_half_laplacian {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (hfb : ∃ C, ∀ x, |f x| ≤ C)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    heatConvTimeDeriv d f t x = 1 / 2 * Δ (heatConv d f t) x := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hlap : Δ (heatConv d f t) x =
      ∑ i : Fin d, iteratedFDeriv ℝ 2 (heatConv d f t) x ![b i, b i] := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (heatConv d f t) b]
  have hfderiv1 : fderiv ℝ (heatConv d f t) = heatConvD1 d f t :=
    funext fun y => (hasFDerivAt_heatConv hf hfb ht y).fderiv
  have hfderiv2 : fderiv ℝ (fderiv ℝ (heatConv d f t)) x = heatConvD2 d f t x := by
    rw [hfderiv1]
    exact (hasFDerivAt_heatConvD1 hf hfb ht x).fderiv
  have hiter : ∀ i : Fin d, iteratedFDeriv ℝ 2 (heatConv d f t) x ![b i, b i] =
      heatConvD2 d f t x (b i) (b i) := by
    intro i
    rw [iteratedFDeriv_two_apply, hfderiv2]
    simp [b]
  have h_int_i : ∀ i : Fin d, Integrable
      (fun z : EuclideanSpace ℝ (Fin d) => f z * heatKernelD2 d t (z - x) (b i) (b i)) volume := by
    intro i
    have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) => (f z • heatKernelD2 d t (z - x)) (b i)) volume :=
      (isGaussDominated_heatKernelD2.integrable hf hfb ht x).apply_continuousLinearMap (b i)
    have h2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
        (fun z : EuclideanSpace ℝ (Fin d) => (f z • heatKernelD2 d t (z - x)) (b i)) z (b i)) volume :=
      h1.apply_continuousLinearMap (b i)
    simpa [smul_apply, smul_eq_mul] using h2
  have hsum_int : ∑ i : Fin d, heatConvD2 d f t x (b i) (b i) =
      ∫ z : EuclideanSpace ℝ (Fin d), f z * (∑ i : Fin d, heatKernelD2 d t (z - x) (b i) (b i)) ∂volume := by
    calc ∑ i : Fin d, heatConvD2 d f t x (b i) (b i)
        = ∑ i : Fin d, ∫ z : EuclideanSpace ℝ (Fin d), f z * heatKernelD2 d t (z - x) (b i) (b i) ∂volume := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [heatConvD2_apply_integral hf hfb ht x (b i) (b i)]
      _ = ∫ z : EuclideanSpace ℝ (Fin d), ∑ i : Fin d, f z * heatKernelD2 d t (z - x) (b i) (b i) ∂volume := by
            rw [integral_finsetSum _ (fun i _ => h_int_i i)]
      _ = ∫ z : EuclideanSpace ℝ (Fin d), f z * (∑ i : Fin d, heatKernelD2 d t (z - x) (b i) (b i)) ∂volume := by
            congr 1
            funext z
            rw [Finset.mul_sum]
  have hΔ_eq : Δ (heatConv d f t) x = 2 * heatConvTimeDeriv d f t x := by
    rw [hlap]
    simp_rw [hiter]
    rw [hsum_int]
    have hsum_kernel : (fun z : EuclideanSpace ℝ (Fin d) =>
        f z * (∑ i : Fin d, heatKernelD2 d t (z - x) (b i) (b i))) =
        fun z => f z * (2 * heatKernelTimeDeriv d t (z - x)) := by
      funext z
      rw [sum_heatKernelD2_basisFun ht (z - x)]
    rw [hsum_kernel]
    have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) => f z * heatKernelTimeDeriv d t (z - x)) volume :=
      isGaussDominated_heatKernelTimeDeriv.integrable hf hfb ht x
    calc ∫ z : EuclideanSpace ℝ (Fin d), f z * (2 * heatKernelTimeDeriv d t (z - x)) ∂volume
        = 2 * ∫ z : EuclideanSpace ℝ (Fin d), f z * heatKernelTimeDeriv d t (z - x) ∂volume := by
            rw [← integral_const_mul]
            congr 1
            funext z
            ring
      _ = 2 * heatConvTimeDeriv d f t x := by rw [heatConvTimeDeriv]
  rw [hΔ_eq]
  ring

/-! ### The Brownian heat semigroup -/

private lemma hasDerivAt_integral_brownian {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ => ∫ ω, f (ω.1 s.toNNReal) ∂Q x)
      (heatConvTimeDeriv d f t x) t := by
  refine (hasDerivAt_heatConv hf hfb ht x).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
  exact integral_brownian_eq_heatConv hQ hf hs x

private lemma contDiffOneTwoOn_heatConv {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) (hfb : ∃ C, ∀ x, |f x| ≤ C) :
    ContDiffOneTwoOn (heatConv d f) (Set.Ioi 0) := by
  refine ⟨?_, fun t ht => contDiff_heatConv hf hfb ht, ?_, ?_, ?_⟩
  · intro x t ht
    exact (hasDerivAt_heatConv hf hfb ht x).differentiableAt.differentiableWithinAt
  · refine (continuousOn_heatConvTimeDeriv (d := d) hf hfb).congr fun p hp => ?_
    rw [derivWithin_of_isOpen isOpen_Ioi hp.1]
    exact (hasDerivAt_heatConv hf hfb hp.1 p.2).deriv
  · refine (continuousOn_heatConvD1 (d := d) hf hfb).congr fun p hp => ?_
    exact (hasFDerivAt_heatConv hf hfb hp.1 p.2).fderiv
  · let e1 : (E →L[ℝ] ℝ) →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) ℝ :=
      (continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let e2 : (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) ℝ) ≃ₗᵢ[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E) ℝ).symm
    let L := ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ)
      (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) ℝ) e1
    have hcont : ContinuousOn
        (fun p : ℝ × E => e2 (L (heatConvD2 d f p.1 p.2)))
        (Set.Ioi 0 ×ˢ Set.univ) :=
      e2.continuous.comp_continuousOn
        (L.continuous.comp_continuousOn (continuousOn_heatConvD2 (d := d) hf hfb))
    refine hcont.congr fun p hp => ?_
    have hfderiv1 : fderiv ℝ (heatConv d f p.1) = heatConvD1 d f p.1 :=
      funext fun y => (hasFDerivAt_heatConv hf hfb hp.1 y).fderiv
    have hfderiv2 : fderiv ℝ (fderiv ℝ (heatConv d f p.1)) p.2 = heatConvD2 d f p.1 p.2 := by
      rw [hfderiv1]
      exact (hasFDerivAt_heatConvD1 hf hfb hp.1 p.2).fderiv
    ext m
    rw [iteratedFDeriv_two_apply, hfderiv2]
    simp [e1, e2, L, ContinuousLinearMap.compL_apply,
      continuousMultilinearCurryLeftEquiv_symm_apply,
      continuousMultilinearCurryFin1_symm_apply, Fin.tail]

private lemma continuous_integral_brownian_translate {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      ∫ ω, f (p.2 + ω.1 p.1.toNNReal) ∂Q 0) := by
  obtain ⟨C, hCpos, hC⟩ := exists_pos_abs_bound hfb
  have : IsProbabilityMeasure (Q 0) :=
    (hQ 0).iIndepFun.isProbabilityMeasure
  refine continuous_of_dominated (μ := Q 0) (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · intro p
    exact (hf.measurable.comp ((measurable_const_add p.2).comp
      (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval p.1.toNNReal))).aestronglyMeasurable
  · intro p
    exact Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC (p.2 + ω.1 p.1.toNNReal)
  · exact Eventually.of_forall fun ω => hf.comp
      (continuous_snd.add (ω.2.comp (continuous_real_toNNReal.comp continuous_fst)))

private lemma integral_brownian_eq_translate {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, f (ω.1 t) ∂Q x = ∫ ω, f (x + ω.1 t) ∂Q 0 := by
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  rw [hT.eq_map_translatePath 0 x]
  rw [integral_map (μ := Q 0) (φ := Kallenberg.Internal.LocalTime.translatePath (x - 0))
    (f := fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) => f (ω.1 t))
    (Kallenberg.Internal.LocalTime.measurable_translatePath (x - 0)).aemeasurable
    (hf.measurable.comp (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval t)).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp [Kallenberg.Internal.LocalTime.translatePath]

/-- [kallenberg2021], after the proof of Theorem 34.1: the Brownian heat semigroup applied to
bounded continuous data is of class `C^{1,2}` at positive times, solves the heat equation there, and
extends continuously to time zero with the prescribed initial value. -/
theorem contDiffOneTwoOn_integral_brownian_and_hasDerivAt {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) :
    ContDiffOneTwoOn (fun t x ↦ ∫ ω, f (ω.1 t.toNNReal) ∂Q x) (Set.Ioi 0) ∧
      (∀ t : ℝ, 0 < t → ∀ x, HasDerivAt (fun s : ℝ ↦ ∫ ω, f (ω.1 s.toNNReal) ∂Q x)
        (1 / 2 * (Δ fun y ↦ ∫ ω, f (ω.1 t.toNNReal) ∂Q y) x) t) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∫ ω, f (ω.1 p.1.toNNReal) ∂Q p.2) (Set.Ici 0 ×ˢ Set.univ) ∧
      ∀ x, ∫ ω, f (ω.1 0) ∂Q x = f x := by
  let u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x => ∫ ω, f (ω.1 t.toNNReal) ∂Q x
  have hu : ∀ t : ℝ, 0 < t → u t = heatConv d f t := by
    intro t ht
    funext x
    exact integral_brownian_eq_heatConv hQ hf ht x
  have hderiv : ∀ t : ℝ, 0 < t → ∀ x,
      HasDerivAt (fun s => u s x) (heatConvTimeDeriv d f t x) t := by
    intro t ht x
    exact hasDerivAt_integral_brownian hQ hf hfb ht x
  have hc := contDiffOneTwoOn_heatConv (d := d) hf hfb
  have hclass : ContDiffOneTwoOn u (Set.Ioi 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x t ht
      exact (hderiv t ht x).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [hu t ht]
      exact contDiff_heatConv hf hfb ht
    · refine hc.continuousOn_derivWithin.congr fun p hp => ?_
      change derivWithin (fun t => u t p.2) (Set.Ioi 0) p.1 =
        derivWithin (fun t => heatConv d f t p.2) (Set.Ioi 0) p.1
      rw [derivWithin_of_isOpen isOpen_Ioi hp.1, derivWithin_of_isOpen isOpen_Ioi hp.1]
      exact (hderiv p.1 hp.1 p.2).deriv.trans
        (hasDerivAt_heatConv hf hfb hp.1 p.2).deriv.symm
    · exact hc.continuousOn_fderiv.congr fun p hp => by rw [hu p.1 hp.1]
    · exact hc.continuousOn_iteratedFDeriv.congr fun p hp => by rw [hu p.1 hp.1]
  refine ⟨hclass, ?_, ?_, ?_⟩
  · intro t ht x
    have h := hderiv t ht x
    rw [heatConvTimeDeriv_eq_half_laplacian hf hfb ht x] at h
    change HasDerivAt (fun s => u s x) (1 / 2 * Δ (u t) x) t
    rw [hu t ht]
    exact h
  · have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) => ∫ ω, f (ω.1 p.1.toNNReal) ∂Q p.2) =
        (fun p => ∫ ω, f (p.2 + ω.1 p.1.toNNReal) ∂Q 0) := by
      funext p
      exact integral_brownian_eq_translate hQ hf p.1.toNNReal p.2
    rw [heq]
    exact (continuous_integral_brownian_translate hQ hf hfb).continuousOn
  · intro x
    have : IsProbabilityMeasure (Q x) :=
      (hQ x).iIndepFun.isProbabilityMeasure
    calc ∫ ω, f (ω.1 0) ∂Q x = ∫ _ω, f x ∂Q x := by
          refine integral_congr_ae ?_
          filter_upwards [(Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero x] with ω hω
          rw [hω]
      _ = f x := by simp

end Kallenberg.Internal.PotentialTheory
