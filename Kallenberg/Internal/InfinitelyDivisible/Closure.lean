/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.InfinitelyDivisible.Exponents
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Auxiliary results ([kallenberg2021], 7.7 (i), (ii))

Lemmas for the proofs of the statements of `Kallenberg.InfinitelyDivisible.LevyKhinchin`. -/

set_option linter.style.longFile 0

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex Kallenberg
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Kallenberg.Internal.InfinitelyDivisible

variable {d : ℕ}

/-! ### Basic properties of `levyExponent` -/

/-- The `enorm` agrees with `ENNReal.ofReal` of the norm. -/
private lemma enorm_eq_ofReal_norm {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ‖x‖ₑ = ENNReal.ofReal ‖x‖ := by
  rw [enorm_eq_nnnorm]
  simp only [ENNReal.ofReal]
  congr 1
  exact NNReal.coe_inj.mp (by simp)

/-- The integrand of the Lévy–Khinchin exponent of `[kallenberg2021]`, Corollary 7.6(i). -/
private noncomputable def levyIntegrand (d : ℕ) (u x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  cexp (⟪u, x⟫ * I) - 1 - {x | ‖x‖ ≤ 1}.indicator (fun x ↦ (⟪u, x⟫ : ℂ) * I) x

/-- Pointwise bound for the Lévy–Khinchin integrand by a multiple of `‖x‖² ∧ 1`. -/
private lemma norm_levyIntegrand_le (d : ℕ) (u x : EuclideanSpace ℝ (Fin d)) :
    ‖levyIntegrand d u x‖ ≤ 4 * (1 + ‖u‖ ^ 2) * min (‖x‖ ^ 2) 1 := by
  unfold levyIntegrand
  have hinner : |⟪u, x⟫| ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
  have hC : 0 ≤ 1 + ‖u‖ ^ 2 := by positivity
  have hx2 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  have key : ∀ θ : ℝ, ‖cexp (θ * I) - 1‖ ≤ 2 := by
    intro θ
    calc
      ‖cexp (θ * I) - 1‖ ≤ ‖cexp (θ * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num
  by_cases hx : ‖x‖ ≤ 1
  · rw [Set.indicator_of_mem (show x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1} from hx)]
    have hmin : min (‖x‖ ^ 2) 1 = ‖x‖ ^ 2 := min_eq_left (pow_le_one₀ (norm_nonneg x) hx)
    rw [hmin]
    by_cases hu : ‖u‖ * ‖x‖ ≤ 1
    · have h1 : ‖((⟪u, x⟫ : ℝ) : ℂ) * I‖ ≤ 1 := by
        have hnorm : ‖((⟪u, x⟫ : ℝ) : ℂ) * I‖ = |⟪u, x⟫| := by
          simp [Complex.norm_I]
        rw [hnorm]
        exact hinner.trans hu
      have hmain := Complex.norm_exp_sub_one_sub_id_le h1
      have hnorm : ‖((⟪u, x⟫ : ℝ) : ℂ) * I‖ = |⟪u, x⟫| := by
        simp [Complex.norm_I]
      rw [hnorm] at hmain
      have hsq : |⟪u, x⟫| ^ 2 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg ⟪u, x⟫) hinner 2
        simpa [mul_pow] using this
      have hle : ‖u‖ ^ 2 * ‖x‖ ^ 2 ≤ 4 * (1 + ‖u‖ ^ 2) * ‖x‖ ^ 2 := by
        have h1' : ‖u‖ ^ 2 ≤ 4 * (1 + ‖u‖ ^ 2) := by nlinarith [sq_nonneg ‖u‖]
        have := mul_le_mul_of_nonneg_right h1' hx2
        linarith
      exact hmain.trans (hsq.trans hle)
    · have hu' : 1 < ‖u‖ * ‖x‖ := not_le.mp hu
      have hsum : ‖cexp (⟪u, x⟫ * I) - 1 - ((⟪u, x⟫ : ℝ) : ℂ) * I‖ ≤
          3 * ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
        have hnorm : ‖((⟪u, x⟫ : ℝ) : ℂ) * I‖ = |⟪u, x⟫| := by
          simp [Complex.norm_I]
        have ht : ‖u‖ * ‖x‖ ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
          have h0 : 0 ≤ ‖u‖ * ‖x‖ := mul_nonneg (norm_nonneg u) (norm_nonneg x)
          nlinarith [sq_nonneg (‖u‖ * ‖x‖ - 1)]
        have h2' : 2 ≤ 2 * (‖u‖ ^ 2 * ‖x‖ ^ 2) := by
          have h0 : 0 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
          nlinarith
        calc
          ‖cexp (⟪u, x⟫ * I) - 1 - ((⟪u, x⟫ : ℝ) : ℂ) * I‖
              ≤ ‖cexp (⟪u, x⟫ * I) - 1‖ + ‖((⟪u, x⟫ : ℝ) : ℂ) * I‖ := norm_sub_le _ _
          _ ≤ 2 + ‖u‖ * ‖x‖ := by rw [hnorm]; gcongr; exact key _
          _ ≤ 2 * (‖u‖ ^ 2 * ‖x‖ ^ 2) + ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
            have h0 : 0 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
            nlinarith
          _ = 3 * ‖u‖ ^ 2 * ‖x‖ ^ 2 := by ring
      have hle : 3 * ‖u‖ ^ 2 * ‖x‖ ^ 2 ≤ 4 * (1 + ‖u‖ ^ 2) * ‖x‖ ^ 2 := by
        have h1' : 3 * ‖u‖ ^ 2 ≤ 4 * (1 + ‖u‖ ^ 2) := by nlinarith [sq_nonneg ‖u‖]
        have := mul_le_mul_of_nonneg_right h1' hx2
        linarith
      exact hsum.trans hle
  · have hx' : 1 < ‖x‖ := not_le.mp hx
    rw [Set.indicator_of_notMem (show x ∉ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1} from
      not_le.mpr hx')]
    have hx2' : (1 : ℝ) ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have hmin : min (‖x‖ ^ 2) 1 = 1 := min_eq_right hx2'
    rw [hmin]
    simp only [sub_zero]
    have h2 := key ⟪u, x⟫
    calc
      ‖cexp (⟪u, x⟫ * I) - 1‖ ≤ 2 := h2
      _ ≤ 4 * (1 + ‖u‖ ^ 2) * 1 := by nlinarith [sq_nonneg ‖u‖]

/-- The Lévy measure of a characteristic triple integrates `‖x‖² ∧ 1`. -/
private lemma integrable_min_norm_sq_levy (T : LevyTriple d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ min (‖x‖ ^ 2) 1) T.levy := by
  have hlin : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂T.levy < ∞ := by
    refine lt_of_le_of_lt ?_ T.isLevyMeasure.lintegral_lt_top
    refine lintegral_mono fun x ↦ ?_
    have h1 : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
      rw [enorm_eq_ofReal_norm, ENNReal.ofReal_pow (norm_nonneg x)]
    have h2 : ENNReal.ofReal (min (‖x‖ ^ 2) 1) =
        min (ENNReal.ofReal (‖x‖ ^ 2)) 1 := by
      rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
    rw [h2, h1]
  refine ⟨?_, ?_⟩
  · exact (Continuous.min (by fun_prop) continuous_const).aestronglyMeasurable
  · have hnorm : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖min (‖x‖ ^ 2) 1‖ₑ = ENNReal.ofReal (min (‖x‖ ^ 2) 1) := by
      intro x
      rw [enorm_eq_ofReal_norm]
      have h := le_min (sq_nonneg ‖x‖) zero_le_one
      simp only [Real.norm_eq_abs, abs_of_nonneg h]
    rw [hasFiniteIntegral_iff_enorm]
    simp_rw [hnorm]
    exact hlin

/-- Integrability of the Lévy–Khinchin integrand against the Lévy measure. -/
private lemma integrable_levyIntegrand (T : LevyTriple d) (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (levyIntegrand d u) T.levy := by
  have hbase := integrable_min_norm_sq_levy T
  have hmeas : AEStronglyMeasurable (levyIntegrand d u) T.levy := by
    have hcexp : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin d) ↦ cexp (⟪u, x⟫ * I)) T.levy := by fun_prop
    have hind : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        {x | ‖x‖ ≤ 1}.indicator (fun x ↦ (⟪u, x⟫ : ℂ) * I) x) T.levy := by
      refine AEStronglyMeasurable.indicator ?_ (measurableSet_le (by fun_prop) measurable_const)
      fun_prop
    unfold levyIntegrand
    exact (hcexp.sub aestronglyMeasurable_const).sub hind
  refine Integrable.mono' (hbase.const_mul (4 * (1 + ‖u‖ ^ 2))) hmeas (ae_of_all _ fun x ↦ ?_)
  simpa [mul_comm, mul_left_comm, mul_assoc] using norm_levyIntegrand_le d u x

/-- The real part of the Lévy–Khinchin exponent. -/
private lemma re_levyExponent (T : LevyTriple d) (u : EuclideanSpace ℝ (Fin d)) :
    (levyExponent T u).re =
      -((∑ i, ∑ j, u i * T.cov i j * u j : ℝ) / 2 +
        ∫ x, (1 - Real.cos (⟪u, x⟫)) ∂T.levy) := by
  have hrew : levyExponent T u = (⟪u, T.drift⟫ : ℂ) * I -
      (∑ i, ∑ j, u i * T.cov i j * u j : ℝ) / 2 +
      ∫ x, levyIntegrand d u x ∂T.levy := rfl
  rw [hrew]
  have hint := integrable_levyIntegrand T u
  have hre : ∀ x : EuclideanSpace ℝ (Fin d),
      (levyIntegrand d u x).re = Real.cos (⟪u, x⟫) - 1 := by
    intro x
    unfold levyIntegrand
    by_cases hx : ‖x‖ ≤ 1
    · rw [Set.indicator_of_mem (show x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1} from hx)]
      simp [Complex.exp_ofReal_mul_I_re]
    · rw [Set.indicator_of_notMem (show x ∉ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1} from hx)]
      simp [Complex.exp_ofReal_mul_I_re]
  have hre_int : (∫ x, levyIntegrand d u x ∂T.levy).re =
      ∫ x, (Real.cos (⟪u, x⟫) - 1) ∂T.levy := by
    have hh := integral_re hint
    rw [← RCLike.re_to_complex, ← hh]
    congr with x
    exact hre x
  have hneg : (∫ x, (Real.cos (⟪u, x⟫) - 1) ∂T.levy) =
      -∫ x, (1 - Real.cos (⟪u, x⟫)) ∂T.levy := by
    rw [← integral_neg]
    congr with x
    ring
  rw [Complex.add_re, Complex.sub_re, hre_int, hneg]
  have hmul : (((⟪u, T.drift⟫ : ℂ) * I).re) = 0 := by simp
  have hdiv : ((((∑ i, ∑ j, u i * T.cov i j * u j : ℝ) : ℂ) / 2).re) =
      (∑ i, ∑ j, u i * T.cov i j * u j : ℝ) / 2 := by simp
  rw [hmul, hdiv]
  ring

/-- The characteristic function attached to a characteristic triple has modulus
`exp (-(1/2) Q)`, where `Q` is the quadratic part of the negative real part of the exponent. -/
private lemma norm_cexp_levyExponent (T : LevyTriple d) (u : EuclideanSpace ℝ (Fin d)) :
    ‖cexp (levyExponent T u)‖ =
      Real.exp (-((∑ i, ∑ j, u i * T.cov i j * u j : ℝ) / 2 +
        ∫ x, (1 - Real.cos (⟪u, x⟫)) ∂T.levy)) := by
  rw [Complex.norm_exp, re_levyExponent]

/-- The Lévy–Khinchin exponent vanishes at the origin. -/
private lemma levyExponent_zero (T : LevyTriple d) :
    levyExponent T (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  unfold levyExponent
  have hdrift : (⟪(0 : EuclideanSpace ℝ (Fin d)), T.drift⟫ : ℝ) = 0 := by simp
  have hquad : (∑ i, ∑ j,
      (0 : EuclideanSpace ℝ (Fin d)) i * T.cov i j *
        (0 : EuclideanSpace ℝ (Fin d)) j : ℝ) = 0 := by simp
  have hint : ∫ x, (cexp (⟪(0 : EuclideanSpace ℝ (Fin d)), x⟫ * I) - 1 -
      {x | ‖x‖ ≤ 1}.indicator (fun x ↦ (⟪(0 : EuclideanSpace ℝ (Fin d)), x⟫ : ℂ) * I) x)
      ∂T.levy = 0 := by
    have h0 : (fun x : EuclideanSpace ℝ (Fin d) ↦ cexp (⟪(0 : EuclideanSpace ℝ (Fin d)), x⟫ * I) - 1 -
        {x | ‖x‖ ≤ 1}.indicator (fun x ↦ (⟪(0 : EuclideanSpace ℝ (Fin d)), x⟫ : ℂ) * I) x) = 0 := by
      funext x
      simp
    rw [h0]
    simp
  rw [hdrift, hquad, hint]
  simp

/-! ### The negative real part of the exponent and uniform estimates -/

/-- The nonnegative real function `Q_T(u) = -2 Re(levyExponent T u)`. -/
private noncomputable def levyQuadratic (T : LevyTriple d) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i, ∑ j, u i * T.cov i j * u j) + 2 * ∫ x, (1 - Real.cos (⟪u, x⟫)) ∂T.levy

/-- The real part of the exponent is `-Q_T(u)/2`. -/
private lemma re_levyExponent_eq_quadratic (T : LevyTriple d) (u : EuclideanSpace ℝ (Fin d)) :
    (levyExponent T u).re = -(levyQuadratic T u / 2) := by
  rw [re_levyExponent]
  unfold levyQuadratic
  ring

/-- `Q_T` is nonnegative. -/
private lemma levyQuadratic_nonneg (T : LevyTriple d) (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ levyQuadratic T u := by
  unfold levyQuadratic
  have hquad : 0 ≤ ∑ i, ∑ j, u i * T.cov i j * u j := by
    have h := T.posSemidef.dotProduct_mulVec_nonneg (fun i => u i)
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using h
  have hint : 0 ≤ ∫ x, (1 - Real.cos (⟪u, x⟫)) ∂T.levy := by
    refine integral_nonneg fun x => ?_
    exact sub_nonneg.mpr (Real.cos_le_one _)
  linarith

/-- The modulus of the characteristic exponential is `exp (-Q_T(u)/2)`. -/
private lemma norm_cexp_levyExponent_eq (T : LevyTriple d) (u : EuclideanSpace ℝ (Fin d)) :
    ‖cexp (levyExponent T u)‖ = Real.exp (-(levyQuadratic T u / 2)) := by
  rw [Complex.norm_exp, re_levyExponent_eq_quadratic]

/-- The exponent is continuous in `u`. -/
private lemma continuous_levyExponent_local (T : LevyTriple d) :
    Continuous (levyExponent T) := by
  have hrew : levyExponent T = fun u =>
      (⟪u, T.drift⟫ : ℂ) * I - (∑ i, ∑ j, u i * T.cov i j * u j : ℝ) / 2 +
        ∫ x, levyIntegrand d u x ∂T.levy := by
    funext u
    rfl
  rw [hrew]
  have hfirst : Continuous fun u : EuclideanSpace ℝ (Fin d) =>
      (⟪u, T.drift⟫ : ℂ) * I - (∑ i, ∑ j, u i * T.cov i j * u j : ℝ) / 2 := by
    fun_prop
  refine Continuous.add hfirst ?_
  rw [continuous_iff_continuousAt]
  intro u₀
  let R : ℝ := ‖u₀‖ + 1
  have hRpos : 0 < R := by positivity
  have hcont : ContinuousOn (fun u : EuclideanSpace ℝ (Fin d) =>
      ∫ x, levyIntegrand d u x ∂T.levy) (Metric.ball 0 R) := by
    refine continuousOn_of_dominated
      (bound := fun x : EuclideanSpace ℝ (Fin d) =>
        4 * (1 + R ^ 2) * min (‖x‖ ^ 2) 1) ?_ ?_ ?_ ?_
    · intro u _
      exact (integrable_levyIntegrand T u).aestronglyMeasurable
    · intro u hu
      refine Filter.Eventually.of_forall fun x => ?_
      have huR : ‖u‖ ≤ R := by
        have := Metric.mem_ball.mp hu
        rw [dist_zero_right] at this
        linarith
      have hbase := norm_levyIntegrand_le d u x
      have hmono : 4 * (1 + ‖u‖ ^ 2) * min (‖x‖ ^ 2) 1 ≤
          4 * (1 + R ^ 2) * min (‖x‖ ^ 2) 1 := by
        have hmin : 0 ≤ min (‖x‖ ^ 2) 1 := le_min (sq_nonneg _) zero_le_one
        have hsq : ‖u‖ ^ 2 ≤ R ^ 2 := by
          nlinarith [norm_nonneg u, norm_nonneg u₀]
        have hcoef : 4 * (1 + ‖u‖ ^ 2) ≤ 4 * (1 + R ^ 2) := by nlinarith
        exact mul_le_mul_of_nonneg_right hcoef hmin
      exact hbase.trans hmono
    · exact (integrable_min_norm_sq_levy T).const_mul (4 * (1 + R ^ 2))
    · refine Filter.Eventually.of_forall fun x => ?_
      have h1 : Continuous fun u : EuclideanSpace ℝ (Fin d) => cexp (⟪u, x⟫ * I) := by fun_prop
      have h2 : Continuous fun u : EuclideanSpace ℝ (Fin d) =>
          {x | ‖x‖ ≤ 1}.indicator (fun x ↦ (⟪u, x⟫ : ℂ) * I) x := by
        by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}
        · simp only [Set.indicator_of_mem hx]
          fun_prop
        · simp only [Set.indicator_of_notMem hx]
          fun_prop
      exact ((h1.sub continuous_const).sub h2).continuousOn
  have hu₀ball : u₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  exact hcont.continuousAt (Metric.isOpen_ball.mem_nhds hu₀ball)

/-! ### Cube averaging -/

private lemma integral_Icc_cexp_mul (a c : ℝ) (ha : 0 < a) :
    ∫ t in Set.Icc (-a) a, cexp (t * c * I) ∂volume = ((2 * a * Real.sinc (a * c) : ℝ) : ℂ) := by
  have h_int : IntegrableOn (fun t : ℝ => cexp (t * c * I)) (Set.Icc (-a) a) volume := by
    apply Integrable.of_bound (by fun_prop) 1
    refine Filter.Eventually.of_forall fun t => ?_
    have h : ‖cexp (((t * c : ℝ) : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I (t * c)
    rw [show (t : ℂ) * (c : ℂ) * I = ((t * c : ℝ) : ℂ) * I by push_cast; ring, h]
  have hre : (∫ t in Set.Icc (-a) a, cexp (t * c * I) ∂volume).re =
      ∫ t in Set.Icc (-a) a, Real.cos (t * c) ∂volume := by
    have hh := integral_re h_int
    rw [← RCLike.re_to_complex, ← hh]
    simp only [RCLike.re_to_complex]
    congr with t
    rw [show (t : ℂ) * (c : ℂ) * I = ((t * c : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have him : (∫ t in Set.Icc (-a) a, cexp (t * c * I) ∂volume).im =
      ∫ t in Set.Icc (-a) a, Real.sin (t * c) ∂volume := by
    have hh := integral_im h_int
    rw [← RCLike.im_to_complex, ← hh]
    simp only [RCLike.im_to_complex]
    congr with t
    rw [show (t : ℂ) * (c : ℂ) * I = ((t * c : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
  have hsin0 : ∫ t in Set.Icc (-a) a, Real.sin (t * c) ∂volume = 0 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    by_cases hc : c = 0
    · subst hc; simp
    · rw [intervalIntegral.integral_comp_mul_right (f := Real.sin) hc]
      rw [integral_sin]
      simp [Real.cos_neg]
  have hcos : ∫ t in Set.Icc (-a) a, Real.cos (t * c) ∂volume = 2 * a * Real.sinc (a * c) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    by_cases hc : c = 0
    · subst hc; simp [Real.sinc_zero]; ring
    · rw [intervalIntegral.integral_comp_mul_right (f := Real.cos) hc]
      rw [integral_cos]
      simp only [smul_eq_mul, Real.sinc_of_ne_zero (mul_ne_zero ha.ne' hc)]
      field_simp [hc]
      rw [Real.sin_neg]
      ring
  apply Complex.ext
  · rw [hre, hcos]; simp
  · rw [him, hsin0]; simp

private lemma integral_cube_cos {d : ℕ} (a : ℝ) (ha : 0 < a) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ u in {u : EuclideanSpace ℝ (Fin d) | ∀ i, |u i| ≤ a}, Real.cos (⟪u, x⟫) ∂volume
      = (2 * a) ^ d * ∏ i, Real.sinc (a * x i) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {u | ∀ i, |u i| ≤ a}
  let box : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-a) a)
  have hSmeas : MeasurableSet S := by
    have h : S = ⋂ i : Fin d, {u : EuclideanSpace ℝ (Fin d) | |u i| ≤ a} := by
      ext u; simp [S]
    rw [h]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' S = box := by
    ext v
    simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, box, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Icc]
    constructor
    · intro h i
      exact abs_le.mp (by simpa using h i)
    · intro h i
      exact abs_le.mpr (by simpa using h i)
  rw [← integral_indicator hSmeas]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have hcomp : (fun v : Fin d → ℝ =>
      S.indicator (fun u : EuclideanSpace ℝ (Fin d) => Real.cos (⟪u, x⟫))
        ((WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) v))
      = box.indicator (fun v : Fin d → ℝ => Real.cos (∑ i, v i * x i)) := by
    funext v
    by_cases hv : v ∈ box
    · have hv' : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) v ∈ S := by
        have : v ∈ (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' S := by rwa [hpre]
        exact this
      simp only [Set.indicator_of_mem hv', Set.indicator_of_mem hv]
      congr 1
      rw [PiLp.inner_apply]
      simp [RCLike.inner_apply, mul_comm]
    · have hv' : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) v ∉ S := by
        have : v ∉ (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' S := by rwa [hpre]
        exact this
      simp only [Set.indicator_of_notMem hv', Set.indicator_of_notMem hv]
  rw [hcomp]
  have hboxmeas : MeasurableSet box := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  rw [integral_indicator hboxmeas]
  have hres : volume.restrict box = Measure.pi (fun _ : Fin d => volume.restrict (Set.Icc (-a) a)) := by
    rw [MeasureTheory.volume_pi]
    exact Measure.restrict_pi_pi (μ := fun _ : Fin d => (volume : Measure ℝ)) _
  rw [hres]
  have hre : (fun v : Fin d → ℝ => Real.cos (∑ i, v i * x i))
      = fun v : Fin d → ℝ => (cexp (Complex.I * (∑ i, v i * x i))).re := by
    funext v
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  rw [hre]
  have hint : Integrable (fun v : Fin d → ℝ => cexp (Complex.I * (∑ i, v i * x i)))
      (Measure.pi (fun _ : Fin d => volume.restrict (Set.Icc (-a) a))) := by
    have hcont : Continuous (fun v : Fin d → ℝ => cexp (Complex.I * (∑ i, v i * x i))) := by fun_prop
    apply Integrable.of_bound
    · exact hcont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun v => ?_
      rw [Complex.norm_exp]
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, sub_zero]
      exact Real.exp_le_one_iff.mpr (by simp)
  have hh := integral_re hint
  have hfun : (fun v : Fin d → ℝ => (cexp (Complex.I * (∑ i, v i * x i))).re) =
      fun v : Fin d → ℝ => RCLike.re (cexp (Complex.I * (∑ i, v i * x i))) := by
    funext v
    exact RCLike.re_to_complex.symm
  rw [hfun, hh, RCLike.re_to_complex]
  have hprod : (fun v : Fin d → ℝ => cexp (Complex.I * (∑ i, v i * x i)))
      = fun v : Fin d → ℝ => ∏ i : Fin d, cexp (Complex.I * ((v i * x i : ℝ) : ℂ)) := by
    funext v
    rw [show ((∑ i : Fin d, v i * x i : ℝ) : ℂ) = ∑ i : Fin d, ((v i * x i : ℝ) : ℂ) by
      push_cast; rfl]
    rw [Finset.mul_sum, Complex.exp_sum]
  rw [hprod]
  have hsig : ∀ _ : Fin d, SigmaFinite (volume.restrict (Set.Icc (-a) a)) := fun _ => inferInstance
  rw [integral_fintype_prod_eq_prod (E := fun _ : Fin d => ℝ)
    (μ := fun _ : Fin d => volume.restrict (Set.Icc (-a) a))
    (mE := fun _ : Fin d => inferInstance)
    (f := fun i (t : ℝ) => cexp (Complex.I * ((t * x.ofLp i : ℝ) : ℂ)))]
  have hfac : ∀ i : Fin d, (∫ t in Set.Icc (-a) a, cexp (Complex.I * ((t * x i : ℝ) : ℂ)) ∂volume)
      = ((2 * a * Real.sinc (a * x i) : ℝ) : ℂ) := by
    intro i
    have h1 : (fun t : ℝ => cexp (Complex.I * ((t * x i : ℝ) : ℂ)))
        = fun t : ℝ => cexp (t * x i * I) := by
      funext t; congr 1; push_cast; ring
    rw [h1]
    exact integral_Icc_cexp_mul a (x i) ha
  rw [Finset.prod_congr rfl (fun i _ => hfac i), ← Complex.ofReal_prod]
  rw [Complex.ofReal_re, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private lemma one_sub_sinc_ge (t : ℝ) :
    (1 / 8) * min (t ^ 2) 1 ≤ 1 - Real.sinc t := by
  have hsymm : Real.sinc t = Real.sinc |t| := by
    rcases le_total 0 t with h | h
    · simp [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.sinc_neg]
  rw [hsymm, ← sq_abs]
  set s := |t| with hs_def
  have hs : 0 ≤ s := abs_nonneg t
  rcases le_or_gt s 1 with hle | hgt
  · rcases eq_or_lt_of_le hs with h0 | hpos
    · have ht0 : t = 0 := by
        have hzero : |t| = 0 := by rw [← hs_def, ← h0]
        exact abs_eq_zero.mp hzero
      subst t
      simp [hs_def]
    · rw [Real.sinc_of_ne_zero (ne_of_gt hpos), min_eq_left (pow_le_one₀ hs hle)]
      have hbound : |Real.sin s - (s - s ^ 3 / 6)| ≤ s ^ 5 / 100 := by
        simpa [abs_of_nonneg hs] using Real.sin_bound (x := s) (by simpa [abs_of_nonneg hs] using hle)
      have hsinle : Real.sin s ≤ s - (1 / 8) * s ^ 3 := by
        have h5 : s ^ 5 / 100 ≤ s ^ 3 / 100 := by
          have hs2 : s ^ 2 ≤ 1 := by nlinarith
          have hnon : 0 ≤ s ^ 3 := pow_nonneg hs 3
          nlinarith [pow_nonneg hs 5]
        have h1 : Real.sin s - (s - s ^ 3 / 6) ≤ s ^ 5 / 100 := by
          exact (le_abs_self _).trans hbound
        have : Real.sin s ≤ s - s ^ 3 / 6 + s ^ 5 / 100 := by linarith
        nlinarith
      have hdiff : (1 / 8) * s ^ 3 ≤ s - Real.sin s := by linarith
      have hdiv : (1 / 8) * s ^ 2 ≤ (s - Real.sin s) / s := by
        rw [le_div_iff₀ hpos]
        nlinarith
      have heq : 1 - Real.sin s / s = (s - Real.sin s) / s := by
        field_simp [ne_of_gt hpos]
      rw [heq]
      exact hdiv
  · rw [min_eq_right (by nlinarith [hs] : (1 : ℝ) ≤ s ^ 2)]
    have hsin1_le : Real.sin 1 ≤ 7 / 8 := by
      have hcos1 : (1 : ℝ) / 2 ≤ Real.cos 1 := by
        have := Real.one_sub_sq_div_two_le_cos (x := 1)
        norm_num at this
        linarith
      have hsin_sq : Real.sin 1 ^ 2 ≤ 3 / 4 := by
        have hs := Real.sin_sq_add_cos_sq 1
        nlinarith [sq_nonneg (Real.cos 1)]
      have hsin_nonneg : 0 ≤ Real.sin 1 :=
        Real.sin_nonneg_of_nonneg_of_le_pi zero_le_one (by linarith [Real.pi_gt_three])
      nlinarith
    have hs_pos : 0 < s := by linarith
    rw [Real.sinc_of_ne_zero (ne_of_gt hs_pos)]
    rcases le_or_gt s Real.pi with hsπ | hsπ
    · have hconc : ConcaveOn ℝ (Set.Icc 0 Real.pi) Real.sin :=
        strictConcaveOn_sin_Icc.concaveOn
      have hmem0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
      have hmems : s ∈ Set.Icc 0 Real.pi := ⟨by linarith, hsπ⟩
      have ha : 0 ≤ 1 - s⁻¹ := by
        have : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hgt.le
        linarith
      have hb : 0 ≤ s⁻¹ := inv_nonneg.mpr (by linarith)
      have hab : (1 - s⁻¹) + s⁻¹ = 1 := by ring
      have hcon := hconc.2 hmem0 hmems ha hb hab
      simp only [smul_eq_mul, mul_zero, zero_add, inv_mul_cancel₀ (ne_of_gt hs_pos)] at hcon
      have hsin_nonneg : 0 ≤ Real.sin s :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hsπ
      have h1 : s⁻¹ * Real.sin s ≤ Real.sin 1 := by
        simpa [Real.sin_zero] using hcon
      have h2 : Real.sin s / s = s⁻¹ * Real.sin s := by ring
      rw [h2]
      linarith
    · have hsin_le : Real.sin s ≤ 1 := Real.sin_le_one s
      have hdiv : Real.sin s / s ≤ 1 / s := div_le_div_of_nonneg_right hsin_le hs_pos.le
      have hle1 : 1 / s ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hsπ.le
      have hpi : 1 / Real.pi < 7 / 8 := by
        rw [div_lt_iff₀ Real.pi_pos]
        nlinarith [Real.pi_gt_three]
      linarith

/-- A Lévy measure is finite off the origin. -/
private lemma levyMeasure_mem_off_zero_le {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) {δ : ℝ} (hδ : 0 < δ) :
    ν {x | δ ≤ ‖x‖} < ∞ := by
  have hminpos : 0 < min (δ ^ 2) 1 := lt_min (pow_pos hδ 2) zero_lt_one
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | δ ≤ ‖x‖} :=
    measurableSet_le measurable_const (by fun_prop)
  have hcomp : ENNReal.ofReal (min (δ ^ 2) 1) * ν {x | δ ≤ ‖x‖} ≤
      ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν := by
    calc
      ENNReal.ofReal (min (δ ^ 2) 1) * ν {x | δ ≤ ‖x‖}
          = ∫⁻ x in {x | δ ≤ ‖x‖}, ENNReal.ofReal (min (δ ^ 2) 1) ∂ν := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ x in {x | δ ≤ ‖x‖}, min (‖x‖ₑ ^ 2) 1 ∂ν := by
            refine setLIntegral_mono' hmeas fun x hx => ?_
            have hxδ : δ ≤ ‖x‖ := hx
            have h1 : ENNReal.ofReal (δ ^ 2) ≤ ‖x‖ₑ ^ 2 := by
              rw [enorm_eq_ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg x)]
              exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg x, hδ, hxδ])
            have h2 : ENNReal.ofReal (min (δ ^ 2) 1) ≤ min (ENNReal.ofReal (δ ^ 2)) 1 := by
              rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
            exact le_min ((h2.trans (min_le_left _ _)).trans h1) (h2.trans (min_le_right _ _))
      _ ≤ ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν := setLIntegral_le_lintegral _ _
  have hlt : ENNReal.ofReal (min (δ ^ 2) 1) * ν {x | δ ≤ ‖x‖} < ∞ :=
    hcomp.trans_lt hν.lintegral_lt_top
  have hposE : 0 < ENNReal.ofReal (min (δ ^ 2) 1) := ENNReal.ofReal_pos.mpr hminpos
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top hposE.ne'] at hlt
  exact lt_irrefl _ hlt

/-- Every Lévy measure is s-finite. -/
private lemma isLevyMeasure_sFinite {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) : SFinite ν := by
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k =>
    if k = 0 then {0} else {x | 1 / ((k : ℝ)) ≤ ‖x‖}
  let s : ℕ → Set (EuclideanSpace ℝ (Fin d)) := disjointed B
  have hBmeas : ∀ k, MeasurableSet (B k) := by
    intro k
    by_cases hk : k = 0
    · simp [B, hk]
    · have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      simp only [B, hk, ite_false]
      exact measurableSet_le measurable_const (by fun_prop)
  have hsmeas : ∀ k, MeasurableSet (s k) := fun k =>
    MeasurableSet.disjointed (fun i => hBmeas i) k
  have hBfin : ∀ k, ν (B k) < ∞ := by
    intro k
    by_cases hk : k = 0
    · rw [show B k = {0} by simp [B, hk], hν.zero]
      exact ENNReal.zero_lt_top
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hδ : 0 < 1 / ((k : ℝ)) := by positivity
      have hle : B k ⊆ {x : EuclideanSpace ℝ (Fin d) | 1 / ((k : ℝ)) ≤ ‖x‖} := by
        intro x hx
        simpa [B, hk] using hx
      exact (measure_mono hle).trans_lt (levyMeasure_mem_off_zero_le hν hδ)
  have hsfin : ∀ k, ν (s k) < ∞ := by
    intro k
    exact (measure_mono (disjointed_le B k)).trans_lt (hBfin k)
  have hUnB : ⋃ k, B k = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    by_cases hx0 : x = 0
    · exact Set.mem_iUnion.mpr ⟨0, by simp [B, hx0]⟩
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ‖x‖)
      refine Set.mem_iUnion.mpr ⟨N + 1, ?_⟩
      simp only [B, Nat.succ_ne_zero, ite_false, Nat.cast_add, Nat.cast_one, Set.mem_ofPred_eq]
      have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hxinv : (1 : ℝ) < ‖x‖ * ((N : ℝ) + 1) := by
        have h := hN
        rw [div_lt_iff₀ hxpos] at h
        nlinarith [norm_nonneg x]
      rw [div_le_iff₀ hNpos]
      nlinarith
  have hUn : ⋃ k, s k = Set.univ := by rw [iUnion_disjointed, hUnB]
  have hsum := Measure.restrict_iUnion (μ := ν) (s := s) (disjoint_disjointed B) hsmeas
  rw [hUn, Measure.restrict_univ] at hsum
  refine ⟨fun k => ν.restrict (s k), fun k => ?_, hsum⟩
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact hsfin k

/-! ### Cube averaging and the quadratic part -/

/-- The closed cube `[-a, a]^d` in `ℝ^d`. -/
private def cubeSet (d : ℕ) (a : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ∀ i : Fin d, |u i| ≤ a}

/-- A positive constant depending only on `d` used in the cube averaging bounds. -/
private noncomputable def cubeConst (d : ℕ) : ℝ := 1 / (8 * ((d : ℝ) + 1))

/-- `cubeConst d` is positive. -/
private lemma cubeConst_pos (d : ℕ) : 0 < cubeConst d := by
  unfold cubeConst
  positivity

/-- The quadratic form `u ↦ ∑ i, ∑ j, u_i A_{ij} u_j`. -/
private noncomputable def quadraticForm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, ∑ j, u i * A i j * u j

/-- The quadratic form of a positive semidefinite matrix is nonnegative. -/
private lemma quadraticForm_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    (u : EuclideanSpace ℝ (Fin d)) : 0 ≤ quadraticForm A u := by
  unfold quadraticForm
  have h := hA.dotProduct_mulVec_nonneg (fun i => u i)
  simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using h

/-- `levyQuadratic T` expressed through `quadraticForm`. -/
private lemma levyQuadratic_eq_quadraticForm_add (T : LevyTriple d)
    (u : EuclideanSpace ℝ (Fin d)) :
    levyQuadratic T u = quadraticForm T.cov u + 2 * ∫ x, (1 - Real.cos (⟪u, x⟫)) ∂T.levy := rfl

/-- `levyQuadratic T` is continuous. -/
private lemma continuous_levyQuadratic (T : LevyTriple d) :
    Continuous (levyQuadratic T) := by
  have h : levyQuadratic T = fun u : EuclideanSpace ℝ (Fin d) =>
      -2 * (levyExponent T u).re := by
    funext u
    rw [re_levyExponent_eq_quadratic]
    ring
  rw [h]
  exact continuous_const.mul (Complex.reCLM.continuous.comp (continuous_levyExponent_local T))

/-- The cube `[-a,a]^d` is measurable. -/
private lemma measurableSet_cubeSet (d : ℕ) (a : ℝ) :
    MeasurableSet (cubeSet d a) := by
  have h : cubeSet d a = ⋂ i : Fin d, {u : EuclideanSpace ℝ (Fin d) | |u i| ≤ a} := by
    ext u; simp [cubeSet]
  rw [h]
  exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const

/-- The real volume of the cube `[-a,a]^d` is `(2a)^d`. -/
private lemma volume_cubeSet_toReal {d : ℕ} {a : ℝ} (ha : 0 < a) :
    (volume (cubeSet d a)).toReal = (2 * a) ^ d := by
  rw [show cubeSet d a = {u : EuclideanSpace ℝ (Fin d) | ∀ i, |u i| ≤ a} from rfl]
  have h := integral_cube_cos (d := d) a ha 0
  simpa [Measure.real_def] using h

/-- The cube `[-a,a]^d` has finite volume. -/
private lemma volume_cubeSet_ne_top {d : ℕ} {a : ℝ} (ha : 0 < a) :
    volume (cubeSet d a) ≠ ∞ := by
  intro htop
  have h := volume_cubeSet_toReal (d := d) ha
  rw [htop] at h
  simp at h
  have hpos : (0 : ℝ) < (2 * a) ^ d := by positivity
  linarith

/-- `sinc t < 0` forces `π ≤ |t|`. -/
private lemma pi_le_abs_of_sinc_neg {t : ℝ} (h : Real.sinc t < 0) :
    Real.pi ≤ |t| := by
  by_contra hlt
  have hlt' : |t| < Real.pi := not_le.mp hlt
  exact (not_lt.mpr (le_of_lt (Real.sinc_pos hlt'))) h

/-- For `t ≠ 0`, `|sinc t| ≤ |t|⁻¹`. -/
private lemma abs_sinc_le_inv_abs {t : ℝ} (ht : t ≠ 0) :
    |Real.sinc t| ≤ |t|⁻¹ := by
  have hsymm : Real.sinc t = Real.sinc |t| := by
    rcases le_total 0 t with h | h
    · simp [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.sinc_neg]
  rw [hsymm]
  have hpos : 0 < |t| := abs_pos.mpr ht
  rw [Real.sinc_of_ne_zero (ne_of_gt hpos), abs_div, abs_of_pos hpos]
  simpa [one_div] using div_le_div_of_nonneg_right (Real.abs_sin_le_one |t|) hpos.le

/-- Product lower bound for the cube averaging. -/
private lemma one_sub_prod_sinc_ge {d : ℕ} {a : ℝ} (x : EuclideanSpace ℝ (Fin d)) :
    cubeConst d * min (a ^ 2 * ‖x‖ ^ 2) 1 ≤
      1 - ∏ i : Fin d, Real.sinc (a * x i) := by
  by_cases hd : d = 0
  · subst d
    have hx0 : x = 0 := by
      ext i
      exact Fin.elim0 i
    simp [cubeConst, hx0]
  · have hdpos_nat : 0 < d := Nat.pos_of_ne_zero hd
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos_nat
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos_nat
    obtain ⟨j, _, hjmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d))
      (fun i => |x i|) ⟨⟨0, hdpos_nat⟩, Finset.mem_univ _⟩
    have hnorm_sq : ‖x‖ ^ 2 ≤ (d : ℝ) * (x j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      calc
        ∑ i : Fin d, (x i) ^ 2 ≤ ∑ _i : Fin d, (x j) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h := hjmax i (Finset.mem_univ i)
          have hsq : |x i| ^ 2 ≤ |x j| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
          simpa [sq_abs] using hsq
        _ = (d : ℝ) * (x j) ^ 2 := by simp
    have hscale : (1 / (d : ℝ)) * min (a ^ 2 * ‖x‖ ^ 2) 1 ≤
        min ((a * x j) ^ 2) 1 := by
      have hM : a ^ 2 * ‖x‖ ^ 2 ≤ (d : ℝ) * (a * x j) ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hnorm_sq (sq_nonneg a)
        nlinarith
      rcases le_or_gt (a ^ 2 * ‖x‖ ^ 2) 1 with h1 | h1
      · have hMd : a ^ 2 * ‖x‖ ^ 2 / (d : ℝ) ≤ (a * x j) ^ 2 := by
          rw [div_le_iff₀ hdpos]
          nlinarith
        have hMd1 : a ^ 2 * ‖x‖ ^ 2 / (d : ℝ) ≤ 1 := by
          rw [div_le_one hdpos]
          nlinarith
        have : (1 / (d : ℝ)) * min (a ^ 2 * ‖x‖ ^ 2) 1 = a ^ 2 * ‖x‖ ^ 2 / (d : ℝ) := by
          rw [min_eq_left h1]; ring
        rw [this]
        exact le_min hMd hMd1
      · have hMd : 1 / (d : ℝ) ≤ (a * x j) ^ 2 := by
          have : 1 / (d : ℝ) < a ^ 2 * ‖x‖ ^ 2 / (d : ℝ) := by
            rw [div_lt_div_iff_of_pos_right hdpos]; exact h1
          have hle : a ^ 2 * ‖x‖ ^ 2 / (d : ℝ) ≤ (a * x j) ^ 2 := by
            rw [div_le_iff₀ hdpos]; nlinarith
          linarith
        have hd_inv_one : 1 / (d : ℝ) ≤ 1 := by
          rw [div_le_one hdpos]; exact hd1
        have : (1 / (d : ℝ)) * min (a ^ 2 * ‖x‖ ^ 2) 1 = 1 / (d : ℝ) := by
          rw [min_eq_right h1.le]; ring
        rw [this]
        exact le_min hMd hd_inv_one
    have hprod_sinc : (1 / 8) * min ((a * x j) ^ 2) 1 ≤
        1 - ∏ i : Fin d, Real.sinc (a * x i) := by
      let sj : ℝ := Real.sinc (a * x j)
      let R : ℝ := ∏ i ∈ (Finset.univ : Finset (Fin d)).erase j, Real.sinc (a * x i)
      have hRabs : |R| ≤ 1 := by
        dsimp [R]
        rw [Finset.abs_prod]
        induction (Finset.univ : Finset (Fin d)).erase j using Finset.induction_on with
        | empty => simp
        | insert b s hb ih =>
            rw [Finset.prod_insert hb]
            have h1 : |Real.sinc (a * x b)| ≤ 1 := Real.abs_sinc_le_one _
            have hpos : 0 ≤ ∏ i ∈ s, |Real.sinc (a * x i)| :=
              Finset.prod_nonneg (fun i _ => abs_nonneg _)
            calc
              |Real.sinc (a * x b)| * ∏ i ∈ s, |Real.sinc (a * x i)|
                  ≤ 1 * 1 := mul_le_mul h1 ih hpos zero_le_one
              _ = 1 := by norm_num
      have hRle : R ≤ 1 := (abs_le.mp hRabs).2
      have hRge : -1 ≤ R := (abs_le.mp hRabs).1
      have hprod_eq : (∏ i : Fin d, Real.sinc (a * x i)) = sj * R := by
        dsimp [sj, R]
        exact (Finset.mul_prod_erase (Finset.univ : Finset (Fin d))
          (fun i => Real.sinc (a * x i)) (Finset.mem_univ j)).symm
      rw [hprod_eq]
      by_cases hsj : 0 ≤ sj
      · have hmul : sj * R ≤ sj := by
          simpa using mul_le_mul_of_nonneg_left hRle hsj
        have hlow : (1 / 8) * min ((a * x j) ^ 2) 1 ≤ 1 - sj := by
          dsimp [sj]
          exact one_sub_sinc_ge (a * x j)
        linarith
      · have hsj_neg : sj < 0 := lt_of_not_ge hsj
        have hpi : Real.pi ≤ |a * x j| := pi_le_abs_of_sinc_neg hsj_neg
        have hmin1 : min ((a * x j) ^ 2) 1 = 1 := by
          have hsq : (1 : ℝ) ≤ (a * x j) ^ 2 := by
            have h1 : (1 : ℝ) < |a * x j| := by nlinarith [Real.pi_gt_three]
            rw [← sq_abs (a * x j)]
            nlinarith [h1, abs_nonneg (a * x j)]
          exact min_eq_right hsq
        have htne : a * x j ≠ 0 := by
          intro hzero
          have : |a * x j| = 0 := by simp [hzero]
          linarith [Real.pi_gt_three]
        have habs : |sj| ≤ 1 / 2 := by
          have h1 : |sj| ≤ |a * x j|⁻¹ := by
            dsimp [sj]
            exact abs_sinc_le_inv_abs htne
          have hpos : 0 < |a * x j| := abs_pos.mpr htne
          have hinv : |a * x j|⁻¹ ≤ Real.pi⁻¹ := inv_anti₀ Real.pi_pos hpi
          have hpi_inv : Real.pi⁻¹ ≤ (1 : ℝ) / 2 := by
            rw [inv_le_comm₀ Real.pi_pos (by norm_num)]
            nlinarith [Real.pi_gt_three]
          linarith
        have hmul : sj * R ≤ -sj := by
          have h := mul_le_mul_of_nonpos_left hRge hsj_neg.le
          simpa using h
        have hneg_sj_le : -sj = |sj| := by rw [abs_of_neg hsj_neg]
        have : sj * R ≤ 1 / 2 := by linarith
        rw [hmin1]
        linarith
    calc
      cubeConst d * min (a ^ 2 * ‖x‖ ^ 2) 1
          ≤ (1 / (8 * (d : ℝ))) * min (a ^ 2 * ‖x‖ ^ 2) 1 := by
            have hmin : 0 ≤ min (a ^ 2 * ‖x‖ ^ 2) 1 := le_min (by positivity) zero_le_one
            have hc : cubeConst d ≤ 1 / (8 * (d : ℝ)) := by
              unfold cubeConst
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [hdpos]
            exact mul_le_mul_of_nonneg_right hc hmin
      _ = (1 / 8) * ((1 / (d : ℝ)) * min (a ^ 2 * ‖x‖ ^ 2) 1) := by ring
      _ ≤ (1 / 8) * min ((a * x j) ^ 2) 1 := by
        exact mul_le_mul_of_nonneg_left hscale (by norm_num)
      _ ≤ 1 - ∏ i : Fin d, Real.sinc (a * x i) := hprod_sinc

/-- Cube-integral lower bound for `1 - cos (⟪u, x⟫)`. -/
private lemma integral_cube_one_sub_cos_ge {d : ℕ} {a : ℝ} (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin d)) :
    (2 * a) ^ d * (cubeConst d * min (a ^ 2 * ‖x‖ ^ 2) 1) ≤
      ∫ u in cubeSet d a, (1 - Real.cos (⟪u, x⟫)) ∂volume := by
  rw [show cubeSet d a = {u : EuclideanSpace ℝ (Fin d) | ∀ i, |u i| ≤ a} from rfl]
  have hne := volume_cubeSet_ne_top (d := d) ha
  have hfin : IsFiniteMeasure (volume.restrict {u : EuclideanSpace ℝ (Fin d) | ∀ i, |u i| ≤ a}) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hne⟩
  have hcos_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) => Real.cos (⟪u, x⟫))
      (volume.restrict {u : EuclideanSpace ℝ (Fin d) | ∀ i, |u i| ≤ a}) := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun u => ?_)
    simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (⟪u, x⟫)
  have h1_int : Integrable (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ))
      (volume.restrict {u : EuclideanSpace ℝ (Fin d) | ∀ i, |u i| ≤ a}) := integrable_const 1
  have hsub : (∫ u in {u : EuclideanSpace ℝ (Fin d) | ∀ i, |u i| ≤ a},
      (1 - Real.cos (⟪u, x⟫)) ∂volume) =
      (∫ u in {u : EuclideanSpace ℝ (Fin d) | ∀ i, |u i| ≤ a}, (1 : ℝ) ∂volume) -
        ∫ u in {u : EuclideanSpace ℝ (Fin d) | ∀ i, |u i| ≤ a}, Real.cos (⟪u, x⟫) ∂volume := by
    rw [integral_sub h1_int hcos_int]
  rw [hsub]
  have hvol : (∫ u in {u : EuclideanSpace ℝ (Fin d) | ∀ i, |u i| ≤ a}, (1 : ℝ) ∂volume) =
      (2 * a) ^ d := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    exact volume_cubeSet_toReal (d := d) ha
  have hcos_eq : (∫ u in {u : EuclideanSpace ℝ (Fin d) | ∀ i, |u i| ≤ a},
      Real.cos (⟪u, x⟫) ∂volume) = (2 * a) ^ d * ∏ i : Fin d, Real.sinc (a * x i) :=
    integral_cube_cos (d := d) a ha x
  rw [hvol, hcos_eq]
  have hcancel : (2 * a) ^ d - (2 * a) ^ d * (∏ i : Fin d, Real.sinc (a * x i)) =
      (2 * a) ^ d * (1 - ∏ i : Fin d, Real.sinc (a * x i)) := by ring
  rw [hcancel]
  exact mul_le_mul_of_nonneg_left (one_sub_prod_sinc_ge x) (by positivity)

/-- The squared norm is bounded on a cube. -/
private lemma norm_sq_le_of_mem_cubeSet {d : ℕ} {a : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ cubeSet d a) : ‖u‖ ^ 2 ≤ (d : ℝ) * a ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  calc
    ∑ i : Fin d, (u i) ^ 2 ≤ ∑ _i : Fin d, a ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := hu i
      have hsq : |u i| ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa [sq_abs] using hsq
    _ = (d : ℝ) * a ^ 2 := by simp

/-- The scaled `min (a² ‖x‖²) 1` is integrable against a Lévy measure. -/
private lemma min_scaled_le_max_mul {a t : ℝ} (ht : 0 ≤ t) :
    min (a ^ 2 * t) 1 ≤ max (a ^ 2) 1 * min t 1 := by
  rcases le_or_gt t 1 with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)
  · rw [min_eq_right h.le, mul_one]
    exact (min_le_right _ _).trans (le_max_right _ _)

/-- The scaled `min (a² ‖x‖²) 1` is integrable against a Lévy measure. -/
private lemma integrable_min_scaled_levy (T : LevyTriple d) (a : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ min (a ^ 2 * ‖x‖ ^ 2) 1) T.levy := by
  have hbase := integrable_min_norm_sq_levy T
  refine Integrable.mono' (hbase.const_mul (max (a ^ 2) 1)) ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (Continuous.min (by fun_prop) continuous_const).aestronglyMeasurable
  · have hnonneg : 0 ≤ min (a ^ 2 * ‖x‖ ^ 2) 1 := le_min (by positivity) zero_le_one
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have h := min_scaled_le_max_mul (a := a) (t := ‖x‖ ^ 2) (sq_nonneg ‖x‖)
    simpa [mul_comm, mul_left_comm, mul_assoc] using h

/-- The real integral of `min (a²‖x‖²) 1` and its `lintegral`. -/
private lemma lintegral_min_scaled_eq_ofReal (T : LevyTriple d) (a : ℝ) :
    ∫⁻ x, ENNReal.ofReal (min (a ^ 2 * ‖x‖ ^ 2) 1) ∂T.levy =
      ENNReal.ofReal (∫ x, min (a ^ 2 * ‖x‖ ^ 2) 1 ∂T.levy) := by
  have hint := integrable_min_scaled_levy T a
  have hnn : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ min (a ^ 2 * ‖x‖ ^ 2) 1 :=
    fun x => le_min (by positivity) zero_le_one
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ min (a ^ 2 * ‖x‖ ^ 2) 1) T.levy :=
    hint.aestronglyMeasurable
  have h := ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)
  simpa [Real.norm_eq_abs, abs_of_nonneg (hnn _)] using h.symm

/-- The two formulations `min (‖x‖ₑ²) 1` and `ENNReal.ofReal (min (‖x‖²) 1)`. -/
private lemma ofReal_min_norm_sq_eq (x : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (min (‖x‖ ^ 2) 1) = min (‖x‖ₑ ^ 2) 1 := by
  have h1 : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
    rw [enorm_eq_ofReal_norm, ENNReal.ofReal_pow (norm_nonneg x)]
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one, h1]

/-- `min (a² ‖x‖ₑ²) 1` agrees with the ofReal version. -/
private lemma ofReal_min_scaled_norm_sq_eq (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (min (a ^ 2 * ‖x‖ ^ 2) 1) =
      min (ENNReal.ofReal (a ^ 2) * ‖x‖ₑ ^ 2) 1 := by
  have h1 : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
    rw [enorm_eq_ofReal_norm, ENNReal.ofReal_pow (norm_nonneg x)]
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one, ENNReal.ofReal_mul (sq_nonneg a), h1]

/-- The `lintegral` of `min (‖x‖ₑ²) 1` in terms of the real integral of `min (‖x‖²) 1`. -/
private lemma lintegral_min_enorm_eq_ofReal (T : LevyTriple d) :
    ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂T.levy =
      ENNReal.ofReal (∫ x, min (‖x‖ ^ 2) 1 ∂T.levy) := by
  have h := lintegral_min_scaled_eq_ofReal T 1
  simp only [one_pow, one_mul] at h
  calc
    ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂T.levy
        = ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂T.levy := by
          congr with x
          exact (ofReal_min_norm_sq_eq x).symm
    _ = _ := h

/-- Elementary lower bound for scaled `min`: `min a² 1 * min t 1 ≤ min (a² t) 1`. -/
private lemma min_scaled_ge_min_mul_min {a t : ℝ} (ht : 0 ≤ t) :
    min (a ^ 2) 1 * min t 1 ≤ min (a ^ 2 * t) 1 := by
  rcases le_or_gt 1 t with h1 | h1
  · rw [min_eq_right h1, mul_one]
    exact min_le_min (by nlinarith [sq_nonneg a]) le_rfl
  · rw [min_eq_left h1.le]
    by_cases ha : a ^ 2 ≤ 1
    · have hat1 : a ^ 2 * t ≤ 1 := by nlinarith [sq_nonneg a, ht, h1.le, ha]
      rw [min_eq_left ha, min_eq_left hat1]
    · have ha1 : 1 < a ^ 2 := lt_of_not_ge ha
      rw [min_eq_right ha1.le]
      have hge : t ≤ a ^ 2 * t := by
        calc t = 1 * t := by ring
          _ ≤ a ^ 2 * t := mul_le_mul_of_nonneg_right ha1.le ht
      exact le_min (by simpa using hge) (by simpa using h1.le)

/-- The core Fubini inequality: a uniform bound on `levyQuadratic` on a cube gives a uniform
bound on the scaled second moment of the Lévy measure. -/
private lemma integral_min_scaled_le_of_quad_bound (T : LevyTriple d) {a K : ℝ}
    (ha : 0 < a)
    (hQ : ∀ u ∈ cubeSet d a, levyQuadratic T u ≤ K) :
    ∫ x, min (a ^ 2 * ‖x‖ ^ 2) 1 ∂T.levy ≤ K / (2 * cubeConst d) := by
  let S := cubeSet d a
  let ν := T.levy
  have hSFin : SFinite ν := isLevyMeasure_sFinite T.isLevyMeasure
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u x => 1 - Real.cos (⟪u, x⟫)
  have hSmeas : MeasurableSet S := measurableSet_cubeSet d a
  have hfin : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (volume_cubeSet_ne_top ha)⟩
  -- integrability on the product
  have hbound : ∀ u ∈ S, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖f u x‖ ≤ max 2 ((d : ℝ) * a ^ 2 / 2) * min (‖x‖ ^ 2) 1 := by
    intro u hu x
    have hf_nonneg : 0 ≤ f u x := sub_nonneg.mpr (Real.cos_le_one _)
    rw [Real.norm_eq_abs, abs_of_nonneg hf_nonneg]
    have hinner : (⟪u, x⟫) ^ 2 ≤ (d : ℝ) * a ^ 2 * ‖x‖ ^ 2 := by
      have h1 : |⟪u, x⟫| ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
      have h2 : (⟪u, x⟫) ^ 2 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
        rw [← sq_abs (⟪u, x⟫)]
        have := pow_le_pow_left₀ (abs_nonneg ⟪u, x⟫) h1 2
        simpa [mul_pow] using this
      have h3 : ‖u‖ ^ 2 ≤ (d : ℝ) * a ^ 2 := norm_sq_le_of_mem_cubeSet hu
      have hx2 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
      nlinarith
    have hcosle : f u x ≤ (⟪u, x⟫) ^ 2 / 2 := by
      have := Real.one_sub_sq_div_two_le_cos (x := ⟪u, x⟫)
      dsimp [f]
      linarith
    have hcosle2 : f u x ≤ 2 := by
      dsimp [f]
      have := Real.neg_one_le_cos (⟪u, x⟫)
      linarith
    have hC0 : 0 ≤ max 2 ((d : ℝ) * a ^ 2 / 2) := le_trans (by norm_num) (le_max_left _ _)
    rcases le_or_gt (‖x‖ ^ 2) 1 with hxle | hxgt
    · rw [min_eq_left hxle]
      have hle : f u x ≤ max 2 ((d : ℝ) * a ^ 2 / 2) * ‖x‖ ^ 2 := by
        calc
          f u x ≤ (⟪u, x⟫) ^ 2 / 2 := hcosle
          _ ≤ ((d : ℝ) * a ^ 2 * ‖x‖ ^ 2) / 2 := by gcongr
          _ = ((d : ℝ) * a ^ 2 / 2) * ‖x‖ ^ 2 := by ring
          _ ≤ max 2 ((d : ℝ) * a ^ 2 / 2) * ‖x‖ ^ 2 := by
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖x‖)
      exact hle
    · rw [min_eq_right hxgt.le]
      calc
        f u x ≤ 2 := hcosle2
        _ ≤ max 2 ((d : ℝ) * a ^ 2 / 2) * 1 := by
          have := le_max_left 2 ((d : ℝ) * a ^ 2 / 2)
          nlinarith
  have hmeas_f : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict S).prod ν) := by
    have hcont : Continuous (Function.uncurry f) := by
      dsimp [Function.uncurry, f]
      fun_prop
    exact hcont.aestronglyMeasurable
  have hmax_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      max 2 ((d : ℝ) * a ^ 2 / 2) * min (‖p.2‖ ^ 2) 1)
      ((volume.restrict S).prod ν) := by
    have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) (volume.restrict S) :=
      integrable_const 1
    have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) => min (‖x‖ ^ 2) 1) ν :=
      integrable_min_norm_sq_levy T
    have h12 := h1.mul_prod h2
    simpa [mul_comm, mul_left_comm, mul_assoc] using h12.const_mul (max 2 ((d : ℝ) * a ^ 2 / 2))
  have hae_mem : ∀ᵐ p ∂((volume.restrict S).prod ν), p.1 ∈ S := by
    rw [Measure.ae_prod_iff_ae_ae]
    · filter_upwards [ae_restrict_mem hSmeas] with u hu
      exact Filter.Eventually.of_forall fun _ => hu
    · exact hSmeas.preimage measurable_fst
  have hFint : Integrable (Function.uncurry f) ((volume.restrict S).prod ν) := by
    refine Integrable.mono' hmax_int hmeas_f ?_
    filter_upwards [hae_mem] with p hp
    exact hbound p.1 hp p.2
  have hswap := integral_integral_swap hFint
  -- lower bound via the cube estimate
  have hIint : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      ∫ u in S, f u x ∂volume) ν := by
    simpa [Function.uncurry] using hFint.integral_prod_right
  have hbound_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      (2 * a) ^ d * (cubeConst d * min (a ^ 2 * ‖x‖ ^ 2) 1)) ν := by
    have hscaled := integrable_min_scaled_levy T a
    exact (hscaled.const_mul (cubeConst d)).const_mul ((2 * a) ^ d)
  have hmono_lower : ∫ x, (2 * a) ^ d * (cubeConst d * min (a ^ 2 * ‖x‖ ^ 2) 1) ∂ν ≤
      ∫ x, (∫ u in S, f u x ∂volume) ∂ν := by
    refine integral_mono hbound_int hIint fun x => ?_
    exact integral_cube_one_sub_cos_ge (d := d) ha x
  -- upper bound via `levyQuadratic`
  have hQint : Integrable (levyQuadratic T) (volume.restrict S) := by
    refine Integrable.of_bound (continuous_levyQuadratic T).aestronglyMeasurable K ?_
    filter_upwards [ae_restrict_mem hSmeas] with u hu
    have h0 := levyQuadratic_nonneg T u
    have h1 := hQ u hu
    simpa [Real.norm_eq_abs, abs_of_nonneg h0] using h1
  have hqcont : Continuous (quadraticForm T.cov) := by
    unfold quadraticForm
    fun_prop
  have hIcont : Continuous (fun u : EuclideanSpace ℝ (Fin d) => ∫ x, f u x ∂ν) := by
    have heq : (fun u : EuclideanSpace ℝ (Fin d) => ∫ x, f u x ∂ν) =
        fun u => (levyQuadratic T u - quadraticForm T.cov u) / 2 := by
      funext u
      rw [levyQuadratic_eq_quadraticForm_add]
      dsimp [f]
      ring
    rw [heq]
    exact ((continuous_levyQuadratic T).sub hqcont).div_const 2
  have hIint_cube : Integrable (fun u : EuclideanSpace ℝ (Fin d) => ∫ x, f u x ∂ν)
      (volume.restrict S) := by
    refine Integrable.of_bound hIcont.aestronglyMeasurable (K / 2) ?_
    filter_upwards [ae_restrict_mem hSmeas] with u hu
    have hI_nonneg : 0 ≤ ∫ x, f u x ∂ν := by
      refine integral_nonneg fun x => ?_
      dsimp [f]
      exact sub_nonneg.mpr (Real.cos_le_one _)
    have h2I : 2 * ∫ x, f u x ∂ν ≤ levyQuadratic T u := by
      rw [levyQuadratic_eq_quadraticForm_add]
      have hq := quadraticForm_nonneg (A := T.cov) T.posSemidef u
      dsimp [f]
      linarith
    have hle : ∫ x, f u x ∂ν ≤ K / 2 := by linarith [hQ u hu]
    simpa [Real.norm_eq_abs, abs_of_nonneg hI_nonneg] using hle
  have hmono_upper : ∫ u in S, (2 * (∫ x, f u x ∂ν)) ∂volume ≤
      ∫ u in S, levyQuadratic T u ∂volume := by
    refine integral_mono (hIint_cube.const_mul 2) hQint fun u => ?_
    have hq := quadraticForm_nonneg (A := T.cov) T.posSemidef u
    rw [levyQuadratic_eq_quadraticForm_add]
    dsimp [f]
    linarith
  have hupper : (∫ u in S, levyQuadratic T u ∂volume) ≤ K * (2 * a) ^ d := by
    have hKint : Integrable (fun _ : EuclideanSpace ℝ (Fin d) => K) (volume.restrict S) :=
      integrable_const K
    have h := integral_mono_ae hQint hKint ((ae_restrict_mem hSmeas).mono fun u hu => hQ u hu)
    have hval : (∫ _u in S, K ∂volume) = K * (2 * a) ^ d := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_cubeSet_toReal ha]
      ring
    simpa [hval] using h
  -- assemble
  have hM_nonneg : 0 ≤ ∫ x, min (a ^ 2 * ‖x‖ ^ 2) 1 ∂ν :=
    integral_nonneg fun x => le_min (by positivity) zero_le_one
  have hL : ∫ u in S, (2 * (∫ x, f u x ∂ν)) ∂volume =
      2 * ∫ x, (∫ u in S, f u x ∂volume) ∂ν := by
    rw [integral_const_mul]
    congr 1
  have hconst : (∫ x, (2 * a) ^ d * (cubeConst d * min (a ^ 2 * ‖x‖ ^ 2) 1) ∂ν) =
      (2 * a) ^ d * cubeConst d * (∫ x, min (a ^ 2 * ‖x‖ ^ 2) 1 ∂ν) := by
    rw [integral_const_mul, integral_const_mul]
    ring
  have hstep1 : ((2 * a) ^ d * cubeConst d * (∫ x, min (a ^ 2 * ‖x‖ ^ 2) 1 ∂ν)) * 2 ≤
      2 * ∫ x, (∫ u in S, f u x ∂volume) ∂ν := by
    rw [← hconst]
    have h := mul_le_mul_of_nonneg_left hmono_lower (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith
  have hstep2 : 2 * ∫ x, (∫ u in S, f u x ∂volume) ∂ν =
      ∫ u in S, 2 * (∫ x, f u x ∂ν) ∂volume := hL.symm
  have hstep3 : ∫ u in S, 2 * (∫ x, f u x ∂ν) ∂volume ≤ K * (2 * a) ^ d :=
    hmono_upper.trans hupper
  have hfinal : ((2 * a) ^ d * cubeConst d * (∫ x, min (a ^ 2 * ‖x‖ ^ 2) 1 ∂ν)) * 2 ≤
      K * (2 * a) ^ d := by
    exact hstep1.trans (by rw [hstep2]; exact hstep3)
  have hapos : 0 < (2 * a) ^ d := by positivity
  have hcpos : 0 < cubeConst d := cubeConst_pos d
  have hmulpos : (0 : ℝ) < 2 * ((2 * a) ^ d * cubeConst d) := by positivity
  have hdiv : ∫ x, min (a ^ 2 * ‖x‖ ^ 2) 1 ∂ν ≤
      (K * (2 * a) ^ d) / (2 * ((2 * a) ^ d * cubeConst d)) := by
    rw [le_div_iff₀ hmulpos]
    nlinarith [hfinal]
  have heq : (K * (2 * a) ^ d) / (2 * ((2 * a) ^ d * cubeConst d)) =
      K / (2 * cubeConst d) := by
    field_simp [ha.ne', hcpos.ne']
  rwa [heq] at hdiv

/-- From weak convergence plus the exponential representation, one gets an arbitrarily small
bound on `levyQuadratic` on a sufficiently small ball, uniformly in `n`. -/
private lemma exists_radius_quad_le_of_tendsto
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {T : ℕ → LevyTriple d}
    (hT : ∀ n u, charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u = cexp (levyExponent (T n) u))
    (hμ : Tendsto μ atTop (𝓝 μ₀)) :
    ∀ η > 0, ∃ r > 0, ∀ n u, ‖u‖ < r → levyQuadratic (T n) u ≤ η := by
  intro η hη
  have hchar : ∀ u : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n => charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u) atTop
        (𝓝 (charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u)) := by
    exact ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hμ
  have htight : IsTightMeasureSet (Set.range fun n =>
      (μ n : Measure (EuclideanSpace ℝ (Fin d)))) :=
    isTightMeasureSet_of_tendsto_charFun
      (f := charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin d))))
      continuous_charFun.continuousAt hchar
  have hU := Kallenberg.uniformEquicontinuous_charFun_of_tight μ htight
  let ε : ℝ := (1 - Real.exp (-η / 2)) / 2
  have hexp : Real.exp (-η / 2) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  obtain ⟨δ, hδ, hδ'⟩ :=
    Metric.equicontinuousAt_iff.mp (hU.equicontinuous (0 : EuclideanSpace ℝ (Fin d))) ε hε
  refine ⟨δ, hδ, fun n u hu => ?_⟩
  have hdist : dist (charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u)
      (charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) 0) < ε := by
    have h := hδ' u (by simpa [Metric.mem_ball, dist_zero_right] using hu) n
    simpa [dist_comm] using h
  have h0 : charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) 0 = 1 := by
    simp [charFun_zero]
  have hclose : ‖charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u - 1‖ < ε := by
    simpa [h0, Complex.dist_eq] using hdist
  have hnorm_lower : Real.exp (-η / 2) <
      ‖charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u‖ := by
    have htri : (1 : ℝ) ≤ ‖charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u‖ +
        ‖charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u - 1‖ := by
      have h := norm_add_le ((1 : ℂ) - charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u)
        (charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u)
      simpa [sub_add_cancel, norm_sub_rev, add_comm] using h
    have h1 : ‖charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u‖ ≥ 1 - ε := by linarith
    dsimp [ε] at h1 ⊢
    linarith
  have hmod : ‖charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u‖ =
      Real.exp (-(levyQuadratic (T n) u / 2)) := by
    rw [hT n u, norm_cexp_levyExponent_eq]
  rw [hmod] at hnorm_lower
  have hlt : -η / 2 < -(levyQuadratic (T n) u / 2) := Real.exp_lt_exp.mp hnorm_lower
  linarith

/-- Any positive `ℝ≥0∞` dominates `ENNReal.ofReal δ` for some positive real `δ`. -/
private lemma exists_pos_real_ofReal_lt {b : ℝ≥0∞} (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < b := by
  by_cases htop : b = ⊤
  · exact ⟨1, zero_lt_one, by simp [htop]⟩
  · have hbne : b ≠ 0 := ne_of_gt hb
    have hbpos : 0 < b.toReal := ENNReal.toReal_pos hbne htop
    refine ⟨b.toReal / 2, by positivity, ?_⟩
    have hlt : ENNReal.ofReal (b.toReal / 2) < ENNReal.ofReal b.toReal :=
      (ENNReal.ofReal_lt_ofReal_iff hbpos).mpr (by linarith)
    simpa [ENNReal.ofReal_toReal htop] using hlt

/-- Membership in a suitably scaled cube implies the norm is less than `r`. -/
private lemma norm_lt_of_mem_cubeSet_scaled {d : ℕ} {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ cubeSet d (r / ((d : ℝ) + 1))) :
    ‖u‖ < r := by
  have hnorm := norm_sq_le_of_mem_cubeSet hu
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hlt : ‖u‖ ^ 2 < r ^ 2 := by
    calc
      ‖u‖ ^ 2 ≤ (d : ℝ) * (r / ((d : ℝ) + 1)) ^ 2 := hnorm
      _ = ((d : ℝ) / ((d : ℝ) + 1) ^ 2) * r ^ 2 := by field_simp
      _ < r ^ 2 := by
        have hcoef : (d : ℝ) / ((d : ℝ) + 1) ^ 2 < 1 := by
          rw [div_lt_one (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) d]
        have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
        nlinarith
  nlinarith [norm_nonneg u, hr]

/-- The `lintegral` bound on `min (‖x‖ₑ²) 1` from a uniform bound on `levyQuadratic` on a cube. -/
private lemma lintegral_min_le_of_quad_bound (T : LevyTriple d) {a K : ℝ} (ha : 0 < a)
    (hQ : ∀ u ∈ cubeSet d a, levyQuadratic T u ≤ K) :
    ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂T.levy ≤
      ENNReal.ofReal ((min (a ^ 2) 1)⁻¹ * (K / (2 * cubeConst d))) := by
  rw [lintegral_min_enorm_eq_ofReal]
  have hM := integral_min_scaled_le_of_quad_bound T ha hQ
  have hpos : 0 < min (a ^ 2) 1 := lt_min (pow_pos ha 2) zero_lt_one
  have hle : ∀ x : EuclideanSpace ℝ (Fin d),
      min (‖x‖ ^ 2) 1 ≤ (min (a ^ 2) 1)⁻¹ * min (a ^ 2 * ‖x‖ ^ 2) 1 := by
    intro x
    have h := min_scaled_ge_min_mul_min (a := a) (t := ‖x‖ ^ 2) (sq_nonneg ‖x‖)
    have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hmul
    exact hmul
  have hInt : ∫ x, min (‖x‖ ^ 2) 1 ∂T.levy ≤
      (min (a ^ 2) 1)⁻¹ * ∫ x, min (a ^ 2 * ‖x‖ ^ 2) 1 ∂T.levy := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_min_norm_sq_levy T)
      ((integrable_min_scaled_levy T a).const_mul _) fun x => ?_
    exact hle x
  have hbound := hInt.trans (mul_le_mul_of_nonneg_left hM (inv_nonneg.mpr hpos.le))
  exact ENNReal.ofReal_le_ofReal hbound

/-- The `lintegral` bound on the scaled `min (a²‖x‖²) 1` from a uniform bound on `levyQuadratic`. -/
private lemma lintegral_min_scaled_enorm_le_of_quad_bound (T : LevyTriple d) {a K : ℝ}
    (ha : 0 < a) (hQ : ∀ u ∈ cubeSet d a, levyQuadratic T u ≤ K) :
    ∫⁻ x, ENNReal.ofReal (min (a ^ 2 * ‖x‖ ^ 2) 1) ∂T.levy ≤
      ENNReal.ofReal (K / (2 * cubeConst d)) := by
  rw [lintegral_min_scaled_eq_ofReal]
  exact ENNReal.ofReal_le_ofReal (integral_min_scaled_le_of_quad_bound T ha hQ)

/-- Tail bound for the Lévy measure from a uniform bound on `levyQuadratic` on a cube. -/
private lemma levy_tail_le_of_quad_bound (T : LevyTriple d) {a K R : ℝ}
    (ha : 0 < a) (hR : 1 ≤ a * R)
    (hQ : ∀ u ∈ cubeSet d a, levyQuadratic T u ≤ K) :
    T.levy {x | R < ‖x‖} ≤ ENNReal.ofReal (K / (2 * cubeConst d)) := by
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | R < ‖x‖} :=
    measurableSet_lt measurable_const (by fun_prop)
  have h1 : T.levy {x | R < ‖x‖} =
      ∫⁻ x in {x | R < ‖x‖}, (1 : ENNReal) ∂T.levy := by
    rw [setLIntegral_const, one_mul]
  rw [h1]
  have hmono : ∫⁻ x in {x | R < ‖x‖}, (1 : ENNReal) ∂T.levy ≤
      ∫⁻ x in {x | R < ‖x‖}, ENNReal.ofReal (min (a ^ 2 * ‖x‖ ^ 2) 1) ∂T.levy := by
    refine setLIntegral_mono' hmeas fun x hx => ?_
    have hx' : R < ‖x‖ := hx
    have hax : 1 < a * ‖x‖ := by
      calc (1 : ℝ) ≤ a * R := hR
        _ < a * ‖x‖ := mul_lt_mul_of_pos_left hx' ha
    have hmin : min (a ^ 2 * ‖x‖ ^ 2) 1 = 1 := by
      have hsq : (1 : ℝ) ≤ a ^ 2 * ‖x‖ ^ 2 := by
        have h0 : 0 ≤ a := ha.le
        nlinarith [hax, ha, norm_nonneg x]
      exact min_eq_right hsq
    simp [hmin]
  exact hmono.trans ((setLIntegral_le_lintegral _ _).trans
    (lintegral_min_scaled_enorm_le_of_quad_bound T ha hQ))

/-- [kallenberg2021], Theorem 7.7(ii), compactness step: the second moments `∫ (|x|² ∧ 1) dν_n`
are uniformly bounded for a weakly convergent sequence with exponential characteristic functions. -/
theorem exists_lintegral_min_le {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {T : ℕ → LevyTriple d}
    (hT : ∀ n u, charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u = cexp (levyExponent (T n) u))
    (hμ : Tendsto μ atTop (𝓝 μ₀)) :
    ∃ C : ℝ≥0, ∀ n, ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂(T n).levy ≤ C := by
  obtain ⟨r, hr, hQr⟩ := exists_radius_quad_le_of_tendsto hT hμ 1 zero_lt_one
  let a : ℝ := r / ((d : ℝ) + 1)
  have ha : 0 < a := by positivity
  have hQa : ∀ n, ∀ u ∈ cubeSet d a, levyQuadratic (T n) u ≤ 1 := by
    intro n u hu
    exact hQr n u (norm_lt_of_mem_cubeSet_scaled hr hu)
  let Creal : ℝ := (min (a ^ 2) 1)⁻¹ * (1 / (2 * cubeConst d))
  have hCreal_nonneg : 0 ≤ Creal := by
    have hpos : 0 < min (a ^ 2) 1 := lt_min (pow_pos ha 2) zero_lt_one
    have hc := cubeConst_pos d
    dsimp [Creal]
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (one_div_nonneg.mpr (by positivity))
  refine ⟨Real.toNNReal Creal, fun n => ?_⟩
  have h := lintegral_min_le_of_quad_bound (T n) ha (hQa n)
  have heq : ENNReal.ofReal ((min (a ^ 2) 1)⁻¹ * (1 / (2 * cubeConst d))) =
      (Real.toNNReal Creal : ENNReal) := by
    dsimp [Creal]
    rfl
  rw [heq] at h
  exact h

/-- [kallenberg2021], Theorem 7.7(ii), compactness step: the Lévy tail masses are uniformly small
as the radius tends to infinity. -/
theorem tendsto_iSup_levy_tail {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {T : ℕ → LevyTriple d}
    (hT : ∀ n u, charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u = cexp (levyExponent (T n) u))
    (hμ : Tendsto μ atTop (𝓝 μ₀)) :
    Tendsto (fun R : ℝ ↦ ⨆ n, (T n).levy {x | R < ‖x‖}) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact (not_lt_of_ge (bot_le : (0 : ℝ≥0∞) ≤ b) hb).elim
  · intro b hb
    obtain ⟨δ, hδ, hδb⟩ := exists_pos_real_ofReal_lt hb
    let η : ℝ := δ * cubeConst d
    have hη : 0 < η := mul_pos hδ (cubeConst_pos d)
    obtain ⟨r, hr, hQr⟩ := exists_radius_quad_le_of_tendsto hT hμ η hη
    let a : ℝ := r / ((d : ℝ) + 1)
    have ha : 0 < a := by positivity
    refine Filter.eventually_atTop.mpr ⟨a⁻¹, fun R hR => ?_⟩
    have hRpos : 1 ≤ a * R := by
      have hmul : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
      have hR' : a * a⁻¹ ≤ a * R := mul_le_mul_of_nonneg_left hR ha.le
      linarith
    have hall : ∀ n, (T n).levy {x | R < ‖x‖} ≤ ENNReal.ofReal (δ / 2) := by
      intro n
      have hQa : ∀ u ∈ cubeSet d a, levyQuadratic (T n) u ≤ η := by
        intro u hu
        exact hQr n u (norm_lt_of_mem_cubeSet_scaled hr hu)
      have h := levy_tail_le_of_quad_bound (T n) ha hRpos hQa
      have heq : η / (2 * cubeConst d) = δ / 2 := by
        dsimp [η]
        field_simp [(cubeConst_pos d).ne']
      rwa [heq] at h
    have hsup : (⨆ n, (T n).levy {x | R < ‖x‖}) ≤ ENNReal.ofReal (δ / 2) := iSup_le hall
    have hlt : ENNReal.ofReal (δ / 2) < b := by
      have hδ2 : ENNReal.ofReal (δ / 2) < ENNReal.ofReal δ :=
        (ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by linarith)
      exact hδ2.trans hδb
    exact lt_of_le_of_lt hsup hlt

/-- Tightness gives a ball on which each characteristic function is uniformly close to `1`. -/
private lemma exists_radius_charFun_close_of_tendsto
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ n u, ‖u‖ < r →
      ‖charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u - 1‖ < ε := by
  have hchar : ∀ u : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n => charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u) atTop
        (𝓝 (charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u)) :=
    ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hμ
  have htight : IsTightMeasureSet (Set.range fun n =>
      (μ n : Measure (EuclideanSpace ℝ (Fin d)))) :=
    isTightMeasureSet_of_tendsto_charFun
      (f := charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin d))))
      continuous_charFun.continuousAt hchar
  have hU := Kallenberg.uniformEquicontinuous_charFun_of_tight μ htight
  obtain ⟨δ, hδ, hδ'⟩ :=
    Metric.equicontinuousAt_iff.mp (hU.equicontinuous (0 : EuclideanSpace ℝ (Fin d))) ε hε
  refine ⟨δ, hδ, fun n u hu => ?_⟩
  have hdist : dist (charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u)
      (charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) 0) < ε := by
    have h := hδ' u (by simpa [Metric.mem_ball, dist_zero_right] using hu) n
    simpa [dist_comm] using h
  have h0 : charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) 0 = 1 := by
    simp [charFun_zero]
  simpa [h0, Complex.dist_eq] using hdist

/-- On a ball where `cexp (levyExponent T u)` stays close to `1`, the imaginary part of the
exponent stays in `(-π, π)` by connectedness. -/
private lemma abs_im_levyExponent_lt_pi_of_close (T : LevyTriple d) {r : ℝ} (_hr : 0 < r)
    (hclose : ∀ u, ‖u‖ < r → ‖cexp (levyExponent T u) - 1‖ ≤ 1 / 2)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ < r) :
    |(levyExponent T u).im| < Real.pi := by
  let g : ℝ → ℝ := fun t => (levyExponent T (t • u)).im
  have hg_cont : Continuous g := by
    have hcont : Continuous fun t : ℝ => levyExponent T (t • u) :=
      (continuous_levyExponent_local T).comp (continuous_id.smul continuous_const)
    exact Complex.imCLM.continuous.comp hcont
  have hno_cross : ∀ y : ℝ, Real.cos y = -1 → Real.sin y = 0 →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ y := by
    intro y hyc hys t ht hpi
    have htr : ‖t • u‖ < r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hle1 : t ≤ 1 := ht.2
      nlinarith [norm_nonneg u, hu, ht.1, hle1]
    have hc := hclose (t • u) htr
    have hre := Complex.exp_re (levyExponent T (t • u))
    have him := Complex.exp_im (levyExponent T (t • u))
    have hpi' : (levyExponent T (t • u)).im = y := hpi
    rw [hpi'] at hre him
    rw [hyc] at hre
    rw [hys] at him
    have hcexp : cexp (levyExponent T (t • u)) =
        -(((Real.exp (levyExponent T (t • u)).re : ℝ) : ℂ)) := by
      apply Complex.ext
      · rw [hre, Complex.neg_re, Complex.ofReal_re]; ring
      · rw [him, Complex.neg_im, Complex.ofReal_im]; ring
    rw [hcexp] at hc
    have hnorm : ‖-(((Real.exp (levyExponent T (t • u)).re : ℝ) : ℂ)) - 1‖ ≥ 1 := by
      have heq : -(((Real.exp (levyExponent T (t • u)).re : ℝ) : ℂ)) - 1 =
          -(((Real.exp (levyExponent T (t • u)).re + 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [heq, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ Real.exp (levyExponent T (t • u)).re + 1)]
      linarith [Real.exp_pos (levyExponent T (t • u)).re]
    linarith
  have hno_pi : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ Real.pi :=
    hno_cross Real.pi Real.cos_pi Real.sin_pi
  have hno_neg_pi : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ -Real.pi :=
    hno_cross (-Real.pi) (by simp [Real.cos_pi]) (by simp [Real.sin_pi])
  have hgIcc : ContinuousOn g (Set.Icc 0 1) := hg_cont.continuousOn
  have hg0 : g 0 = 0 := by simp [g, levyExponent_zero]
  have hlt1 : g 1 < Real.pi := by
    by_contra h
    have hge : Real.pi ≤ g 1 := not_lt.mp h
    have hmem : Real.pi ∈ Set.Icc (g 0) (g 1) := by
      rw [hg0]; exact ⟨Real.pi_pos.le, hge⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc zero_le_one hgIcc hmem
    exact hno_pi t ht hgt
  have hgt0 : -Real.pi < g 1 := by
    by_contra h
    have hle : g 1 ≤ -Real.pi := not_lt.mp h
    have hmem : -Real.pi ∈ Set.Icc (g 1) (g 0) := by
      rw [hg0]; exact ⟨hle, by linarith [Real.pi_pos]⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' zero_le_one hgIcc hmem
    exact hno_neg_pi t ht hgt
  simpa [g] using abs_lt.mpr ⟨hgt0, hlt1⟩

/-- On a ball where `cexp (levyExponent T u)` stays within `1/2` of `1`, the exponent itself is
uniformly bounded. -/
private lemma norm_levyExponent_le_of_close (T : LevyTriple d) {r : ℝ} (hr : 0 < r)
    (hclose : ∀ u, ‖u‖ < r → ‖cexp (levyExponent T u) - 1‖ ≤ 1 / 2)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ < r) :
    ‖levyExponent T u‖ ≤ 5 := by
  have hre_le : (levyExponent T u).re ≤ 0 := by
    rw [re_levyExponent_eq_quadratic]
    have := levyQuadratic_nonneg T u
    linarith
  have hre_ge : -1 ≤ (levyExponent T u).re := by
    by_contra h
    have hlt : (levyExponent T u).re < -1 := not_le.mp h
    have hnorm : ‖cexp (levyExponent T u)‖ < 1 / 2 := by
      rw [Complex.norm_exp]
      have := Real.exp_le_exp.mpr hlt.le
      linarith [Real.exp_neg_one_lt_half]
    have hc := hclose u hu
    have htri : (1 : ℝ) ≤ ‖cexp (levyExponent T u)‖ + ‖cexp (levyExponent T u) - 1‖ := by
      have h := norm_add_le ((1 : ℂ) - cexp (levyExponent T u)) (cexp (levyExponent T u))
      simpa [sub_add_cancel, norm_sub_rev, add_comm] using h
    linarith
  have him := abs_im_levyExponent_lt_pi_of_close T hr hclose hu
  have hnorm := Complex.norm_le_abs_re_add_abs_im (levyExponent T u)
  have habs_re : |(levyExponent T u).re| ≤ 1 := abs_le.mpr ⟨hre_ge, hre_le.trans zero_le_one⟩
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have : |(levyExponent T u).re| + |(levyExponent T u).im| < 5 := by
    have := abs_lt.mp him
    linarith
  linarith

/-- The covariance matrix of a characteristic triple is symmetric. -/
private lemma cov_symm (T : LevyTriple d) (i j : Fin d) : T.cov j i = T.cov i j := by
  have h := T.posSemidef.1.apply i j
  simpa [RCLike.star_def] using h

/-- A double-sum evaluation for a two-point perturbation of the coordinate basis. -/
private lemma sum_quad_basis (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) (s ε : ℝ) :
    ∑ k : Fin d, ∑ l : Fin d,
      (s * ((if k = i then (1 : ℝ) else 0) + ε * (if k = j then 1 else 0))) * A k l *
        (s * ((if l = i then (1 : ℝ) else 0) + ε * (if l = j then 1 else 0))) =
      s ^ 2 * (A i i + ε * A i j + ε * A j i + ε ^ 2 * A j j) := by
  have h1 : ∀ k l : Fin d,
      (s * ((if k = i then (1 : ℝ) else 0) + ε * (if k = j then 1 else 0))) * A k l *
        (s * ((if l = i then (1 : ℝ) else 0) + ε * (if l = j then 1 else 0))) =
      s ^ 2 * (((if k = i then (1 : ℝ) else 0) + ε * (if k = j then 1 else 0)) * A k l *
        ((if l = i then (1 : ℝ) else 0) + ε * (if l = j then 1 else 0))) := by
    intro k l; ring
  simp_rw [h1, ← Finset.mul_sum]
  congr 1
  simp only [add_mul, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul]
  simp_rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp
  ring

/-- The quadratic form on `s e_i + s e_j`. -/
private lemma quadraticForm_single_add (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) (s : ℝ) :
    quadraticForm A (s • (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ))) =
      s ^ 2 * (A i i + A i j + A j i + A j j) := by
  unfold quadraticForm
  have hcoord : ∀ k : Fin d,
      (s • (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ)) :
        EuclideanSpace ℝ (Fin d)) k =
        s * ((if k = i then (1 : ℝ) else 0) + (1 : ℝ) * (if k = j then 1 else 0)) := by
    intro k
    simp only [EuclideanSpace.single, PiLp.smul_apply, PiLp.add_apply, PiLp.single_apply,
      smul_eq_mul]
    split_ifs <;> ring
  simp_rw [hcoord]
  have := sum_quad_basis (d := d) A i j s 1
  simpa using this

/-- The quadratic form on `s e_i - s e_j`. -/
private lemma quadraticForm_single_sub (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) (s : ℝ) :
    quadraticForm A (s • (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ))) =
      s ^ 2 * (A i i - A i j - A j i + A j j) := by
  unfold quadraticForm
  have hcoord : ∀ k : Fin d,
      (s • (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)) :
        EuclideanSpace ℝ (Fin d)) k =
        s * ((if k = i then (1 : ℝ) else 0) + (-1 : ℝ) * (if k = j then 1 else 0)) := by
    intro k
    simp only [EuclideanSpace.single, PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply,
      smul_eq_mul]
    split_ifs <;> ring
  simp_rw [hcoord]
  have h := sum_quad_basis (d := d) A i j s (-1)
  rw [h]
  ring

/-- The norm of the coordinate vector `e_i`. -/
private lemma norm_single_one {d : ℕ} (i : Fin d) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [EuclideanSpace.single, PiLp.single_apply]
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]

/-- Uniform bound on the entries of `cov` for a weakly convergent exponential sequence. -/
private lemma exists_cov_bound_of_tendsto
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {T : ℕ → LevyTriple d}
    (hT : ∀ n u, charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u = cexp (levyExponent (T n) u))
    (hμ : Tendsto μ atTop (𝓝 μ₀)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n i j, |(T n).cov i j| ≤ C := by
  obtain ⟨r, hr, hQr⟩ := exists_radius_quad_le_of_tendsto hT hμ 1 zero_lt_one
  let t : ℝ := r / 4
  have ht : 0 < t := by positivity
  have h2t : 2 * t < r := by dsimp [t]; linarith
  let C : ℝ := 4 / r ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun n i j => ?_⟩
  let u1 : EuclideanSpace ℝ (Fin d) := t • (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ))
  let u2 : EuclideanSpace ℝ (Fin d) := t • (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ))
  have hnorm1 : ‖u1‖ < r := by
    calc
      ‖u1‖ ≤ t * ‖EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ)‖ := by
        simpa [Real.norm_eq_abs, abs_of_pos ht] using norm_smul_le t _
      _ ≤ t * (‖EuclideanSpace.single i (1 : ℝ)‖ + ‖EuclideanSpace.single j (1 : ℝ)‖) := by
          gcongr; exact norm_add_le _ _
      _ = 2 * t := by simp; ring
      _ < r := h2t
  have hnorm2 : ‖u2‖ < r := by
    calc
      ‖u2‖ ≤ t * ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)‖ := by
        simpa [Real.norm_eq_abs, abs_of_pos ht] using norm_smul_le t _
      _ ≤ t * (‖EuclideanSpace.single i (1 : ℝ)‖ + ‖EuclideanSpace.single j (1 : ℝ)‖) := by
          gcongr; exact norm_sub_le _ _
      _ = 2 * t := by simp; ring
      _ < r := h2t
  have hq1_nonneg : 0 ≤ quadraticForm (T n).cov u1 :=
    quadraticForm_nonneg (A := (T n).cov) (T n).posSemidef u1
  have hq2_nonneg : 0 ≤ quadraticForm (T n).cov u2 :=
    quadraticForm_nonneg (A := (T n).cov) (T n).posSemidef u2
  have hq1_le : quadraticForm (T n).cov u1 ≤ 1 := by
    have hQ := hQr n u1 hnorm1
    rw [levyQuadratic_eq_quadraticForm_add] at hQ
    have hint : 0 ≤ 2 * ∫ x, (1 - Real.cos (⟪u1, x⟫)) ∂(T n).levy := by
      refine mul_nonneg (by norm_num) ?_
      exact integral_nonneg fun x => sub_nonneg.mpr (Real.cos_le_one _)
    linarith
  have hq2_le : quadraticForm (T n).cov u2 ≤ 1 := by
    have hQ := hQr n u2 hnorm2
    rw [levyQuadratic_eq_quadraticForm_add] at hQ
    have hint : 0 ≤ 2 * ∫ x, (1 - Real.cos (⟪u2, x⟫)) ∂(T n).levy := by
      refine mul_nonneg (by norm_num) ?_
      exact integral_nonneg fun x => sub_nonneg.mpr (Real.cos_le_one _)
    linarith
  have hq1 : quadraticForm (T n).cov u1 =
      t ^ 2 * ((T n).cov i i + (T n).cov i j + (T n).cov j i + (T n).cov j j) :=
    quadraticForm_single_add (T n).cov i j t
  have hq2 : quadraticForm (T n).cov u2 =
      t ^ 2 * ((T n).cov i i - (T n).cov i j - (T n).cov j i + (T n).cov j j) :=
    quadraticForm_single_sub (T n).cov i j t
  have hdiff : quadraticForm (T n).cov u1 - quadraticForm (T n).cov u2 =
      4 * t ^ 2 * (T n).cov i j := by
    rw [hq1, hq2, cov_symm (T n) i j]
    ring
  have habs_diff : |quadraticForm (T n).cov u1 - quadraticForm (T n).cov u2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have habs_cov : |4 * t ^ 2 * (T n).cov i j| ≤ 1 := by
    rw [← hdiff]; exact habs_diff
  have htpos : 0 < 4 * t ^ 2 := by positivity
  calc
    |(T n).cov i j| = |4 * t ^ 2 * (T n).cov i j| / (4 * t ^ 2) := by
      rw [abs_mul, abs_of_pos htpos]
      field_simp [htpos.ne']
    _ ≤ 1 / (4 * t ^ 2) := by
      gcongr
    _ = 4 / r ^ 2 := by
      dsimp [t]
      field_simp [hr.ne']

/-- Convert a uniform `lintegral` bound on `min (‖x‖ₑ²) 1` to a real integral bound. -/
private lemma real_integral_min_le_of_lintegral_le (T : LevyTriple d) {C : ℝ≥0}
    (hC : ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂T.levy ≤ C) :
    ∫ x, min (‖x‖ ^ 2) 1 ∂T.levy ≤ C.toReal := by
  rw [lintegral_min_enorm_eq_ofReal] at hC
  exact (ENNReal.ofReal_le_coe).mp hC

/-- Bound the integral of `x_i x_j` over the ball `‖x‖ ≤ h` by the `min (‖x‖²) 1` integral. -/
private lemma abs_setIntegral_xi_mul_xj_le (T : LevyTriple d) {h : ℝ} (hh : 0 < h)
    (i j : Fin d) (C : ℝ)
    (hC : ∫ x, min (‖x‖ ^ 2) 1 ∂T.levy ≤ C) :
    |∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, x i * x j ∂T.levy| ≤
      max 1 (h ^ 2) * C := by
  have hM : 0 ≤ ∫ x, min (‖x‖ ^ 2) 1 ∂T.levy :=
    integral_nonneg fun x => le_min (sq_nonneg _) zero_le_one
  have hC_nonneg : 0 ≤ C := le_trans hM hC
  have hmax : 0 ≤ max 1 (h ^ 2) := by positivity
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} :=
    measurableSet_le (by fun_prop) measurable_const
  have hcoord : ∀ x : EuclideanSpace ℝ (Fin d), |x i * x j| ≤ ‖x‖ ^ 2 := by
    intro x
    have hi : |x i| ≤ ‖x‖ := by
      have := PiLp.norm_apply_le (p := 2) (β := fun _ : Fin d => ℝ) x i
      simpa [Real.norm_eq_abs] using this
    have hj : |x j| ≤ ‖x‖ := by
      have := PiLp.norm_apply_le (p := 2) (β := fun _ : Fin d => ℝ) x j
      simpa [Real.norm_eq_abs] using this
    rw [abs_mul]
    nlinarith [abs_nonneg (x i), abs_nonneg (x j)]
  have hbound_ball : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ h →
      ‖x i * x j‖ ≤ max 1 (h ^ 2) * min (‖x‖ ^ 2) 1 := by
    intro x hx
    rw [Real.norm_eq_abs]
    rcases le_or_gt (‖x‖ ^ 2) 1 with hxle | hxgt
    · rw [min_eq_left hxle]
      have hle : |x i * x j| ≤ max 1 (h ^ 2) * ‖x‖ ^ 2 := by
        calc |x i * x j| ≤ ‖x‖ ^ 2 := hcoord x
          _ = 1 * ‖x‖ ^ 2 := by ring
          _ ≤ max 1 (h ^ 2) * ‖x‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      exact hle
    · rw [min_eq_right hxgt.le, mul_one]
      have hnorm_sq_le : ‖x‖ ^ 2 ≤ h ^ 2 := by
        have hsq : |‖x‖| ≤ |h| := by
          rw [abs_of_nonneg (norm_nonneg x), abs_of_pos hh]
          exact hx
        have := pow_le_pow_left₀ (abs_nonneg ‖x‖) hsq 2
        simpa [sq_abs] using this
      exact (hcoord x).trans (hnorm_sq_le.trans (le_max_right _ _))
  have hbound_ind : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖{x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator (fun x => x i * x j) x‖ ≤
        max 1 (h ^ 2) * min (‖x‖ ^ 2) 1 := by
    intro x
    by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}
    · rw [Set.indicator_of_mem hx]
      exact hbound_ball x (by simpa using hx)
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact mul_nonneg hmax (le_min (sq_nonneg _) zero_le_one)
  have hbase := integrable_min_norm_sq_levy T
  have hdom_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      max 1 (h ^ 2) * min (‖x‖ ^ 2) 1) T.levy := hbase.const_mul _
  have hind_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator (fun x => x i * x j) x) T.levy := by
    refine Integrable.mono' hdom_int ?_ (Filter.Eventually.of_forall hbound_ind)
    exact AEStronglyMeasurable.indicator (by fun_prop) hmeas
  calc
    |∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, x i * x j ∂T.levy|
        = |∫ x, {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator
            (fun x => x i * x j) x ∂T.levy| := by rw [integral_indicator hmeas]
    _ ≤ ∫ x, ‖{x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator
            (fun x => x i * x j) x‖ ∂T.levy := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun x : EuclideanSpace ℝ (Fin d) =>
              {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator (fun x => x i * x j) x)
    _ ≤ ∫ x, max 1 (h ^ 2) * min (‖x‖ ^ 2) 1 ∂T.levy := by
          refine integral_mono hind_int.norm hdom_int fun x => ?_
          exact hbound_ind x
    _ = max 1 (h ^ 2) * ∫ x, min (‖x‖ ^ 2) 1 ∂T.levy := by rw [integral_const_mul]
    _ ≤ max 1 (h ^ 2) * C := mul_le_mul_of_nonneg_left hC hmax

/-- Measurability of an annular set defined by the norm. -/
private lemma measurableSet_norm_annulus (d : ℕ) (a b : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin d) | a < ‖x‖ ∧ ‖x‖ ≤ b} :=
  (measurableSet_lt measurable_const
    (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin d) => ‖x‖)).inter
  (measurableSet_le (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin d) => ‖x‖)
    measurable_const)

/-- The truncated Lévy–Khinchin integrand with cutoff `h`. -/
private noncomputable def truncIntegrand (d : ℕ) (h : ℝ) (u x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  levyIntegrand d u x + (⟪u, x⟫ : ℂ) * I *
    (({x | ‖x‖ ≤ 1}.indicator (fun _ => (1 : ℂ)) x) -
      ({x | ‖x‖ ≤ h}.indicator (fun _ => (1 : ℂ)) x))

/-- Pointwise form of `truncIntegrand`. -/
private lemma truncIntegrand_eq (h : ℝ) (u x : EuclideanSpace ℝ (Fin d)) :
    truncIntegrand d h u x = cexp (⟪u, x⟫ * I) - 1 -
      {x | ‖x‖ ≤ h}.indicator (fun x ↦ (⟪u, x⟫ : ℂ) * I) x := by
  unfold truncIntegrand levyIntegrand
  by_cases hx1 : ‖x‖ ≤ 1 <;> by_cases hxh : ‖x‖ ≤ h <;>
    simp [Set.indicator, hx1, hxh, mul_one, mul_zero]
  all_goals ring

/-- For positive `h`, the difference of the two ball indicators is supported on the two annuli. -/
private lemma indicator_ball_diff (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}.indicator (fun _ => (1 : ℝ)) x) -
      ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator (fun _ => (1 : ℝ)) x) =
    ({x : EuclideanSpace ℝ (Fin d) | h < ‖x‖ ∧ ‖x‖ ≤ 1}.indicator (fun _ => (1 : ℝ)) x) -
      ({x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ h}.indicator (fun _ => (1 : ℝ)) x) := by
  by_cases hx1 : ‖x‖ ≤ 1
  · by_cases hxh : ‖x‖ ≤ h
    · have hnh : ¬ h < ‖x‖ := not_lt_of_ge hxh
      have hn1 : ¬ 1 < ‖x‖ := not_lt_of_ge hx1
      simp [Set.indicator, hx1, hxh, hnh, hn1]
    · have hhx : h < ‖x‖ := not_le.mp hxh
      have hn1 : ¬ 1 < ‖x‖ := not_lt_of_ge hx1
      simp [Set.indicator, hx1, hxh, hhx, hn1]
  · have hx1' : 1 < ‖x‖ := not_le.mp hx1
    by_cases hxh : ‖x‖ ≤ h
    · have hnh : ¬ h < ‖x‖ := not_lt_of_ge hxh
      simp [Set.indicator, hx1, hxh, hx1', hnh]
    · have hhx : h < ‖x‖ := not_le.mp hxh
      simp [Set.indicator, hx1, hxh, hx1', hhx]

/-- Complex-valued indicator of a set with value `1`. -/
private lemma indicator_one_complex {E : Type*} (s : Set E) (x : E) :
    s.indicator (fun _ => (1 : ℂ)) x = ((s.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ) := by
  by_cases hx : x ∈ s <;> simp [Set.indicator, hx]

/-- Indicator of a coordinate function. -/
private lemma indicator_complex_coord {d : ℕ} (s : Set (EuclideanSpace ℝ (Fin d)))
    (u x : EuclideanSpace ℝ (Fin d)) :
    s.indicator (fun x => (⟪u, x⟫ : ℂ) * I) x =
      ((⟪u, x⟫ : ℂ) * I) * ((s.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ) := by
  by_cases hx : x ∈ s <;> simp [Set.indicator, hx]

/-- Indicator of a real coordinate function. -/
private lemma indicator_real_coord {d : ℕ} (s : Set (EuclideanSpace ℝ (Fin d)))
    (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    s.indicator (fun x => x j) x = x j * s.indicator (fun _ => (1 : ℝ)) x := by
  by_cases hx : x ∈ s <;> simp [Set.indicator, hx]

/-- A bounded measurable function supported on an annulus of a Lévy measure is integrable. -/
private lemma integrable_indicator_annulus (T : LevyTriple d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hAmeas : MeasurableSet A) {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ x ∈ A, δ ≤ ‖x‖) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hfmeas : AEStronglyMeasurable f T.levy) {M : ℝ} (hM : ∀ x ∈ A, ‖f x‖ ≤ M) :
    Integrable (A.indicator f) T.levy := by
  have hfin : IsFiniteMeasure (T.levy.restrict A) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hA).trans_lt (levyMeasure_mem_off_zero_le T.isLevyMeasure hδ)
  have hfA : Integrable f (T.levy.restrict A) := by
    refine Integrable.of_bound (hfmeas.mono_measure Measure.restrict_le_self) M ?_
    filter_upwards [ae_restrict_mem hAmeas] with x hx
    exact hM x hx
  exact IntegrableOn.integrable_indicator (show IntegrableOn f A T.levy from hfA) hAmeas

/-- Integrability of `truncIntegrand`. -/
private lemma integrable_truncIntegrand (T : LevyTriple d) (h : ℝ) (hh : 0 < h)
    (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (truncIntegrand d h u) T.levy := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | h < ‖x‖ ∧ ‖x‖ ≤ 1}
  let B : Set (EuclideanSpace ℝ (Fin d)) := {x | 1 < ‖x‖ ∧ ‖x‖ ≤ h}
  have hAmeas : MeasurableSet A := by
    simpa [A] using measurableSet_norm_annulus d h 1
  have hBmeas : MeasurableSet B := by
    simpa [B] using measurableSet_norm_annulus d 1 h
  have hdiff : truncIntegrand d h u = levyIntegrand d u +
      (A.indicator (fun x ↦ (⟪u, x⟫ : ℂ) * I) - B.indicator (fun x ↦ (⟪u, x⟫ : ℂ) * I)) := by
    funext x
    dsimp [truncIntegrand]
    have hcast : (({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ) -
        (({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ) =
        (({x : EuclideanSpace ℝ (Fin d) | h < ‖x‖ ∧ ‖x‖ ≤ 1}.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ) -
        (({x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ h}.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ) := by
      exact_mod_cast indicator_ball_diff (d := d) h x
    rw [indicator_one_complex, indicator_one_complex]
    rw [indicator_complex_coord (s := A) u x, indicator_complex_coord (s := B) u x]
    dsimp [A, B] at hcast ⊢
    rw [hcast]
    ring
  have hAint : Integrable (A.indicator (fun x : EuclideanSpace ℝ (Fin d) ↦ (⟪u, x⟫ : ℂ) * I)) T.levy := by
    refine integrable_indicator_annulus (M := ‖u‖) T hAmeas hh (fun x hx => hx.1.le) ?_ ?_
    · have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) => (⟪u, x⟫ : ℂ) * I :=
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul continuous_const
      exact hcont.aestronglyMeasurable
    · intro x hx
      have hinner : |⟪u, x⟫| ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
      have hx1 : ‖x‖ ≤ 1 := hx.2
      have hmul : ‖u‖ * ‖x‖ ≤ ‖u‖ := by nlinarith [norm_nonneg u]
      simpa [norm_mul, Complex.norm_I] using hinner.trans hmul
  have hBint : Integrable (B.indicator (fun x : EuclideanSpace ℝ (Fin d) ↦ (⟪u, x⟫ : ℂ) * I)) T.levy := by
    refine integrable_indicator_annulus (M := ‖u‖ * h) T hBmeas zero_lt_one (fun x hx => hx.1.le) ?_ ?_
    · have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) => (⟪u, x⟫ : ℂ) * I :=
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul continuous_const
      exact hcont.aestronglyMeasurable
    · intro x hx
      have hinner : |⟪u, x⟫| ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
      have hxh : ‖x‖ ≤ h := hx.2
      have hmul : ‖u‖ * ‖x‖ ≤ ‖u‖ * h := by
        exact mul_le_mul_of_nonneg_left hxh (norm_nonneg u)
      simpa [norm_mul, Complex.norm_I] using hinner.trans hmul
  rw [hdiff]
  exact (integrable_levyIntegrand T u).add (hAint.sub hBint)

/-- The inner product with `s e_j`. -/
private lemma inner_smul_single_left {d : ℕ} (j : Fin d) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪s • EuclideanSpace.single j (1 : ℝ), v⟫ = s * v j := by
  rw [PiLp.inner_apply]
  simp only [PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul,
    RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_eq_single j]
  · simp; ring
  · intro b _ hb; simp [hb]
  · intro hj; exact (hj (Finset.mem_univ _)).elim

/-- Coordinate of a Bochner integral of the identity. -/
private lemma coord_integral {d : ℕ} (j : Fin d) {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {s : Set (EuclideanSpace ℝ (Fin d))}
    (hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => x) s ν) :
    (∫ x in s, x ∂ν) j = ∫ x in s, x j ∂ν := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) j
  have h := L.integral_comp_comm hint
  have hL : ∀ x : EuclideanSpace ℝ (Fin d), L x = x j := by
    intro x
    rfl
  simpa [hL] using h.symm

/-- The identity map is integrable on a bounded annulus away from the origin. -/
private lemma integrableOn_id_annulus (T : LevyTriple d) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hAmeas : MeasurableSet A) {δ R : ℝ} (hδ : 0 < δ)
    (hA : ∀ x ∈ A, δ ≤ ‖x‖ ∧ ‖x‖ ≤ R) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => x) A T.levy := by
  have hfin : IsFiniteMeasure (T.levy.restrict A) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (fun x hx => (hA x hx).1)).trans_lt (levyMeasure_mem_off_zero_le T.isLevyMeasure hδ)
  refine Integrable.of_bound (by fun_prop) R ?_
  filter_upwards [ae_restrict_mem hAmeas] with x hx
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)] using (hA x hx).2

/-- A coordinate is integrable on a bounded annulus away from the origin. -/
private lemma integrableOn_coord_annulus (T : LevyTriple d) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hAmeas : MeasurableSet A) {δ R : ℝ} (hδ : 0 < δ)
    (hA : ∀ x ∈ A, δ ≤ ‖x‖ ∧ ‖x‖ ≤ R) (j : Fin d) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => x j) A T.levy := by
  have hfin : IsFiniteMeasure (T.levy.restrict A) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (fun x hx => (hA x hx).1)).trans_lt (levyMeasure_mem_off_zero_le T.isLevyMeasure hδ)
  refine Integrable.of_bound (by fun_prop) R ?_
  filter_upwards [ae_restrict_mem hAmeas] with x hx
  have hxj : |x j| ≤ ‖x‖ := by
    have := PiLp.norm_apply_le (p := 2) (β := fun _ : Fin d => ℝ) x j
    simpa [Real.norm_eq_abs] using this
  rw [Real.norm_eq_abs]
  exact hxj.trans (hA x hx).2

/-- A coordinate formula for `truncDrift`. -/
private lemma truncDrift_coord (T : LevyTriple d) (h : ℝ) (hh : 0 < h) (j : Fin d) :
    (T.truncDrift h) j = T.drift j -
      ∫ x in {x : EuclideanSpace ℝ (Fin d) | h < ‖x‖ ∧ ‖x‖ ≤ 1}, x j ∂T.levy +
      ∫ x in {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ h}, x j ∂T.levy := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | h < ‖x‖ ∧ ‖x‖ ≤ 1}
  let B : Set (EuclideanSpace ℝ (Fin d)) := {x | 1 < ‖x‖ ∧ ‖x‖ ≤ h}
  have hAmeas : MeasurableSet A := by
    simpa [A] using measurableSet_norm_annulus d h 1
  have hBmeas : MeasurableSet B := by
    simpa [B] using measurableSet_norm_annulus d 1 h
  have hAint := integrableOn_id_annulus T hAmeas hh (fun x hx => ⟨hx.1.le, hx.2⟩)
  have hBint := integrableOn_id_annulus T hBmeas zero_lt_one (fun x hx => ⟨hx.1.le, hx.2⟩)
  have hAcoord := coord_integral j hAint
  have hBcoord := coord_integral j hBint
  unfold LevyTriple.truncDrift
  rw [PiLp.add_apply (fun _ : Fin d => ℝ), PiLp.sub_apply (fun _ : Fin d => ℝ), hAcoord, hBcoord]

/-- Imaginary part of `cexp (i t) - 1 - i t`. -/
private lemma im_cexp_sub_one_sub_id (t : ℝ) :
    (cexp ((t : ℂ) * I) - 1 - (t : ℂ) * I).im = Real.sin t - t := by
  simp [Complex.exp_ofReal_mul_I_im]

/-- Imaginary part of `cexp (i t) - 1`. -/
private lemma im_cexp_sub_one (t : ℝ) :
    (cexp ((t : ℂ) * I) - 1).im = Real.sin t := by
  simp [Complex.exp_ofReal_mul_I_im]

/-- The imaginary part of `levyExponent` at `s e_j`. -/
private lemma levyExponent_im_single (T : LevyTriple d) (j : Fin d) (s : ℝ) :
    (levyExponent T (s • EuclideanSpace.single j (1 : ℝ))).im =
      s * T.drift j + ∫ x, (Real.sin (s * x j) -
        s * x j * ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}.indicator (fun _ => (1 : ℝ)) x))
        ∂T.levy := by
  let u : EuclideanSpace ℝ (Fin d) := s • EuclideanSpace.single j (1 : ℝ)
  have hint := integrable_levyIntegrand T u
  have him_int : (∫ x, levyIntegrand d u x ∂T.levy).im =
      ∫ x, (Real.sin (s * x j) -
        s * x j * ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}.indicator (fun _ => (1 : ℝ)) x))
        ∂T.levy := by
    have hh := integral_im hint
    rw [← RCLike.im_to_complex, ← hh]
    simp only [RCLike.im_to_complex]
    congr with x
    unfold levyIntegrand
    have hinner : ⟪u, x⟫ = s * x j := inner_smul_single_left j s x
    by_cases hx : ‖x‖ ≤ 1
    · rw [Set.indicator_of_mem (show x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1} from hx),
        Set.indicator_of_mem (show x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1} from hx)]
      rw [hinner, im_cexp_sub_one_sub_id]
      simp
    · rw [Set.indicator_of_notMem (show x ∉ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1} from hx),
        Set.indicator_of_notMem (show x ∉ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1} from hx)]
      rw [hinner, sub_zero, im_cexp_sub_one]
      simp
  have hdef : levyExponent T u = (⟪u, T.drift⟫ : ℂ) * I -
      (↑(∑ i, ∑ j', u i * T.cov i j' * u j' : ℝ) / 2 : ℂ) +
      ∫ x, levyIntegrand d u x ∂T.levy := rfl
  rw [hdef, Complex.add_im, Complex.sub_im]
  have h1 : ((⟪u, T.drift⟫ : ℂ) * I).im = s * T.drift j := by
    have hinner := inner_smul_single_left j s T.drift
    rw [show (⟪u, T.drift⟫ : ℂ) = (s * T.drift j : ℝ) by exact_mod_cast hinner]
    simp
  have h2 : ((↑(∑ i, ∑ j', u i * T.cov i j' * u j' : ℝ) / 2 : ℂ)).im = 0 := by simp
  rw [h1, h2, him_int]
  simp

/-- Integrability of `sin (s x_j) - s x_j 1_{‖x‖ ≤ h}` against a Lévy measure. -/
private lemma integrable_sin_trunc (T : LevyTriple d) (h : ℝ) (hh : 0 < h)
    (j : Fin d) (s : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => Real.sin (s * x j) -
      s * x j * ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator (fun _ => (1 : ℝ)) x))
      T.levy := by
  have hint := integrable_truncIntegrand T h hh (s • EuclideanSpace.single j (1 : ℝ))
  have him := hint.im
  refine him.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  simp only [RCLike.im_to_complex]
  rw [truncIntegrand_eq]
  have hinner : ⟪s • EuclideanSpace.single j (1 : ℝ), x⟫ = s * x j :=
    inner_smul_single_left j s x
  by_cases hx : ‖x‖ ≤ h
  · rw [Set.indicator_of_mem (show x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} from hx),
      Set.indicator_of_mem (show x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} from hx)]
    rw [hinner, im_cexp_sub_one_sub_id]
    simp
  · rw [Set.indicator_of_notMem (show x ∉ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} from hx),
      Set.indicator_of_notMem (show x ∉ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} from hx)]
    rw [hinner, sub_zero, im_cexp_sub_one]
    simp

/-- Integral relation between the two cutoffs at `1` and at `h`. -/
private lemma integral_sin_cutoff_diff (T : LevyTriple d) (h : ℝ) (hh : 0 < h)
    (j : Fin d) (s : ℝ) :
    ∫ x, (Real.sin (s * x j) -
        s * x j * ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}.indicator (fun _ => (1 : ℝ)) x))
        ∂T.levy =
      ∫ x, (Real.sin (s * x j) -
          s * x j * ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator (fun _ => (1 : ℝ)) x))
          ∂T.levy -
        s * ∫ x in {x : EuclideanSpace ℝ (Fin d) | h < ‖x‖ ∧ ‖x‖ ≤ 1}, x j ∂T.levy +
        s * ∫ x in {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ h}, x j ∂T.levy := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | h < ‖x‖ ∧ ‖x‖ ≤ 1}
  let B : Set (EuclideanSpace ℝ (Fin d)) := {x | 1 < ‖x‖ ∧ ‖x‖ ≤ h}
  have hAmeas : MeasurableSet A := by
    simpa [A] using measurableSet_norm_annulus d h 1
  have hBmeas : MeasurableSet B := by
    simpa [B] using measurableSet_norm_annulus d 1 h
  have hf1 := integrable_sin_trunc T 1 zero_lt_one j s
  have hfh := integrable_sin_trunc T h hh j s
  have hAint : Integrable (A.indicator (fun x : EuclideanSpace ℝ (Fin d) => x j)) T.levy := by
    have hcoord := integrableOn_coord_annulus T hAmeas hh (fun x hx => ⟨hx.1.le, hx.2⟩) j
    exact hcoord.integrable_indicator hAmeas
  have hBint : Integrable (B.indicator (fun x : EuclideanSpace ℝ (Fin d) => x j)) T.levy := by
    have hcoord := integrableOn_coord_annulus T hBmeas zero_lt_one (fun x hx => ⟨hx.1.le, hx.2⟩) j
    exact hcoord.integrable_indicator hBmeas
  have hdiff : (fun x : EuclideanSpace ℝ (Fin d) => Real.sin (s * x j) -
        s * x j * ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}.indicator (fun _ => (1 : ℝ)) x)) =
      (fun x : EuclideanSpace ℝ (Fin d) => Real.sin (s * x j) -
          s * x j * ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator (fun _ => (1 : ℝ)) x)) +
        (fun x : EuclideanSpace ℝ (Fin d) =>
          -s * A.indicator (fun x => x j) x + s * B.indicator (fun x => x j) x) := by
    funext x
    simp only [Pi.add_apply]
    have hcast := indicator_ball_diff (d := d) h x
    have hA := indicator_real_coord (s := A) j x
    have hB := indicator_real_coord (s := B) j x
    dsimp [A, B] at hA hB hcast ⊢
    rw [hA, hB]
    linear_combination (-s * x j) * hcast
  have hAint' : Integrable (fun x : EuclideanSpace ℝ (Fin d) => -s * A.indicator (fun x => x j) x) T.levy :=
    hAint.const_mul (-s)
  have hBint' : Integrable (fun x : EuclideanSpace ℝ (Fin d) => s * B.indicator (fun x => x j) x) T.levy :=
    hBint.const_mul s
  have hrw : ∫ x, (Real.sin (s * x j) -
        s * x j * ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}.indicator (fun _ => (1 : ℝ)) x))
        ∂T.levy =
      ∫ x, (Real.sin (s * x j) -
          s * x j * ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator (fun _ => (1 : ℝ)) x))
          ∂T.levy +
        ∫ x, (-s * A.indicator (fun x => x j) x + s * B.indicator (fun x => x j) x) ∂T.levy := by
    let f1 : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
      Real.sin (s * x j) - s * x j * ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}.indicator (fun _ => (1 : ℝ)) x)
    let fh : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
      Real.sin (s * x j) - s * x j * ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator (fun _ => (1 : ℝ)) x)
    have hsub := integral_sub (f := f1) (g := fh) hf1 hfh
    have hcongr : ∫ x, (f1 x - fh x) ∂T.levy =
        ∫ x, (-s * A.indicator (fun x => x j) x + s * B.indicator (fun x => x j) x) ∂T.levy := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      have hx := congrFun hdiff x
      dsimp [f1, fh] at hx ⊢
      linarith
    have hlin : (∫ x, f1 x ∂T.levy) = (∫ x, fh x ∂T.levy) +
        ∫ x, (-s * A.indicator (fun x => x j) x + s * B.indicator (fun x => x j) x) ∂T.levy := by
      linarith
    simpa [f1, fh] using hlin
  rw [hrw, integral_add hAint' hBint', integral_const_mul, integral_const_mul,
    integral_indicator hAmeas, integral_indicator hBmeas]
  ring

/-- The imaginary part of `levyExponent` at `s e_j`, expressed with `truncDrift h`. -/
private lemma levyExponent_im_single_trunc (T : LevyTriple d) (h : ℝ) (hh : 0 < h)
    (j : Fin d) (s : ℝ) :
    (levyExponent T (s • EuclideanSpace.single j (1 : ℝ))).im =
      s * (T.truncDrift h) j +
        ∫ x, (Real.sin (s * x j) -
          s * x j * ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator (fun _ => (1 : ℝ)) x))
          ∂T.levy := by
  rw [levyExponent_im_single T j s, integral_sin_cutoff_diff T h hh j s, truncDrift_coord T h hh j]
  ring

/-- Pointwise bound for the imaginary part of the truncated integrand. -/
private lemma abs_sin_trunc_le (s h : ℝ) (hs : 0 < s) (hh : 0 < h) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    |Real.sin (s * x j) -
        s * x j * ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator (fun _ => (1 : ℝ)) x)| ≤
      (1 + s * h + s / h + s ^ 3 / 6) * min (‖x‖ ^ 2) 1 := by
  let C : ℝ := 1 + s * h + s / h + s ^ 3 / 6
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hxj : |x j| ≤ ‖x‖ := by
    have := PiLp.norm_apply_le (p := 2) (β := fun _ : Fin d => ℝ) x j
    simpa [Real.norm_eq_abs] using this
  by_cases hx1 : ‖x‖ ≤ 1
  · have hx1sq : ‖x‖ ^ 2 ≤ 1 := by simpa [sq_le_one_iff_abs_le_one, abs_of_nonneg (norm_nonneg x)] using hx1
    by_cases hxh : ‖x‖ ≤ h
    · rw [Set.indicator_of_mem (show x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} from hxh), mul_one, min_eq_left hx1sq]
      have hsub : |Real.sin (s * x j) - s * x j| ≤ |s * x j| ^ 3 / 6 := by
        rw [abs_sub_comm]; exact Real.abs_sub_sin_le _
      have hstep1 : |s * x j| ^ 3 / 6 ≤ (s ^ 3 / 6) * ‖x‖ ^ 3 := by
        have habs : |s * x j| = s * |x j| := by rw [abs_mul, abs_of_pos hs]
        rw [habs]
        have hle : s * |x j| ≤ s * ‖x‖ := mul_le_mul_of_nonneg_left hxj hs.le
        have hpow : (s * |x j|) ^ 3 ≤ (s * ‖x‖) ^ 3 := by
          exact pow_le_pow_left₀ (by positivity) hle 3
        nlinarith [hpow]
      have hstep2 : (s ^ 3 / 6) * ‖x‖ ^ 3 ≤ (s ^ 3 / 6) * ‖x‖ ^ 2 := by
        have : ‖x‖ ^ 3 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x, hx1]
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have hstep3 : s ^ 3 / 6 ≤ C := by
        dsimp [C]
        have hnon : 0 ≤ s * h + s / h := by positivity
        linarith
      have hstep4 : (s ^ 3 / 6) * ‖x‖ ^ 2 ≤ C * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hstep3 (sq_nonneg _)
      exact hsub.trans (hstep1.trans (hstep2.trans hstep4))
    · have hhx : h < ‖x‖ := not_le.mp hxh
      rw [Set.indicator_of_notMem (show x ∉ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} from hxh), mul_zero, sub_zero, min_eq_left hx1sq]
      have hsin : |Real.sin (s * x j)| ≤ s * ‖x‖ := by
        calc |Real.sin (s * x j)| ≤ |s * x j| := Real.abs_sin_le_abs
          _ = s * |x j| := by rw [abs_mul, abs_of_pos hs]
          _ ≤ s * ‖x‖ := mul_le_mul_of_nonneg_left hxj hs.le
      have hle1 : s * ‖x‖ ≤ (s / h) * ‖x‖ ^ 2 := by
        have hpos : 0 < ‖x‖ := by linarith
        have h1 : s * ‖x‖ = (s / h) * (h * ‖x‖) := by field_simp [hh.ne']
        have h2 : h * ‖x‖ ≤ ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right hhx.le (norm_nonneg x)
        have h3 : (s / h) * (h * ‖x‖) ≤ (s / h) * (‖x‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        nlinarith
      have hCge : s / h ≤ C := by
        dsimp [C]
        have hnon : 0 ≤ s * h + s ^ 3 / 6 := by positivity
        linarith
      have h4 : (s / h) * ‖x‖ ^ 2 ≤ C * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hCge (sq_nonneg _)
      exact hsin.trans (hle1.trans h4)
  · have hx1' : 1 < ‖x‖ := not_le.mp hx1
    have hmin : min (‖x‖ ^ 2) 1 = 1 := min_eq_right (by nlinarith [norm_nonneg x])
    rw [hmin, mul_one]
    by_cases hxh : ‖x‖ ≤ h
    · rw [Set.indicator_of_mem (show x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} from hxh), mul_one]
      have hsub : |Real.sin (s * x j) - s * x j| ≤ 1 + s * ‖x‖ := by
        calc |Real.sin (s * x j) - s * x j| ≤ |Real.sin (s * x j)| + |s * x j| := abs_sub _ _
          _ ≤ 1 + s * ‖x‖ := by
            gcongr
            · exact Real.abs_sin_le_one _
            · rw [abs_mul, abs_of_pos hs]; exact mul_le_mul_of_nonneg_left hxj hs.le
      have hle : 1 + s * ‖x‖ ≤ C := by
        dsimp [C]
        have hsh : s * ‖x‖ ≤ s * h := mul_le_mul_of_nonneg_left hxh hs.le
        have hnon : 0 ≤ s / h + s ^ 3 / 6 := by positivity
        linarith
      exact hsub.trans hle
    · rw [Set.indicator_of_notMem (show x ∉ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} from hxh), mul_zero, sub_zero]
      have hsin : |Real.sin (s * x j)| ≤ 1 := Real.abs_sin_le_one _
      have hCge : 1 ≤ C := by
        dsimp [C]
        have hnon : 0 ≤ s * h + s / h + s ^ 3 / 6 := by positivity
        linarith
      exact hsin.trans hCge

/-- The norm is controlled by the sum of absolute coordinates. -/
private lemma norm_le_sum_abs_coord {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ ∑ i : Fin d, |v i| := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin d, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hsq : ‖v‖ ^ 2 ≤ (∑ i : Fin d, |v i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : Fin d, ‖v.ofLp i‖ ^ 2 = ∑ i : Fin d, |v i| ^ 2 := by
        simp [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ i : Fin d, |v i| * (∑ j : Fin d, |v j|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i))
          (abs_nonneg _)
      _ = (∑ i : Fin d, |v i|) * (∑ j : Fin d, |v j|) := by rw [← Finset.sum_mul]
      _ = (∑ i : Fin d, |v i|) ^ 2 := by ring
  have := sq_le_sq.mp hsq
  rw [abs_of_nonneg (norm_nonneg v), abs_of_nonneg hsum_nonneg] at this
  exact this

/-- [kallenberg2021], Theorem 7.7(ii), compactness step: the truncated covariance matrices and
truncated drifts of a weakly convergent exponential sequence are uniformly bounded. -/
theorem exists_norm_trunc_le {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {T : ℕ → LevyTriple d}
    (hT : ∀ n u, charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u = cexp (levyExponent (T n) u))
    (hμ : Tendsto μ atTop (𝓝 μ₀)) {h : ℝ} (hh : 0 < h) :
    ∃ C : ℝ, ∀ n, (∀ i j, |(T n).truncCov h i j| ≤ C) ∧ ‖(T n).truncDrift h‖ ≤ C := by
  obtain ⟨Cmin, hCmin⟩ := exists_lintegral_min_le hT hμ
  have hreal : ∀ n, ∫ x, min (‖x‖ ^ 2) 1 ∂(T n).levy ≤ Cmin.toReal :=
    fun n => real_integral_min_le_of_lintegral_le (T n) (hCmin n)
  obtain ⟨Ccov, _, hCcov⟩ := exists_cov_bound_of_tendsto hT hμ
  let C1 : ℝ := Ccov + max 1 (h ^ 2) * Cmin.toReal
  obtain ⟨r1, hr1, hclose⟩ := exists_radius_charFun_close_of_tendsto hμ (ε := (1 : ℝ) / 2) (by norm_num)
  have hclose' : ∀ n u, ‖u‖ < r1 → ‖cexp (levyExponent (T n) u) - 1‖ ≤ 1 / 2 := by
    intro n u hu
    have h := hclose n u hu
    rw [hT n u] at h
    exact h.le
  have hlevy : ∀ n u, ‖u‖ < r1 → ‖levyExponent (T n) u‖ ≤ 5 :=
    fun n u hu => norm_levyExponent_le_of_close (T n) hr1 (hclose' n) hu
  let s : ℝ := r1 / 2
  have hs : 0 < s := by positivity
  have hnorm_u : ∀ j : Fin d, ‖s • EuclideanSpace.single j (1 : ℝ)‖ < r1 := by
    intro j
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, norm_single_one]
    dsimp [s]
    linarith
  let Cs : ℝ := 1 + s * h + s / h + s ^ 3 / 6
  have hCs : 0 ≤ Cs := by dsimp [Cs]; positivity
  have hcoord : ∀ n j, |(T n).truncDrift h j| ≤ (5 + Cs * Cmin.toReal) / s := by
    intro n j
    let u : EuclideanSpace ℝ (Fin d) := s • EuclideanSpace.single j (1 : ℝ)
    have him_eq := levyExponent_im_single_trunc (T n) h hh j s
    have hlevy_u : ‖levyExponent (T n) u‖ ≤ 5 := hlevy n u (hnorm_u j)
    have him_abs : |(levyExponent (T n) u).im| ≤ 5 := by
      have := Complex.abs_im_le_norm (levyExponent (T n) u)
      exact this.trans hlevy_u
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => Real.sin (s * x j) -
      s * x j * ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator (fun _ => (1 : ℝ)) x)
    have hgint : Integrable g (T n).levy := integrable_sin_trunc (T n) h hh j s
    have hgbound : ∀ x, ‖g x‖ ≤ Cs * min (‖x‖ ^ 2) 1 := by
      intro x
      rw [Real.norm_eq_abs]
      exact abs_sin_trunc_le s h hs hh j x
    have hminint := integrable_min_norm_sq_levy (T n)
    have hdomint : Integrable (fun x : EuclideanSpace ℝ (Fin d) => Cs * min (‖x‖ ^ 2) 1) (T n).levy :=
      hminint.const_mul Cs
    have hg_int_bound : |∫ x, g x ∂(T n).levy| ≤ Cs * Cmin.toReal := by
      have h1 : |∫ x, g x ∂(T n).levy| ≤ ∫ x, ‖g x‖ ∂(T n).levy := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm g
      have h2 : ∫ x, ‖g x‖ ∂(T n).levy ≤ ∫ x, Cs * min (‖x‖ ^ 2) 1 ∂(T n).levy := by
        refine integral_mono hgint.norm hdomint fun x => ?_
        exact hgbound x
      have h3 : ∫ x, Cs * min (‖x‖ ^ 2) 1 ∂(T n).levy = Cs * ∫ x, min (‖x‖ ^ 2) 1 ∂(T n).levy := by
        rw [integral_const_mul]
      have h4 : Cs * ∫ x, min (‖x‖ ^ 2) 1 ∂(T n).levy ≤ Cs * Cmin.toReal :=
        mul_le_mul_of_nonneg_left (hreal n) hCs
      linarith
    have hrel : s * (T n).truncDrift h j =
        (levyExponent (T n) u).im - ∫ x, g x ∂(T n).levy := by
      rw [him_eq]
      dsimp [u, g]
      ring
    have habs_rel : |s * (T n).truncDrift h j| ≤ 5 + Cs * Cmin.toReal := by
      rw [hrel]
      refine (abs_sub _ _).trans ?_
      linarith
    have : s * |(T n).truncDrift h j| ≤ 5 + Cs * Cmin.toReal := by
      simpa [abs_mul, abs_of_pos hs] using habs_rel
    rw [le_div_iff₀ hs]
    linarith
  let C2 : ℝ := (d : ℝ) * ((5 + Cs * Cmin.toReal) / s)
  refine ⟨max C1 C2, fun n => ?_⟩
  constructor
  · intro i j
    have htrunc : (T n).truncCov h i j =
        (T n).cov i j + ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, x i * x j ∂(T n).levy := by
      unfold LevyTriple.truncCov
      rfl
    rw [htrunc]
    have hcov := hCcov n i j
    have hint := abs_setIntegral_xi_mul_xj_le (T n) hh i j Cmin.toReal (hreal n)
    calc
      |(T n).cov i j + ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, x i * x j ∂(T n).levy|
          ≤ |(T n).cov i j| +
              |∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, x i * x j ∂(T n).levy| := abs_add_le _ _
      _ ≤ max C1 C2 := by
            have hsum' := add_le_add hcov hint
            have hC1 : |(T n).cov i j| +
                |∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, x i * x j ∂(T n).levy| ≤ C1 := by
              simpa [C1] using hsum'
            exact hC1.trans (le_max_left _ _)
  · have hsum : ‖(T n).truncDrift h‖ ≤ ∑ j : Fin d, |(T n).truncDrift h j| :=
      norm_le_sum_abs_coord _
    have hsum_le : ∑ j : Fin d, |(T n).truncDrift h j| ≤
        (d : ℝ) * ((5 + Cs * Cmin.toReal) / s) := by
      calc
        ∑ j : Fin d, |(T n).truncDrift h j| ≤ ∑ _j : Fin d, ((5 + Cs * Cmin.toReal) / s) :=
          Finset.sum_le_sum fun j _ => hcoord n j
        _ = (d : ℝ) * ((5 + Cs * Cmin.toReal) / s) := by simp
    exact hsum.trans (hsum_le.trans (le_max_right C1 C2))

end Kallenberg.Internal.InfinitelyDivisible
