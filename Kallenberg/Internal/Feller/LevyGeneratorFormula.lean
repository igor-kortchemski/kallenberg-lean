/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Feller.LevyOperator
public import Kallenberg.Internal.Feller.LevyOperatorChecks
public import Kallenberg.Internal.Feller.LevySemigroup
public import Kallenberg.Internal.Feller.GeneratorCores
public import Kallenberg.Internal.Feller.LocalOperatorChecks
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Auxiliary results ([kallenberg2021], 17.10 (iii): the generator on smooth functions)

Lemmas for the proofs of the statements of `Kallenberg.Feller.Levy`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Complex Kallenberg.Internal.InfinitelyDivisible
open scoped SchwartzMap ContDiff Topology ENNReal NNReal ZeroAtInfty RealInnerProductSpace FourierTransform

namespace Kallenberg.Internal.Feller

open LineDeriv

variable {d : ℕ}

/-- The character `e^{2πi⟨w, x⟩}` of the inverse Fourier transform. -/
private noncomputable def fourierPhase {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  cexp ((2 * Real.pi * ⟪w, x⟫ : ℝ) * I)

/-- For fixed `x`, the character `e^{2πi⟨w, x⟩}` is continuous in `w`. -/
@[local fun_prop]
private lemma continuous_fourierPhase_left {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Continuous fun w : EuclideanSpace ℝ (Fin d) ↦ fourierPhase w x := by
  unfold fourierPhase
  fun_prop

/-- Fourier inversion for a Schwartz function `F`: `∫ e^{2πi⟨w, x⟩} 𝓕F(w) dw = F(x)`. -/
private lemma integral_fourierPhase {d : ℕ} (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : EuclideanSpace ℝ (Fin d)) :
    (∫ w, fourierPhase w x * (𝓕 F w)) = F x := by
  have h0 : 𝓕⁻ (𝓕 F) = F := FourierTransform.fourierInv_fourier_eq F
  have h := congrArg (fun g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) ↦ g x) h0
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
  simpa only [fourierPhase, smul_eq_mul] using h

/-- The derivative of a Schwartz function `F` at `x` in the direction `m` is
`∫ e^{2πi⟨w, x⟩} 2πi⟨w, m⟩ 𝓕F(w) dw`. -/
private lemma fderiv_fourier {d : ℕ} (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x m : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ F x m = ∫ w, fourierPhase w x *
      ((2 * (Real.pi : ℂ) * I) * (⟪w, m⟫ : ℂ) * (𝓕 F w)) := by
  have h := congrArg (fun g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) ↦ g x)
    (SchwartzMap.lineDerivOp_fourierInv_eq (𝓕 F) m)
  rw [FourierTransform.fourierInv_fourier_eq] at h
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv] at h
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
  have hsmul (v : EuclideanSpace ℝ (Fin d)) :
      (((2 * (Real.pi : ℂ) * I) • (SchwartzMap.smulLeftCLM ℂ fun w ↦ ⟪w, m⟫) (𝓕 F)) v) =
        (2 * (Real.pi : ℂ) * I) * (⟪v, m⟫ : ℂ) * (𝓕 F v) := by
    change (2 * (Real.pi : ℂ) * I) *
      ((SchwartzMap.smulLeftCLM ℂ (fun w ↦ ⟪w, m⟫) (𝓕 F)) v) = _
    rw [congrFun (SchwartzMap.smulLeftCLM_apply (by fun_prop) (𝓕 F)) v]
    simp only [Complex.real_smul, mul_assoc]
  simp_rw [hsmul] at h
  simpa only [fourierPhase, smul_eq_mul, mul_assoc] using h

/-- The second derivative of a Schwartz function `F` at `x` in the directions `m` and `n` is
`∫ e^{2πi⟨w, x⟩} (2πi⟨w, m⟩) (2πi⟨w, n⟩) 𝓕F(w) dw`. -/
private lemma iteratedFDeriv_two_fourier {d : ℕ} (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x m n : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 2 F x ![m, n] = ∫ w, fourierPhase w x *
      (((2 * (Real.pi : ℂ) * I) * (⟪w, m⟫ : ℂ)) *
        ((2 * (Real.pi : ℂ) * I) * (⟪w, n⟫ : ℂ)) * (𝓕 F w)) := by
  have hiter := SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv
    (f := F) (x := x) (m := ![m, n])
  change fderiv ℝ (⇑(∂_{n} F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))) x m = _ at hiter
  rw [← hiter]
  rw [fderiv_fourier]
  have hF : 𝓕 (∂_{n} F) = (2 * (Real.pi : ℂ) * I) •
      (SchwartzMap.smulLeftCLM ℂ fun w ↦ ⟪w, n⟫) (𝓕 F) :=
    SchwartzMap.fourier_lineDerivOp_eq F n
  rw [hF]
  have hsmul (v : EuclideanSpace ℝ (Fin d)) :
      (((2 * (Real.pi : ℂ) * I) • (SchwartzMap.smulLeftCLM ℂ fun w ↦ ⟪w, n⟫) (𝓕 F)) v) =
        (2 * (Real.pi : ℂ) * I) * (⟪v, n⟫ : ℂ) * (𝓕 F v) := by
    change (2 * (Real.pi : ℂ) * I) *
      ((SchwartzMap.smulLeftCLM ℂ (fun w ↦ ⟪w, n⟫) (𝓕 F)) v) = _
    rw [congrFun (SchwartzMap.smulLeftCLM_apply (by fun_prop) (𝓕 F)) v]
    simp only [Complex.real_smul, mul_assoc]
  simp_rw [hsmul]
  congr 1 with w
  ring

/-- For complex `z`, `(e^{hz} - 1) / h → z` as `h ↓ 0`. -/
private lemma tendsto_exp_sub_one_div (z : ℂ) :
    Tendsto (fun h : ℝ≥0 ↦ ((h : ℝ) : ℂ)⁻¹ * (cexp ((h : ℂ) * z) - 1)) (𝓝[>] 0) (𝓝 z) := by
  have hd : HasDerivAt (fun t : ℝ ↦ cexp ((t : ℂ) * z)) z 0 := by
    have hi : HasDerivAt (fun w : ℂ ↦ w * z) z 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const z
    have he := (Complex.hasDerivAt_exp ((0 : ℂ) * z)).comp (0 : ℂ) hi
    have hr := he.comp_ofReal
    simpa using hr
  have hs := hd.tendsto_slope_zero_right
  rw [Kallenberg.Internal.Feller.tendsto_nhdsGT_zero_iff_toNNReal]
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [Real.coe_toNNReal _ hx.le, zero_add, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero]

/-- If `Re z ≤ 0` and `h > 0`, then `|(e^{hz} - 1) / h| ≤ |z|`. -/
private lemma norm_exp_sub_one_div_le {z : ℂ} (hz : z.re ≤ 0) {h : ℝ≥0} (hh : 0 < h) :
    ‖((h : ℝ) : ℂ)⁻¹ * (cexp ((h : ℂ) * z) - 1)‖ ≤ ‖z‖ := by
  have hr : 0 < (h : ℝ) := by exact_mod_cast hh
  let f : ℝ → ℂ := fun t ↦ cexp (((t * (h : ℝ) : ℝ) : ℂ) * z)
  let f' : ℝ → ℂ := fun t ↦ cexp (((t * (h : ℝ) : ℝ) : ℂ) * z) * ((h : ℂ) * z)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Set.Icc 0 1) t := by
    intro t ht
    have hi : HasDerivAt (fun w : ℂ ↦ w * ((h : ℂ) * z)) ((h : ℂ) * z) (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).mul_const ((h : ℂ) * z)
    have he := (Complex.hasDerivAt_exp ((t : ℂ) * ((h : ℂ) * z))).comp (t : ℂ) hi
    have hr' := he.comp_ofReal.hasDerivWithinAt (s := Set.Icc 0 1)
    convert hr' using 1 <;> simp [f, f', mul_assoc]
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖f' t‖ ≤ (h : ℝ) * ‖z‖ := by
    intro t ht
    have ht0 : 0 ≤ t * (h : ℝ) := mul_nonneg ht.1 hr.le
    have hre : ((((t * (h : ℝ) : ℝ) : ℂ) * z).re) ≤ 0 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos ht0 hz
    have hexp : ‖cexp (((t * (h : ℝ) : ℝ) : ℂ) * z)‖ ≤ 1 := by
      rw [Complex.norm_exp]
      simpa using Real.exp_le_one_iff.mpr hre
    dsimp [f']
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    calc
      _ ≤ 1 * ((h : ℝ) * ‖z‖) := by gcongr
      _ = (h : ℝ) * ‖z‖ := one_mul _
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
  have hmain : ‖cexp ((h : ℂ) * z) - 1‖ ≤ (h : ℝ) * ‖z‖ := by
    simpa [f, mul_assoc] using hmvt
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  calc
    ((h : ℝ))⁻¹ * ‖cexp ((h : ℂ) * z) - 1‖ ≤ ((h : ℝ))⁻¹ * ((h : ℝ) * ‖z‖) := by
      gcongr
    _ = ‖z‖ := by field_simp

/-- The integrand of the Lévy–Khinchin formula at `u` and `x` is at most `4 (1 + |u|²) (|x|² ∧ 1)`
in modulus. -/
private lemma norm_levyKernel_quadratic_le {d : ℕ} (u x : EuclideanSpace ℝ (Fin d)) :
    ‖levyKernel u x‖ ≤ 4 * (1 + ‖u‖ ^ 2) * min (‖x‖ ^ 2) 1 := by
  unfold levyKernel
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

/-- The Lévy exponent `ψ` grows at most quadratically: `|ψ(u)| ≤ C (1 + |u|²)` for some constant
`C ≥ 0`. -/
private lemma norm_levyExponent_le (T : LevyTriple d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖levyExponent T u‖ ≤ C * (1 + ‖u‖ ^ 2) := by
  let A : ℝ := ∑ i, ∑ j, |T.cov i j|
  let J : ℝ := ∫ y, min (‖y‖ ^ 2) 1 ∂T.levy
  let C : ℝ := ‖T.drift‖ + A / 2 + 4 * J
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hJ : 0 ≤ J := integral_nonneg fun y ↦ le_min (sq_nonneg _) zero_le_one
  refine ⟨C, by dsimp [C]; positivity, fun u ↦ ?_⟩
  have hdrift : ‖(⟪u, T.drift⟫ : ℂ) * I‖ ≤ ‖T.drift‖ * (1 + ‖u‖ ^ 2) := by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    calc
      |⟪u, T.drift⟫| ≤ ‖u‖ * ‖T.drift‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖T.drift‖ * (1 + ‖u‖ ^ 2) := by
        have hu : ‖u‖ ≤ 1 + ‖u‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ - 1)]
        nlinarith [norm_nonneg T.drift, norm_nonneg u]
  have hquad : ‖(((∑ i, ∑ j, u i * T.cov i j * u j : ℝ) : ℂ) / 2)‖ ≤
      (A / 2) * (1 + ‖u‖ ^ 2) := by
    have hsum : |∑ i, ∑ j, u i * T.cov i j * u j| ≤ A * ‖u‖ ^ 2 := by
      calc
        _ ≤ ∑ i, ∑ j, |u i * T.cov i j * u j| := by
          exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, ∑ j, |T.cov i j| * (|u i| * |u j|) := by
          apply Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [abs_mul]
          ring
        _ ≤ ∑ i, ∑ j, |T.cov i j| * ‖u‖ ^ 2 := by
          apply Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          calc
            |u i| * |u j| ≤ ‖u‖ * ‖u‖ := by
              gcongr
              · have h := abs_real_inner_le_norm u (EuclideanSpace.single i (1 : ℝ))
                simpa [PiLp.inner_apply] using h
              · have h := abs_real_inner_le_norm u (EuclideanSpace.single j (1 : ℝ))
                simpa [PiLp.inner_apply] using h
            _ = ‖u‖ ^ 2 := by ring
        _ = A * ‖u‖ ^ 2 := by simp only [A, ← Finset.sum_mul]
    rw [Complex.norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    calc
      |∑ i, ∑ j, u i * T.cov i j * u j| / 2 ≤ (A * ‖u‖ ^ 2) / 2 := by
        exact div_le_div_of_nonneg_right hsum (by norm_num)
      _ ≤ (A / 2) * (1 + ‖u‖ ^ 2) := by
        have hs : ‖u‖ ^ 2 ≤ 1 + ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]
        nlinarith [sq_nonneg ‖u‖]
  have hjump : ‖∫ y, levyKernel u y ∂T.levy‖ ≤ (4 * J) * (1 + ‖u‖ ^ 2) := by
    have hInt : Integrable (levyKernel u) T.levy := Kallenberg.Internal.InfinitelyDivisible.integrable_levyKernel T u
    have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        4 * (1 + ‖u‖ ^ 2) * min (‖y‖ ^ 2) 1) T.levy :=
      (integrable_min_norm_sq_one T.isLevyMeasure).const_mul _
    calc
      _ ≤ ∫ y, ‖levyKernel u y‖ ∂T.levy := norm_integral_le_integral_norm _
      _ ≤ ∫ y, 4 * (1 + ‖u‖ ^ 2) * min (‖y‖ ^ 2) 1 ∂T.levy := by
        exact integral_mono hInt.norm hdom fun y ↦ norm_levyKernel_quadratic_le u y
      _ = (4 * J) * (1 + ‖u‖ ^ 2) := by
        rw [integral_const_mul]
        dsimp [J]
        ring
  change ‖(⟪u, T.drift⟫ : ℂ) * I -
    (((∑ i, ∑ j, u i * T.cov i j * u j : ℝ) : ℂ) / 2) + ∫ y, levyKernel u y ∂T.levy‖ ≤ _
  calc
    _ ≤ ‖(⟪u, T.drift⟫ : ℂ) * I‖ +
        ‖(((∑ i, ∑ j, u i * T.cov i j * u j : ℝ) : ℂ) / 2)‖ +
        ‖∫ y, levyKernel u y ∂T.levy‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ‖T.drift‖ * (1 + ‖u‖ ^ 2) + (A / 2) * (1 + ‖u‖ ^ 2) +
        (4 * J) * (1 + ‖u‖ ^ 2) := add_le_add (add_le_add hdrift hquad) hjump
    _ = C * (1 + ‖u‖ ^ 2) := by dsimp [C]; ring

/-- The Lévy exponent of the characteristics of a Lévy process has nonpositive real part. -/
private lemma re_levyExponent_nonpos {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess X P)
    {T : LevyTriple d} (hT : HasCharacteristics (P.map (X 1)) T)
    (u : EuclideanSpace ℝ (Fin d)) : (levyExponent T u).re ≤ 0 := by
  have hP := (IsLevyProcess_isProbabilityMeasure_and_aemeasurable hX).1
  have hm := (IsLevyProcess_isProbabilityMeasure_and_aemeasurable hX).2
  have hn : ‖cexp (levyExponent T u)‖ ≤ 1 := by
    rw [← Kallenberg.Internal.InfinitelyDivisible.charFun_eq_cexp_levyExponent hT u]
    calc
      ‖charFun (P.map (X 1)) u‖ ≤ (P.map (X 1)).real Set.univ := norm_charFun_le _
      _ = 1 := by simp [Measure.real, Measure.map_apply_of_aemeasurable (hm 1), hP.measure_univ]
  rw [Complex.norm_exp] at hn
  exact Real.exp_le_one_iff.mp hn

/-- For a Schwartz function `F` and a Lévy exponent `ψ`, `|𝓕F(w)| |ψ(2πw)|` is integrable in `w`. -/
private lemma integrable_norm_fourier_mul_levyExponent {d : ℕ} (T : LevyTriple d)
    (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun w ↦ ‖𝓕 F w‖ * ‖levyExponent T ((2 * Real.pi) • w)‖) volume := by
  obtain ⟨C, hC, hbound⟩ := norm_levyExponent_le T
  have h0 : Integrable (fun w ↦ ‖𝓕 F w‖) volume := (𝓕 F).integrable.norm
  have h2 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ 2 * ‖𝓕 F w‖) volume :=
    (𝓕 F).integrable_pow_mul volume 2
  have hdom : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      C * (‖𝓕 F w‖ + (2 * Real.pi) ^ 2 * (‖w‖ ^ 2 * ‖𝓕 F w‖))) volume :=
    (h0.add (h2.const_mul ((2 * Real.pi) ^ 2))).const_mul C
  refine Integrable.mono' hdom ?_ (ae_of_all _ fun w ↦ ?_)
  · exact ((𝓕 F).continuous.norm.mul
      (((continuous_levyExponent T).comp (by fun_prop)).norm)).aestronglyMeasurable
  calc
    ‖‖𝓕 F w‖ * ‖levyExponent T ((2 * Real.pi) • w)‖‖ =
        ‖𝓕 F w‖ * ‖levyExponent T ((2 * Real.pi) • w)‖ :=
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ ‖𝓕 F w‖ * (C * (1 + ‖(2 * Real.pi) • w‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (hbound _) (norm_nonneg _)
    _ = C * (‖𝓕 F w‖ + (2 * Real.pi) ^ 2 * (‖w‖ ^ 2 * ‖𝓕 F w‖)) := by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)]
      ring

/-- For a Schwartz function `F` and a Lévy exponent `ψ`, `e^{2πi⟨w, x⟩} 𝓕F(w) ψ(2πw)` is integrable
in `w`. -/
private lemma integrable_fourierPhase_mul_levyExponent {d : ℕ} (T : LevyTriple d)
    (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun w ↦ fourierPhase w x * (𝓕 F w * levyExponent T ((2 * Real.pi) • w))) volume := by
  refine Integrable.mono' (integrable_norm_fourier_mul_levyExponent T F) ?_
    (ae_of_all _ fun w ↦ ?_)
  · have hp : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦ fourierPhase w x := by
      unfold fourierPhase
      fun_prop
    have hψ : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦ levyExponent T ((2 * Real.pi) • w) :=
      (continuous_levyExponent T).comp (by fun_prop)
    exact (hp.mul ((𝓕 F).continuous.mul hψ)).aestronglyMeasurable
  · rw [norm_mul, norm_mul, fourierPhase, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- For a Schwartz function `F`, `|𝓕F(w)| (1 + |2πw|²)` is integrable in `w`. -/
private lemma integrable_fourier_weight {d : ℕ} (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun w ↦ ‖𝓕 F w‖ * (1 + ‖(2 * Real.pi) • w‖ ^ 2)) volume := by
  have h0 : Integrable (fun w ↦ ‖𝓕 F w‖) volume := (𝓕 F).integrable.norm
  have h2 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ 2 * ‖𝓕 F w‖) volume :=
    (𝓕 F).integrable_pow_mul volume 2
  have hdom : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖𝓕 F w‖ + (2 * Real.pi) ^ 2 * (‖w‖ ^ 2 * ‖𝓕 F w‖)) volume :=
    h0.add (h2.const_mul _)
  refine Integrable.mono' hdom (by fun_prop) (ae_of_all _ fun w ↦ ?_)
  have hpi : ‖(2 * Real.pi : ℝ)‖ = 2 * Real.pi :=
    Real.norm_of_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
  have hnon : 0 ≤ ‖𝓕 F w‖ * (1 + ‖(2 * Real.pi) • w‖ ^ 2) :=
    mul_nonneg (norm_nonneg _) (by positivity)
  rw [Real.norm_of_nonneg hnon, norm_smul, hpi]
  ring_nf
  exact le_rfl

/-- For a Schwartz function `F`, `e^{2πi⟨w, x⟩} 𝓕F(w)` is integrable in `w`. -/
private lemma integrable_fourierPhase_mul {d : ℕ} (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : EuclideanSpace ℝ (Fin d)) : Integrable (fun w ↦ fourierPhase w x * 𝓕 F w) volume := by
  have hdom : Integrable (fun w ↦ ‖𝓕 F w‖) volume := (𝓕 F).integrable.norm
  refine Integrable.mono' hdom (by fun_prop) (ae_of_all _ fun w ↦ ?_)
  rw [norm_mul, fourierPhase, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- `e^{2πi⟨w, x⟩} e^{i⟨2πw, y⟩} = e^{2πi⟨w, x + y⟩}`. -/
private lemma fourierPhase_mul_exp {d : ℕ} (w x y : EuclideanSpace ℝ (Fin d)) :
    fourierPhase w x * cexp (⟪(2 * Real.pi) • w, y⟫ * I) = fourierPhase w (x + y) := by
  unfold fourierPhase
  simp only [inner_smul_left, inner_add_right, starRingEnd_apply, star_trivial]
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

/-- Fourier inversion at `x + y`: `∫ e^{2πi⟨w, x⟩} 𝓕F(w) e^{i⟨2πw, y⟩} dw = F(x + y)`. -/
private lemma integral_fourierPhase_exp {d : ℕ} (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x y : EuclideanSpace ℝ (Fin d)) :
    (∫ w, fourierPhase w x * (𝓕 F w * cexp (⟪(2 * Real.pi) • w, y⟫ * I))) = F (x + y) := by
  rw [← integral_fourierPhase F (x + y)]
  apply integral_congr_ae
  filter_upwards with w
  rw [← fourierPhase_mul_exp]
  ring

/-- The integrand of `integral_fourierPhase_exp` is integrable. -/
private lemma integrable_fourierPhase_exp {d : ℕ} (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun w ↦ fourierPhase w x * (𝓕 F w * cexp (⟪(2 * Real.pi) • w, y⟫ * I))) volume := by
  have hdom : Integrable (fun w ↦ ‖𝓕 F w‖) volume := (𝓕 F).integrable.norm
  refine Integrable.mono' hdom (by fun_prop) (ae_of_all _ fun w ↦ ?_)
  rw [norm_mul, norm_mul, fourierPhase, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The integrand of `fderiv_fourier` is integrable. -/
private lemma integrable_fourierPhase_deriv {d : ℕ} (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x m : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun w ↦ fourierPhase w x *
      ((2 * (Real.pi : ℂ) * I) * (⟪w, m⟫ : ℂ) * 𝓕 F w)) volume := by
  have hdom : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (2 * Real.pi * ‖m‖) * (‖w‖ ^ 1 * ‖𝓕 F w‖)) volume :=
    ((𝓕 F).integrable_pow_mul volume 1).const_mul _
  refine Integrable.mono' hdom (by fun_prop) (ae_of_all _ fun w ↦ ?_)
  rw [norm_mul, norm_mul, norm_mul, fourierPhase, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ 2 * Real.pi * (‖w‖ * ‖m‖) * ‖𝓕 F w‖ := by
      simp only [Complex.norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le, mul_one]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm w m) (show 0 ≤ 2 * Real.pi by positivity)) (norm_nonneg _)
    _ = (2 * Real.pi * ‖m‖) * (‖w‖ ^ 1 * ‖𝓕 F w‖) := by ring

/-- The integrand of `iteratedFDeriv_two_fourier` is integrable. -/
private lemma integrable_fourierPhase_secondDeriv {d : ℕ} (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x m n : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun w ↦ fourierPhase w x *
      (((2 * (Real.pi : ℂ) * I) * (⟪w, m⟫ : ℂ)) *
        ((2 * (Real.pi : ℂ) * I) * (⟪w, n⟫ : ℂ)) * 𝓕 F w)) volume := by
  have hdom : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      ((2 * Real.pi) ^ 2 * ‖m‖ * ‖n‖) * (‖w‖ ^ 2 * ‖𝓕 F w‖)) volume :=
    ((𝓕 F).integrable_pow_mul volume 2).const_mul _
  refine Integrable.mono' hdom (by fun_prop) (ae_of_all _ fun w ↦ ?_)
  rw [norm_mul, fourierPhase, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp only [Complex.norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le, mul_one]
  calc
    _ ≤ 2 * Real.pi * (‖w‖ * ‖m‖) * (2 * Real.pi * (‖w‖ * ‖n‖)) * ‖𝓕 F w‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm w m) (show 0 ≤ 2 * Real.pi by positivity))
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm w n) (show 0 ≤ 2 * Real.pi by positivity))
          (show 0 ≤ 2 * Real.pi * |⟪w, n⟫| by positivity)
          (show 0 ≤ 2 * Real.pi * (‖w‖ * ‖m‖) by positivity)) (norm_nonneg _)
    _ = ((2 * Real.pi) ^ 2 * ‖m‖ * ‖n‖) * (‖w‖ ^ 2 * ‖𝓕 F w‖) := by ring

/-- Used for Fubini's theorem in `integral_fourier_jump`: `e^{2πi⟨w, x⟩} 𝓕F(w)` times the
Lévy–Khinchin integrand at `2πw` and `y` is integrable in `(w, y)` for the product of Lebesgue
measure and the Lévy measure. -/
private lemma integrable_fourierPhase_levyKernel_prod {d : ℕ} (T : LevyTriple d)
    (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      fourierPhase z.1 x * (𝓕 F z.1 * levyKernel ((2 * Real.pi) • z.1) z.2))
      (volume.prod T.levy) := by
  have hW : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      4 * (‖𝓕 F w‖ * (1 + ‖(2 * Real.pi) • w‖ ^ 2))) volume :=
    (integrable_fourier_weight F).const_mul 4
  have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (4 * (‖𝓕 F z.1‖ * (1 + ‖(2 * Real.pi) • z.1‖ ^ 2))) * min (‖z.2‖ ^ 2) 1)
      (volume.prod T.levy) := hW.mul_prod (integrable_min_norm_sq_one T.isLevyMeasure)
  have hk : StronglyMeasurable (Function.uncurry fun w y : EuclideanSpace ℝ (Fin d) ↦
      levyKernel ((2 * Real.pi) • w) y) := by
    apply stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    · intro y
      exact (continuous_levyKernel_right y).comp (by fun_prop)
    · intro w
      exact (measurable_levyKernel_left _).stronglyMeasurable
  have hp : StronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      fourierPhase z.1 x * 𝓕 F z.1) :=
    ((continuous_fourierPhase_left x).comp continuous_fst).stronglyMeasurable.mul
      (((𝓕 F).continuous.comp continuous_fst).stronglyMeasurable)
  have hmul : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (fourierPhase z.1 x * 𝓕 F z.1) * levyKernel ((2 * Real.pi) • z.1) z.2)
      (volume.prod T.levy) := (hp.mul hk).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      fourierPhase z.1 x * (𝓕 F z.1 * levyKernel ((2 * Real.pi) • z.1) z.2))
      (volume.prod T.levy) := hmul.congr (ae_of_all _ fun z ↦ by ring)
  refine Integrable.mono' hdom hmeas (ae_of_all _ fun z ↦ ?_)
  rw [norm_mul, norm_mul, fourierPhase, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc
    _ ≤ ‖𝓕 F z.1‖ * (4 * (1 + ‖(2 * Real.pi) • z.1‖ ^ 2) * min (‖z.2‖ ^ 2) 1) :=
      mul_le_mul_of_nonneg_left (norm_levyKernel_quadratic_le _ _) (norm_nonneg _)
    _ = (4 * (‖𝓕 F z.1‖ * (1 + ‖(2 * Real.pi) • z.1‖ ^ 2))) * min (‖z.2‖ ^ 2) 1 := by ring

/-- The drift term of the Lévy exponent, integrated against `e^{2πi⟨w, x⟩} 𝓕F(w)`, gives the
derivative of `F` at `x` in the direction of the drift. -/
private lemma integral_fourier_drift {d : ℕ} (T : LevyTriple d)
    (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ w, fourierPhase w x * (𝓕 F w * (⟪(2 * Real.pi) • w, T.drift⟫ * I))) =
      fderiv ℝ F x T.drift := by
  have hfun : (fun w ↦ fourierPhase w x * (𝓕 F w * (⟪(2 * Real.pi) • w, T.drift⟫ * I))) =
      fun w ↦ fourierPhase w x * ((2 * (Real.pi : ℂ) * I) * (⟪w, T.drift⟫ : ℂ) * 𝓕 F w) := by
    funext w
    simp only [inner_smul_left, starRingEnd_apply, star_trivial]
    push_cast
    ring
  rw [hfun, ← fderiv_fourier F x T.drift]

/-- The Gaussian term of the Lévy exponent, integrated against `e^{2πi⟨w, x⟩} 𝓕F(w)`, gives
`½ ∑ a_{ij} ∂²_{ij} F(x)`, where `a` is the covariance matrix. -/
private lemma integral_fourier_secondDeriv {d : ℕ} (T : LevyTriple d)
    (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ w, fourierPhase w x * (𝓕 F w *
      (-(((∑ i, ∑ j, ((2 * Real.pi) • w) i * T.cov i j * ((2 * Real.pi) • w) j : ℝ) : ℂ) / 2)))) =
      (1 / 2 : ℂ) * ∑ i, ∑ j, (T.cov i j : ℂ) *
        iteratedFDeriv ℝ 2 F x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  let R : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℂ := fun i j w ↦
    fourierPhase w x * (((2 * (Real.pi : ℂ) * I) * (w i : ℂ)) *
      ((2 * (Real.pi : ℂ) * I) * (w j : ℂ)) * 𝓕 F w)
  have hcoord (i : Fin d) (w : EuclideanSpace ℝ (Fin d)) :
      (w i : ℂ) = ⟪w, EuclideanSpace.single i (1 : ℝ)⟫ := by
    simp [PiLp.inner_apply]
  have hR : ∀ i j, Integrable (R i j) volume := by
    intro i j
    dsimp [R]
    simp_rw [hcoord i, hcoord j]
    exact integrable_fourierPhase_secondDeriv F x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)
  have hfun : (fun w ↦ fourierPhase w x * (𝓕 F w *
      (-(((∑ i, ∑ j, ((2 * Real.pi) • w) i * T.cov i j * ((2 * Real.pi) • w) j : ℝ) : ℂ) / 2)))) =
      fun w ↦ (1 / 2 : ℂ) * ∑ i, ∑ j, (T.cov i j : ℂ) * R i j w := by
    funext w
    dsimp [R]
    calc
      _ = -(1 / 2 : ℂ) * fourierPhase w x * 𝓕 F w *
          ∑ i, ∑ j, ((2 * (Real.pi : ℂ) * (w i : ℂ)) * (T.cov i j : ℂ) *
            (2 * (Real.pi : ℂ) * (w j : ℂ))) := by
        push_cast
        ring
      _ = (1 / 2 : ℂ) * ∑ i, ∑ j, (T.cov i j : ℂ) * R i j w := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [R]
        ring_nf
        simp only [Complex.I_sq]
        ring
  rw [hfun, integral_const_mul,
    integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ (hR i j).const_mul _))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ (hR _ j).const_mul _), integral_const_mul]
  dsimp [R]
  simp_rw [hcoord]
  simp_rw [← iteratedFDeriv_two_fourier]

/-- For fixed `y`, the Lévy–Khinchin integrand at `2πw` and `y`, integrated in `w` against
`e^{2πi⟨w, x⟩} 𝓕F(w)`, gives `F(x + y) - F(x) - 1{|y| ≤ 1} F'(x) y`. -/
private lemma integral_fourier_levyKernel {d : ℕ}
    (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x y : EuclideanSpace ℝ (Fin d)) :
    (∫ w, fourierPhase w x * (𝓕 F w * levyKernel ((2 * Real.pi) • w) y)) =
      F (x + y) - F x - {y | ‖y‖ ≤ 1}.indicator (fun y ↦ fderiv ℝ F x y) y := by
  by_cases hy : ‖y‖ ≤ 1
  · have hmem : y ∈ {y : EuclideanSpace ℝ (Fin d) | ‖y‖ ≤ 1} := hy
    have hfun : (fun w ↦ fourierPhase w x * (𝓕 F w * levyKernel ((2 * Real.pi) • w) y)) =
        fun w ↦ fourierPhase w x * (𝓕 F w * cexp (⟪(2 * Real.pi) • w, y⟫ * I)) -
          fourierPhase w x * 𝓕 F w -
          fourierPhase w x * ((2 * (Real.pi : ℂ) * I) * (⟪w, y⟫ : ℂ) * 𝓕 F w) := by
      funext w
      simp only [levyKernel, Set.indicator_of_mem hmem, inner_smul_left,
        starRingEnd_apply, star_trivial]
      push_cast
      ring
    rw [hfun]
    have h1 := integral_sub (integrable_fourierPhase_exp F x y) (integrable_fourierPhase_mul F x)
    have h2 := integral_sub ((integrable_fourierPhase_exp F x y).sub (integrable_fourierPhase_mul F x))
      (integrable_fourierPhase_deriv F x y)
    calc
      _ = (∫ w, fourierPhase w x * (𝓕 F w * cexp (⟪(2 * Real.pi) • w, y⟫ * I))) -
          (∫ w, fourierPhase w x * 𝓕 F w) -
          ∫ w, fourierPhase w x * ((2 * (Real.pi : ℂ) * I) * (⟪w, y⟫ : ℂ) * 𝓕 F w) := by
        linear_combination h1 + h2
      _ = _ := by
        rw [integral_fourierPhase_exp (d := d), integral_fourierPhase (d := d),
          ← fderiv_fourier, Set.indicator_of_mem hmem]
  · have hnot : y ∉ {y : EuclideanSpace ℝ (Fin d) | ‖y‖ ≤ 1} := hy
    have hfun : (fun w ↦ fourierPhase w x * (𝓕 F w * levyKernel ((2 * Real.pi) • w) y)) =
        fun w ↦ fourierPhase w x * (𝓕 F w * cexp (⟪(2 * Real.pi) • w, y⟫ * I)) -
          fourierPhase w x * 𝓕 F w := by
      funext w
      simp only [levyKernel, Set.indicator_of_notMem hnot]
      ring
    rw [hfun]
    calc
      _ = (∫ w, fourierPhase w x * (𝓕 F w * cexp (⟪(2 * Real.pi) • w, y⟫ * I))) -
          ∫ w, fourierPhase w x * 𝓕 F w :=
        integral_sub (integrable_fourierPhase_exp F x y) (integrable_fourierPhase_mul F x)
      _ = _ := by
        rw [integral_fourierPhase_exp (d := d), integral_fourierPhase (d := d),
          Set.indicator_of_notMem hnot, sub_zero]

/-- The jump term of the Lévy exponent, integrated against `e^{2πi⟨w, x⟩} 𝓕F(w)`, gives the integral
of `F(x + y) - F(x) - 1{|y| ≤ 1} F'(x) y` with respect to the Lévy measure. -/
private lemma integral_fourier_jump {d : ℕ} (T : LevyTriple d)
    (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ w, fourierPhase w x * (𝓕 F w * ∫ y, levyKernel ((2 * Real.pi) • w) y ∂T.levy)) =
      ∫ y, (F (x + y) - F x - {y | ‖y‖ ≤ 1}.indicator (fun y ↦ fderiv ℝ F x y) y) ∂T.levy := by
  have hσ : SigmaFinite T.levy := sigmaFinite_of_isLevyMeasure T.isLevyMeasure
  calc
    _ = ∫ w, ∫ y, fourierPhase w x * (𝓕 F w * levyKernel ((2 * Real.pi) • w) y) ∂T.levy := by
      apply integral_congr_ae
      filter_upwards with w
      rw [integral_const_mul, integral_const_mul]
    _ = ∫ y, (∫ w, fourierPhase w x * (𝓕 F w * levyKernel ((2 * Real.pi) • w) y) ∂volume) ∂T.levy :=
      integral_integral_swap (integrable_fourierPhase_levyKernel_prod T F x)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [integral_fourier_levyKernel (d := d)]

/-- The integrand of `integral_fourier_secondDeriv` is integrable. -/
private lemma integrable_fourier_quadratic {d : ℕ} (T : LevyTriple d)
    (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun w ↦ fourierPhase w x * (𝓕 F w *
      (-(((∑ i, ∑ j, ((2 * Real.pi) • w) i * T.cov i j * ((2 * Real.pi) • w) j : ℝ) : ℂ) / 2)))) volume := by
  let A : ℝ := ∑ i, ∑ j, |T.cov i j|
  have hdom : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (A / 2) * (‖(2 * Real.pi) • w‖ ^ 2 * ‖𝓕 F w‖)) volume := by
    have h2 := (𝓕 F).integrable_pow_mul volume 2
    have hscale : (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖(2 * Real.pi) • w‖ ^ 2 * ‖𝓕 F w‖) =
        fun w ↦ (2 * Real.pi) ^ 2 * (‖w‖ ^ 2 * ‖𝓕 F w‖) := by
      funext w
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)]
      ring
    refine Integrable.congr ((h2.const_mul ((2 * Real.pi) ^ 2)).const_mul (A / 2))
      (ae_of_all _ fun w ↦ ?_)
    exact congrArg (A / 2 * ·) (congrFun hscale w).symm
  refine Integrable.mono' hdom (by fun_prop) (ae_of_all _ fun w ↦ ?_)
  have hsum : |∑ i, ∑ j, ((2 * Real.pi) • w) i * T.cov i j * ((2 * Real.pi) • w) j| ≤
      A * ‖(2 * Real.pi) • w‖ ^ 2 := by
    let u := (2 * Real.pi) • w
    calc
      _ ≤ ∑ i, ∑ j, |u i * T.cov i j * u j| := by
        exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, ∑ j, |T.cov i j| * (|u i| * |u j|) := by
        apply Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [abs_mul]
        ring
      _ ≤ ∑ i, ∑ j, |T.cov i j| * ‖u‖ ^ 2 := by
        apply Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc
          |u i| * |u j| ≤ ‖u‖ * ‖u‖ := by
            gcongr
            · have h := abs_real_inner_le_norm u (EuclideanSpace.single i (1 : ℝ))
              simpa [PiLp.inner_apply] using h
            · have h := abs_real_inner_le_norm u (EuclideanSpace.single j (1 : ℝ))
              simpa [PiLp.inner_apply] using h
          _ = ‖u‖ ^ 2 := by ring
      _ = A * ‖(2 * Real.pi) • w‖ ^ 2 := by simp only [A, u, ← Finset.sum_mul]
  rw [norm_mul, norm_mul, fourierPhase, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_neg, Complex.norm_div, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_ofNat]
  calc
    _ ≤ ‖𝓕 F w‖ * ((A * ‖(2 * Real.pi) • w‖ ^ 2) / 2) := by
      gcongr
    _ = (A / 2) * (‖(2 * Real.pi) • w‖ ^ 2 * ‖𝓕 F w‖) := by ring

/-- For a complex Schwartz function `F`, `∫ e^{2πi⟨w, x⟩} 𝓕F(w) ψ(2πw) dw` is the sum of the drift,
Gaussian and jump terms of the Lévy operator applied to `F` at `x`. -/
private lemma integral_fourier_levyExponent {d : ℕ} (T : LevyTriple d)
    (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ w, fourierPhase w x * (𝓕 F w * levyExponent T ((2 * Real.pi) • w))) =
      fderiv ℝ F x T.drift +
        (1 / 2 : ℂ) * ∑ i, ∑ j, (T.cov i j : ℂ) *
          iteratedFDeriv ℝ 2 F x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] +
        ∫ y, (F (x + y) - F x - {y | ‖y‖ ≤ 1}.indicator (fun y ↦ fderiv ℝ F x y) y) ∂T.levy := by
  let D : EuclideanSpace ℝ (Fin d) → ℂ := fun w ↦
    fourierPhase w x * ((2 * (Real.pi : ℂ) * I) * (⟪w, T.drift⟫ : ℂ) * 𝓕 F w)
  let Q : EuclideanSpace ℝ (Fin d) → ℂ := fun w ↦ fourierPhase w x * (𝓕 F w *
    (-(((∑ i, ∑ j, ((2 * Real.pi) • w) i * T.cov i j * ((2 * Real.pi) • w) j : ℝ) : ℂ) / 2)))
  let J : EuclideanSpace ℝ (Fin d) → ℂ := fun w ↦
    fourierPhase w x * (𝓕 F w * ∫ y, levyKernel ((2 * Real.pi) • w) y ∂T.levy)
  have hsmul (r : ℝ) (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) : (r • v) i = r * v i := rfl
  have hfun : (fun w ↦ fourierPhase w x * (𝓕 F w * levyExponent T ((2 * Real.pi) • w))) =
      fun w ↦ D w + Q w + J w := by
    funext w
    dsimp [D, Q, J]
    unfold levyExponent
    unfold levyKernel
    simp only [inner_smul_left, starRingEnd_apply, star_trivial, hsmul]
    push_cast
    ring
  have hD : Integrable D volume := by
    dsimp [D]
    exact integrable_fourierPhase_deriv F x T.drift
  have hQ : Integrable Q volume := integrable_fourier_quadratic T F x
  have hJ : Integrable J volume := by
    have h := (integrable_fourierPhase_mul_levyExponent T F x).sub (hD.add hQ)
    refine h.congr (ae_of_all _ fun w ↦ ?_)
    change fourierPhase w x * (𝓕 F w * levyExponent T ((2 * Real.pi) • w)) -
      (D w + Q w) = J w
    rw [show fourierPhase w x * (𝓕 F w * levyExponent T ((2 * Real.pi) • w)) = D w + Q w + J w from
      congrFun hfun w]
    ring
  rw [hfun]
  have hadd1 := integral_add hD hQ
  have hadd2 := integral_add (hD.add hQ) hJ
  have hDi : (∫ w, D w) = fderiv ℝ F x T.drift := by
    dsimp [D]
    exact (fderiv_fourier F x T.drift).symm
  have hQi : (∫ w, Q w) = (1 / 2 : ℂ) * ∑ i, ∑ j, (T.cov i j : ℂ) *
      iteratedFDeriv ℝ 2 F x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
    dsimp [Q]
    exact integral_fourier_secondDeriv T F x
  have hJi : (∫ w, J w) =
      ∫ y, (F (x + y) - F x - {y | ‖y‖ ≤ 1}.indicator (fun y ↦ fderiv ℝ F x y) y) ∂T.levy := by
    dsimp [J]
    exact integral_fourier_jump T F x
  calc
    _ = (∫ w, D w) + (∫ w, Q w) + ∫ w, J w := by linear_combination hadd1 + hadd2
    _ = _ := by rw [hDi, hQi, hJi]

/-- If the Schwartz function `F` is the real smooth function `f` seen as complex-valued, then the
iterated derivatives of `F` are those of `f`. -/
private lemma iteratedFDeriv_ofReal {d n : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hF : (F : EuclideanSpace ℝ (Fin d) → ℂ) = fun z ↦ (f z : ℂ))
    (x : EuclideanSpace ℝ (Fin d)) (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ n F x v = (iteratedFDeriv ℝ n f x v : ℂ) := by
  have hcomp := Complex.ofRealCLM.iteratedFDeriv_comp_left (n := ∞) (f := f) (x := x)
    hf.contDiffAt (i := n) (WithTop.coe_le_coe.mpr (ENat.natCast_lt_top n).le)
  have hv := congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦
    EuclideanSpace ℝ (Fin d)) ℂ ↦ L v) hcomp
  rw [hF]
  simpa [Function.comp_def] using hv

/-- If the Schwartz function `F` is the real smooth function `f` seen as complex-valued, then the
derivative of `F` is that of `f`. -/
private lemma fderiv_ofReal {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hF : (F : EuclideanSpace ℝ (Fin d) → ℂ) = fun z ↦ (f z : ℂ))
    (x m : EuclideanSpace ℝ (Fin d)) : fderiv ℝ F x m = (fderiv ℝ f x m : ℂ) := by
  have h := iteratedFDeriv_ofReal (n := 1) hf F hF x ![m]
  simpa [iteratedFDeriv_one_apply] using h

/-- If the Schwartz function `F` is the bounded real smooth function `f` seen as complex-valued,
then `∫ e^{2πi⟨w, x⟩} 𝓕F(w) ψ(2πw) dw` is the Lévy operator applied to `f` at `x`. -/
private lemma integral_fourier_levyOperator_ofReal {d : ℕ} (T : LevyTriple d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hb : ∃ C, ∀ x, |f x| ≤ C) (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hF : (F : EuclideanSpace ℝ (Fin d) → ℂ) = fun z ↦ (f z : ℂ))
    (x : EuclideanSpace ℝ (Fin d)) :
    (∫ w, fourierPhase w x * (𝓕 F w * levyExponent T ((2 * Real.pi) • w))) =
      (T.levyOperator f x : ℂ) := by
  rw [integral_fourier_levyExponent]
  rw [fderiv_ofReal hf F hF]
  have hsecond : ∀ i j : Fin d, iteratedFDeriv ℝ 2 F x
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
      (iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] : ℂ) := by
    intro i j
    exact iteratedFDeriv_ofReal hf F hF x _
  simp_rw [hsecond]
  have hInt : Integrable (fun y ↦ f (x + y) - f x -
      {y | ‖y‖ ≤ 1}.indicator (fun y ↦ fderiv ℝ f x y) y) T.levy :=
    integrable_levyOperator T (hf.of_le (by norm_num)) hb x
  have hjump : (∫ y, (F (x + y) - F x -
      {y | ‖y‖ ≤ 1}.indicator (fun y ↦ fderiv ℝ F x y) y) ∂T.levy) =
      ((∫ y, (f (x + y) - f x - {y | ‖y‖ ≤ 1}.indicator (fun y ↦ fderiv ℝ f x y) y) ∂T.levy : ℝ) : ℂ) := by
    calc
      _ = ∫ y, Complex.ofRealCLM (f (x + y) - f x -
          {y | ‖y‖ ≤ 1}.indicator (fun y ↦ fderiv ℝ f x y) y) ∂T.levy := by
        apply integral_congr_ae
        filter_upwards with y
        rw [congrFun hF (x + y), congrFun hF x]
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_sub]
        congr 2
        by_cases hy : ‖y‖ ≤ 1
        · have hmem : y ∈ {y : EuclideanSpace ℝ (Fin d) | ‖y‖ ≤ 1} := hy
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, fderiv_ofReal hf F hF]
        · have hnot : y ∉ {y : EuclideanSpace ℝ (Fin d) | ‖y‖ ≤ 1} := hy
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot]
          simp
      _ = _ := Complex.ofRealCLM.integral_comp_comm hInt
  rw [hjump]
  unfold LevyTriple.levyOperator
  push_cast
  ring

/-- For a Lévy process `X` with exponent `ψ` and a Schwartz function `F`,
`E F(x + X_h) = ∫ e^{2πi⟨w, x⟩} 𝓕F(w) e^{h ψ(2πw)} dw`. -/
private lemma integral_fourier_expectation {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess X P)
    {T : LevyTriple d} (hT : HasCharacteristics (P.map (X 1)) T)
    (h : ℝ≥0) (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ (a : Ω), F (x + X h a) ∂P) =
      ∫ w, fourierPhase w x * (𝓕 F w * cexp ((h : ℂ) * levyExponent T ((2 * Real.pi) • w))) := by
  have hP := (IsLevyProcess_isProbabilityMeasure_and_aemeasurable hX).1
  have hmeas := (IsLevyProcess_isProbabilityMeasure_and_aemeasurable hX).2
  let _ : IsProbabilityMeasure P := hP
  let H : Ω → EuclideanSpace ℝ (Fin d) → ℂ := fun a w ↦
    fourierPhase w x * (𝓕 F w * cexp (⟪(2 * Real.pi) • w, X h a⟫ * I))
  have hHint : Integrable (Function.uncurry H) (P.prod volume) := by
    have hdom : Integrable (fun z : Ω × EuclideanSpace ℝ (Fin d) ↦ ‖𝓕 F z.2‖)
        (P.prod volume) := (𝓕 F).integrable.norm.comp_snd P
    have hXprod : AEMeasurable (fun z : Ω × EuclideanSpace ℝ (Fin d) ↦ X h z.1)
        (P.prod volume) := (hmeas h).comp_fst
    have he : AEMeasurable (fun z : Ω × EuclideanSpace ℝ (Fin d) ↦
        cexp (⟪(2 * Real.pi) • z.2, X h z.1⟫ * I)) (P.prod volume) := by
      fun_prop
    have hp : Measurable (fun z : Ω × EuclideanSpace ℝ (Fin d) ↦ fourierPhase z.2 x * 𝓕 F z.2) := by
      fun_prop
    have hm := (hp.aemeasurable.mul he).aestronglyMeasurable
    refine Integrable.mono' hdom (hm.congr (ae_of_all _ fun z ↦ by
      rcases z with ⟨a, w⟩
      dsimp [H]
      ring)) ?_
    filter_upwards with z
    rcases z with ⟨a, w⟩
    dsimp [H]
    rw [norm_mul, norm_mul, fourierPhase, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  calc
    _ = ∫ a, (∫ w, H a w ∂volume) ∂P := by
      apply integral_congr_ae
      filter_upwards with a
      exact (integral_fourierPhase_exp F x (X h a)).symm
    _ = ∫ w, (∫ a, H a w ∂P) ∂volume := integral_integral_swap hHint
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with w
      have hchar : (∫ a, cexp (⟪(2 * Real.pi) • w, X h a⟫ * I) ∂P) =
          cexp ((h : ℂ) * levyExponent T ((2 * Real.pi) • w)) := by
        rw [← IsLevyProcess.charFun_eq hX hT h]
        rw [charFun_apply]
        have hm := (integral_map (hmeas h)
          (f := fun z : EuclideanSpace ℝ (Fin d) ↦ cexp (⟪z, (2 * Real.pi) • w⟫ * I))
          (by fun_prop)).symm
        simpa only [real_inner_comm] using hm
      dsimp [H]
      rw [integral_const_mul, integral_const_mul, hchar]

/-- If `U_t f(x) = E f(x + X_t)` for a Lévy process `X` with exponent `ψ`, and `f` seen as
complex-valued is the Schwartz function `F`, then
`(U_h f - f)(x) / h = ∫ e^{2πi⟨w, x⟩} 𝓕F(w) (e^{h ψ(2πw)} - 1) / h dw`. -/
private lemma semigroup_differenceQuotient_fourier {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {U : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)}
    (hX : IsLevyProcess X P) {T : LevyTriple d} (hT : HasCharacteristics (P.map (X 1)) T)
    (hU : ∀ t f x, U t f x = ∫ (a : Ω), f (x + X t a) ∂P)
    (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hF : (F : EuclideanSpace ℝ (Fin d) → ℂ) = fun z ↦ (f z : ℂ))
    {h : ℝ≥0} (x : EuclideanSpace ℝ (Fin d)) :
    (((h : ℝ)⁻¹ • (U h f - f) x : ℝ) : ℂ) =
      ∫ w, fourierPhase w x * (𝓕 F w *
        (((h : ℝ) : ℂ)⁻¹ * (cexp ((h : ℂ) * levyExponent T ((2 * Real.pi) • w)) - 1))) := by
  have hP := (IsLevyProcess_isProbabilityMeasure_and_aemeasurable hX).1
  have hmeas := (IsLevyProcess_isProbabilityMeasure_and_aemeasurable hX).2
  let _ : IsProbabilityMeasure P := hP
  have hInt : Integrable (fun a ↦ f (x + X h a)) P := by
    refine Integrable.of_bound ?_ ‖f‖ ?_
    · exact (f.continuous.measurable.comp_aemeasurable
        ((measurable_const_add x).comp_aemeasurable (hmeas h))).aestronglyMeasurable
    · filter_upwards with a
      change ‖f.toBCF (x + X h a)‖ ≤ ‖f‖
      exact f.toBCF.norm_coe_le_norm (x + X h a)
  have hFint : Integrable (fun a ↦ F (x + X h a)) P := by
    have hc := Complex.ofRealCLM.integrable_comp hInt
    exact hc.congr (ae_of_all _ fun a ↦ (congrFun hF _).symm)
  have hmain : (((h : ℝ)⁻¹ • (U h f - f) x : ℝ) : ℂ) =
      ((h : ℝ) : ℂ)⁻¹ * ((∫ (a : Ω), F (x + X h a) ∂P) - F x) := by
    simp only [ZeroAtInftyContinuousMap.sub_apply, hU]
    change Complex.ofRealCLM (((h : ℝ)⁻¹) • ((∫ a, f (x + X h a) ∂P) - f x)) = _
    rw [map_smul, map_sub]
    simp only [Complex.real_smul, Complex.ofReal_inv]
    change ((h : ℝ) : ℂ)⁻¹ * (Complex.ofRealCLM (∫ a, f (x + X h a) ∂P) -
      Complex.ofRealCLM (f x)) = _
    rw [← Complex.ofRealCLM.integral_comp_comm hInt]
    rw [hF]
    simp only [Complex.ofRealCLM_apply]
  rw [hmain, integral_fourier_expectation hX hT]
  have hexp : Integrable (fun w ↦ fourierPhase w x *
      (𝓕 F w * cexp ((h : ℂ) * levyExponent T ((2 * Real.pi) • w)))) volume := by
    have hψ : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦
        cexp ((h : ℂ) * levyExponent T ((2 * Real.pi) • w)) :=
      Complex.continuous_exp.comp (continuous_const.mul ((continuous_levyExponent T).comp (by fun_prop)))
    have hmeas : AEStronglyMeasurable (fun w ↦ fourierPhase w x *
        (𝓕 F w * cexp ((h : ℂ) * levyExponent T ((2 * Real.pi) • w)))) volume :=
      ((continuous_fourierPhase_left x).mul ((𝓕 F).continuous.mul hψ)).aestronglyMeasurable
    refine Integrable.mono' (𝓕 F).integrable.norm hmeas (ae_of_all _ fun w ↦ ?_)
    rw [norm_mul, norm_mul, fourierPhase, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hre : ((h : ℂ) * levyExponent T ((2 * Real.pi) • w)).re ≤ 0 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos h.coe_nonneg (re_levyExponent_nonpos hX hT _)
    have he : ‖cexp ((h : ℂ) * levyExponent T ((2 * Real.pi) • w))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      simpa using Real.exp_le_one_iff.mpr hre
    calc
      _ ≤ ‖𝓕 F w‖ * 1 := mul_le_mul_of_nonneg_left he (norm_nonneg _)
      _ = ‖𝓕 F w‖ := mul_one _
  have hfun : (fun w ↦ fourierPhase w x * (𝓕 F w *
      (((h : ℝ) : ℂ)⁻¹ * (cexp ((h : ℂ) * levyExponent T ((2 * Real.pi) • w)) - 1)))) =
      fun w ↦ ((h : ℝ) : ℂ)⁻¹ *
        (fourierPhase w x * (𝓕 F w * cexp ((h : ℂ) * levyExponent T ((2 * Real.pi) • w))) -
          fourierPhase w x * 𝓕 F w) := by
    funext w
    ring
  rw [hfun, integral_const_mul, integral_sub hexp (integrable_fourierPhase_mul F x),
    integral_fourierPhase]

/-- The integrand on the right of `semigroup_differenceQuotient_fourier` is integrable for `h > 0`.
-/
private lemma integrable_fourier_expQuotient {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess X P)
    {T : LevyTriple d} (hT : HasCharacteristics (P.map (X 1)) T)
    (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d))
    {h : ℝ≥0} (hh : 0 < h) :
    Integrable (fun w ↦ fourierPhase w x * (𝓕 F w *
      (((h : ℝ) : ℂ)⁻¹ * (cexp ((h : ℂ) * levyExponent T ((2 * Real.pi) • w)) - 1)))) volume := by
  have hψ : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦ levyExponent T ((2 * Real.pi) • w) :=
    (continuous_levyExponent T).comp (by fun_prop)
  have hmeas : AEStronglyMeasurable (fun w ↦ fourierPhase w x * (𝓕 F w *
      (((h : ℝ) : ℂ)⁻¹ * (cexp ((h : ℂ) * levyExponent T ((2 * Real.pi) • w)) - 1)))) volume := by
    have hquot : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦
        ((h : ℝ) : ℂ)⁻¹ * (cexp ((h : ℂ) * levyExponent T ((2 * Real.pi) • w)) - 1) :=
      continuous_const.mul ((Complex.continuous_exp.comp (continuous_const.mul hψ)).sub continuous_const)
    exact ((continuous_fourierPhase_left x).mul ((𝓕 F).continuous.mul hquot)).aestronglyMeasurable
  refine Integrable.mono' (integrable_norm_fourier_mul_levyExponent T F) hmeas
    (ae_of_all _ fun w ↦ ?_)
  rw [norm_mul, norm_mul, fourierPhase, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact mul_le_mul_of_nonneg_left (norm_exp_sub_one_div_le (re_levyExponent_nonpos hX hT _) hh)
    (norm_nonneg _)

/-- As `h ↓ 0`, `∫ e^{2πi⟨w, x⟩} 𝓕F(w) (e^{h ψ(2πw)} - 1) / h dw` tends to
`∫ e^{2πi⟨w, x⟩} 𝓕F(w) ψ(2πw) dw`, uniformly in `x`, where `ψ` is the exponent of a Lévy process. -/
private lemma tendstoUniformly_fourier_differenceQuotient {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess X P)
    {T : LevyTriple d} (hT : HasCharacteristics (P.map (X 1)) T)
    (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    TendstoUniformly
      (fun h : ℝ≥0 ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ w, fourierPhase w x * (𝓕 F w *
          (((h : ℝ) : ℂ)⁻¹ * (cexp ((h : ℂ) * levyExponent T ((2 * Real.pi) • w)) - 1))))
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ w, fourierPhase w x * (𝓕 F w * levyExponent T ((2 * Real.pi) • w))) (𝓝[>] 0) := by
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ := fun x w ↦
    fourierPhase w x * (𝓕 F w * levyExponent T ((2 * Real.pi) • w))
  let A : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ := fun h x w ↦
    fourierPhase w x * (𝓕 F w *
      (((h : ℝ) : ℂ)⁻¹ * (cexp ((h : ℂ) * levyExponent T ((2 * Real.pi) • w)) - 1)))
  let x : EuclideanSpace ℝ (Fin d) := Classical.choice (inferInstance : Nonempty (EuclideanSpace ℝ (Fin d)))
  let H : EuclideanSpace ℝ (Fin d) → ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x h w ↦ G x w - A h x w
  have hF_meas : ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), AEStronglyMeasurable (fun w ↦ ‖H x h w‖) volume := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact ((integrable_fourierPhase_mul_levyExponent T F _).sub
      (integrable_fourier_expQuotient hX hT F _ hh)).norm.aestronglyMeasurable
  have h_bound : ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), ∀ᵐ w : EuclideanSpace ℝ (Fin d),
      ‖‖H x h w‖‖ ≤ 2 * (‖𝓕 F w‖ * ‖levyExponent T ((2 * Real.pi) • w)‖) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    filter_upwards with w
    rw [norm_norm]
    have hA : ‖A h x w‖ ≤ ‖𝓕 F w‖ * ‖levyExponent T ((2 * Real.pi) • w)‖ := by
      dsimp [A]
      rw [norm_mul, norm_mul, fourierPhase, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact mul_le_mul_of_nonneg_left (norm_exp_sub_one_div_le (re_levyExponent_nonpos hX hT _) hh)
        (norm_nonneg _)
    have hG : ‖G x w‖ = ‖𝓕 F w‖ * ‖levyExponent T ((2 * Real.pi) • w)‖ := by
      dsimp [G]
      rw [norm_mul, norm_mul, fourierPhase, Complex.norm_exp_ofReal_mul_I, one_mul]
    calc
      ‖H x h w‖ ≤ ‖G x w‖ + ‖A h x w‖ := norm_sub_le _ _
      _ ≤ ‖𝓕 F w‖ * ‖levyExponent T ((2 * Real.pi) • w)‖ +
          ‖𝓕 F w‖ * ‖levyExponent T ((2 * Real.pi) • w)‖ := by rw [hG]; gcongr
      _ = 2 * (‖𝓕 F w‖ * ‖levyExponent T ((2 * Real.pi) • w)‖) := by ring
  have h_lim : ∀ᵐ w : EuclideanSpace ℝ (Fin d), Tendsto (fun h ↦ ‖H x h w‖) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards with w
    have hz := tendsto_exp_sub_one_div (levyExponent T ((2 * Real.pi) • w))
    have hA : Tendsto (fun h : ℝ≥0 ↦ A h x w) (𝓝[>] 0) (𝓝 (G x w)) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.mul hz)
    have hsub : Tendsto (fun h : ℝ≥0 ↦ G x w - A h x w) (𝓝[>] 0) (𝓝 (G x w - G x w)) :=
      tendsto_const_nhds.sub hA
    simpa using hsub.norm
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (l := 𝓝[>] (0 : ℝ≥0))
    (fun w ↦ 2 * (‖𝓕 F w‖ * ‖levyExponent T ((2 * Real.pi) • w)‖)) hF_meas h_bound
    ((integrable_norm_fourier_mul_levyExponent T F).const_mul 2) h_lim
  simp only [integral_zero] at hDCT
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hev := Metric.tendsto_nhds.mp hDCT ε hε
  filter_upwards [hev, self_mem_nhdsWithin] with h hh hpos
  intro y
  have hdiff : (∫ w, G y w) - (∫ w, A h y w) = ∫ w, H y h w :=
    (integral_sub (integrable_fourierPhase_mul_levyExponent T F y)
      (integrable_fourier_expQuotient hX hT F y hpos)).symm
  have hnorm : (∫ w, ‖H y h w‖) = ∫ w, ‖H x h w‖ := by
    apply integral_congr_ae
    filter_upwards with w
    dsimp [H, G, A]
    rw [show fourierPhase w y * (𝓕 F w * levyExponent T ((2 * Real.pi) • w)) -
        fourierPhase w y * (𝓕 F w * (((h : ℝ) : ℂ)⁻¹ *
          (cexp ((h : ℂ) * levyExponent T ((2 * Real.pi) • w)) - 1))) =
        fourierPhase w y * ((𝓕 F w * levyExponent T ((2 * Real.pi) • w)) -
          (𝓕 F w * (((h : ℝ) : ℂ)⁻¹ *
            (cexp ((h : ℂ) * levyExponent T ((2 * Real.pi) • w)) - 1)))) by ring]
    rw [show fourierPhase w x * (𝓕 F w * levyExponent T ((2 * Real.pi) • w)) -
        fourierPhase w x * (𝓕 F w * (((h : ℝ) : ℂ)⁻¹ *
          (cexp ((h : ℂ) * levyExponent T ((2 * Real.pi) • w)) - 1))) =
        fourierPhase w x * ((𝓕 F w * levyExponent T ((2 * Real.pi) • w)) -
          (𝓕 F w * (((h : ℝ) : ℂ)⁻¹ *
            (cexp ((h : ℂ) * levyExponent T ((2 * Real.pi) • w)) - 1)))) by ring]
    simp only [norm_mul, fourierPhase, Complex.norm_exp_ofReal_mul_I, one_mul]
  change dist (∫ w, G y w) (∫ w, A h y w) < ε
  rw [dist_eq_norm, hdiff]
  calc
    ‖∫ w, H y h w‖ ≤ ∫ w, ‖H y h w‖ := norm_integral_le_integral_norm _
    _ = ∫ w, ‖H x h w‖ := hnorm
    _ < ε := by
      have hnon : 0 ≤ ∫ w, ‖H x h w‖ := integral_nonneg fun w ↦ norm_nonneg _
      simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnon] using hh

/-- Step for [kallenberg2021], Theorem 17.10 (iii): a smooth function with compact support is in the
generator domain, the generator is the Lévy operator there, and the jump integrand is integrable. -/
theorem semigroupGenerator_eq_levyOperator_of_hasCompactSupport {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {U : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)}
    (hX : IsLevyProcess X P) {T : LevyTriple d} (hT : HasCharacteristics (P.map (X 1)) T)
    (hU : ∀ t f x, U t f x = ∫ a, f (x + X t a) ∂P)
    (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport (f : EuclideanSpace ℝ (Fin d) → ℝ)) :
    ∃ h : f ∈ (semigroupGenerator U).domain, ∀ x,
      Integrable (fun y ↦ f (x + y) - f x - {y | ‖y‖ ≤ 1}.indicator (fun y ↦ fderiv ℝ f x y) y) T.levy ∧
        semigroupGenerator U ⟨f, h⟩ x = T.levyOperator f x := by
  have hcompC : HasCompactSupport (Complex.ofRealCLM ∘ (f : EuclideanSpace ℝ (Fin d) → ℝ)) :=
    hcomp.comp_left rfl
  let F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := hcompC.toSchwartzMap (by fun_prop)
  have hF : (F : EuclideanSpace ℝ (Fin d) → ℂ) = fun z ↦ (f z : ℂ) := rfl
  have hb : ∃ C, ∀ x, |f x| ≤ C := by
    refine ⟨‖f‖, fun x ↦ ?_⟩
    change ‖f.toBCF x‖ ≤ ‖f‖
    exact f.toBCF.norm_coe_le_norm x
  have huC := tendstoUniformly_fourier_differenceQuotient hX hT F
  have huR0 := Complex.uniformContinuous_re.comp_tendstoUniformly huC
  have huB : TendstoUniformly (fun h : ℝ≥0 ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
      (h : ℝ)⁻¹ • (U h f - f) x) (fun x : EuclideanSpace ℝ (Fin d) ↦ T.levyOperator f x)
      (𝓝[>] 0) := by
    convert huR0 using 1
    · funext h x
      change _ = Complex.re (∫ w, fourierPhase w x * (𝓕 F w *
        (((h : ℝ) : ℂ)⁻¹ * (cexp ((h : ℂ) * levyExponent T ((2 * Real.pi) • w)) - 1))))
      rw [← semigroup_differenceQuotient_fourier hX hT hU f F hF]
      rfl
    · funext x
      change _ = Complex.re (∫ w, fourierPhase w x * (𝓕 F w * levyExponent T ((2 * Real.pi) • w)))
      rw [integral_fourier_levyOperator_ofReal T hf hb F hF]
      rfl
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ T.levyOperator f x) :=
    huB.continuous (Frequently.of_forall fun h ↦ ((h : ℝ)⁻¹ • (U h f - f)).continuous)
  have hzero : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ T.levyOperator f x)
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev := (Metric.tendstoUniformly_iff.mp huB) (ε / 2) (half_pos hε)
    obtain ⟨h, hh⟩ := hev.exists
    have hQ := Metric.tendsto_nhds.mp (zero_at_infty ((h : ℝ)⁻¹ • (U h f - f)))
      (ε / 2) (half_pos hε)
    filter_upwards [hQ] with x hx
    calc
      dist (T.levyOperator f x) 0 ≤ dist (T.levyOperator f x) ((h : ℝ)⁻¹ • (U h f - f) x) +
          dist ((h : ℝ)⁻¹ • (U h f - f) x) 0 := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hh x) hx
      _ = ε := add_halves _
  let g : C₀(EuclideanSpace ℝ (Fin d), ℝ) :=
    ⟨⟨fun x ↦ T.levyOperator f x, hcont⟩, hzero⟩
  have hlim : Tendsto (fun h : ℝ≥0 ↦ (h : ℝ)⁻¹ • (U h f - f)) (𝓝[>] 0) (𝓝 g) :=
    ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mpr (by
      convert huB using 1)
  have hmem : f ∈ (semigroupGenerator U).domain := ⟨g, hlim⟩
  refine ⟨hmem, fun x ↦ ⟨integrable_levyOperator T (hf.of_le (by norm_num)) hb x, ?_⟩⟩
  have hg : semigroupGenerator U ⟨f, hmem⟩ = g :=
    tendsto_nhds_unique (⟨f, hmem⟩ : (semigroupGenerator U).domain).2.choose_spec hlim
  change semigroupGenerator U ⟨f, hmem⟩ x = T.levyOperator f x
  rw [hg]
  rfl

/-- [kallenberg2021], Theorem 17.10 (iii): every smooth function vanishing at infinity with all its
derivatives is in the generator domain, and the generator is the Lévy operator. -/
theorem IsLevyProcess_semigroupGenerator_eq_levyOperator {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {U : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)}
    (hX : IsLevyProcess X P) {T : LevyTriple d} (hT : HasCharacteristics (P.map (X 1)) T)
    (hU : ∀ t f x, U t f x = ∫ a, f (x + X t a) ∂P)
    {f : C₀(EuclideanSpace ℝ (Fin d), ℝ)}
    (hf : f ∈ ZeroAtInftyContinuousMap.smoothSubmodule (EuclideanSpace ℝ (Fin d))) :
    ∃ h : f ∈ (semigroupGenerator U).domain, ∀ x,
      Integrable (fun y ↦ f (x + y) - f x - {y | ‖y‖ ≤ 1}.indicator (fun y ↦ fderiv ℝ f x y) y) T.levy ∧
        semigroupGenerator U ⟨f, h⟩ x = T.levyOperator f x := by
  obtain ⟨V, hV, hFeller, _⟩ := IsLevyProcess_exists_isFellerSemigroup hX
  have hUV : U = V := by
    ext g x
    rw [hU, hV]
  subst V
  obtain ⟨χ, hχ, hcomp, hχ0, hχ1, V, hVopen, hball, hχV⟩ :=
    exists_smooth_cutoff (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  let g : ℕ → C₀(EuclideanSpace ℝ (Fin d), ℝ) := fun n ↦
    { toContinuousMap :=
        ⟨fun y ↦ χ ((n + 1 : ℝ)⁻¹ • y) * f y,
          ((hχ.comp (by fun_prop)).mul hf.1).continuous⟩
      zero_at_infty' := ((hcomp.comp_smul (inv_ne_zero (by positivity))).mul_right).is_zero_at_infty }
  have hg_smooth (n : ℕ) : ContDiff ℝ ∞ (g n) := (hχ.comp (by fun_prop)).mul hf.1
  have hg_comp (n : ℕ) : HasCompactSupport (g n) :=
    (hcomp.comp_smul (inv_ne_zero (by positivity))).mul_right
  choose hd hdA using fun n ↦ semigroupGenerator_eq_levyOperator_of_hasCompactSupport
    hX hT hU (g n) (hg_smooth n) (hg_comp n)
  have hu0' : TendstoUniformly (fun n ↦ g n) f atTop :=
    tendstoUniformly_cutoff hf hχ hcomp hχ0 hχ1 hVopen hball hχV
  have hb : ∃ C, ∀ x, |f x| ≤ C := ⟨‖f‖, norm_apply_le_norm_zeroAtInfty f⟩
  have hB : TendstoUniformly (fun n x ↦ T.levyOperator (g n) x)
      (fun x ↦ T.levyOperator f x) atTop :=
    tendstoUniformly_levyOperator_cutoff hf hχ hcomp hχ0 hχ1 hVopen hball hχV T
  have hcontN (n : ℕ) : Continuous (fun x ↦ T.levyOperator (g n) x) := by
    have hc := (semigroupGenerator U ⟨g n, hd n⟩).continuous
    exact hc.congr fun x ↦ (hdA n x).2
  have hcont : Continuous (fun x ↦ T.levyOperator f x) :=
    hB.continuous (Frequently.of_forall hcontN)
  have hzero : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ T.levyOperator f x)
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev := (Metric.tendstoUniformly_iff.mp hB) (ε / 2) (half_pos hε)
    obtain ⟨n, hn⟩ := hev.exists
    have hQ := Metric.tendsto_nhds.mp (zero_at_infty (semigroupGenerator U ⟨g n, hd n⟩))
      (ε / 2) (half_pos hε)
    filter_upwards [hQ] with x hx
    calc
      dist (T.levyOperator f x) 0 ≤ dist (T.levyOperator f x) (T.levyOperator (g n) x) +
          dist (T.levyOperator (g n) x) 0 := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hn x) (by simpa only [hdA n x] using hx)
      _ = ε := add_halves _
  let gB : C₀(EuclideanSpace ℝ (Fin d), ℝ) :=
    ⟨⟨fun x ↦ T.levyOperator f x, hcont⟩, hzero⟩
  have hfg : Tendsto g atTop (𝓝 f) :=
    ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mpr hu0'
  have hAg : Tendsto (fun n ↦ semigroupGenerator U ⟨g n, hd n⟩) atTop (𝓝 gB) := by
    apply ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mpr
    convert hB using 1
    · funext n x
      exact (hdA n x).2
  have hp : Tendsto (fun n ↦ (g n, semigroupGenerator U ⟨g n, hd n⟩)) atTop (𝓝 (f, gB)) := by
    rw [nhds_prod_eq]
    exact hfg.prodMk hAg
  have hgraph : (f, gB) ∈ (semigroupGenerator U).graph := by
    apply (isClosed_semigroupGenerator hFeller).mem_of_tendsto hp
    filter_upwards with n
    exact (LinearPMap.mem_graph_iff _).mpr ⟨⟨g n, hd n⟩, rfl, rfl⟩
  obtain ⟨y, hy, hyA⟩ := (LinearPMap.mem_graph_iff _).mp hgraph
  have hyf : (y : C₀(EuclideanSpace ℝ (Fin d), ℝ)) = f := hy
  have hmem : f ∈ (semigroupGenerator U).domain := by rw [← hyf]; exact y.2
  refine ⟨hmem, fun x ↦ ⟨integrable_levyOperator T (hf.1.of_le (by simp)) hb x, ?_⟩⟩
  have hy' : (⟨f, hmem⟩ : (semigroupGenerator U).domain) = y := Subtype.ext hyf.symm
  rw [hy', hyA]
  rfl

end Kallenberg.Internal.Feller
