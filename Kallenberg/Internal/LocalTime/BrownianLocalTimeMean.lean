/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.Internal.LocalTime.ProcessCompositionIntegrands
public import Kallenberg.Internal.BrownianCalculus.Covariation
public import Kallenberg.Internal.Semimartingales.PathIntegrals
public import Kallenberg.StochasticCalculus.MartingaleIntegral
public import Kallenberg.StochasticCalculus.QuadraticVariation
public import Kallenberg.Internal.StochasticCalculus.CovariationStopping
public import Kallenberg.Internal.StochasticCalculus.Zero
public import Kallenberg.Internal.Brownian.BrownianMotion
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Auxiliary results: Mean of the Brownian local time

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.TanakaFormula`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

open Kallenberg.Internal.StochasticCalculus

section Stochastic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- The standard Gaussian density on `ℝ`. -/
private lemma gaussianPDFReal_zero_one (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * x ^ 2) := by
  simp only [gaussianPDFReal_def, NNReal.coe_one]
  have h1 : (2 * Real.pi * 1 : ℝ) = 2 * Real.pi := by ring
  have h2 : -((x - 0) ^ 2) / (2 * 1) = -(1 / 2) * x ^ 2 := by ring
  rw [h1, h2]

/-- The integral `∫ x, |x| exp (-x² / 2) dx = 2`. -/
private lemma integral_abs_mul_exp_neg_half_sq :
    ∫ x : ℝ, |x| * Real.exp (-(1 / 2) * x ^ 2) = 2 := by
  have hcomp := integral_comp_abs (f := fun y : ℝ ↦ y * Real.exp (-(1 / 2) * y ^ 2))
  have hfun : (fun x : ℝ ↦ |x| * Real.exp (-(1 / 2) * x ^ 2)) =
      fun x : ℝ ↦ (fun y : ℝ ↦ y * Real.exp (-(1 / 2) * y ^ 2)) |x| := by
    funext x
    simp only [sq_abs]
  rw [hfun, hcomp]
  have hIoi : ∫ x in Ioi (0 : ℝ), x * Real.exp (-(1 / 2) * x ^ 2) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    have hLHS : (∫ x in Ioi (0 : ℝ), x * Real.exp (-(1 / 2) * x ^ 2)) =
        ∫ x in Ioi (0 : ℝ), x ^ (1 : ℝ) * Real.exp (-(1 / 2) * x ^ (2 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [Real.rpow_one, Real.rpow_two]
    rw [hLHS, h]
    norm_num [Real.Gamma_one]
  rw [hIoi]
  norm_num

/-- The first absolute moment of the standard Gaussian law is `√(2 / π)`. -/
private lemma integral_abs_gaussianReal_zero_one :
    ∫ x : ℝ, |x| ∂(gaussianReal 0 1) = √(2 / Real.pi) := by
  have hPDF : ∫ x : ℝ, |x| * gaussianPDFReal 0 1 x = √(2 / Real.pi) := by
    have hfun : (fun x : ℝ ↦ |x| * gaussianPDFReal 0 1 x) =
        fun x : ℝ ↦ (√(2 * Real.pi))⁻¹ * (|x| * Real.exp (-(1 / 2) * x ^ 2)) := by
      funext x
      rw [gaussianPDFReal_zero_one]
      ring
    rw [hfun, integral_const_mul, integral_abs_mul_exp_neg_half_sq]
    have hpos : 0 ≤ (√(2 * Real.pi))⁻¹ * 2 := by positivity
    have hsq : ((√(2 * Real.pi))⁻¹ * 2) ^ 2 = (√(2 / Real.pi)) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp
    exact (sq_eq_sq₀ hpos (Real.sqrt_nonneg _)).mp hsq
  rw [integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) (f := fun x : ℝ ↦ |x|) one_ne_zero]
  simpa [smul_eq_mul, mul_comm] using hPDF

/-- The absolute moment of the standard Gaussian law in `[0, ∞]`. -/
private lemma lintegral_enorm_gaussianReal_zero_one :
    ∫⁻ x, ‖x‖ₑ ∂(gaussianReal 0 1) = ENNReal.ofReal (√(2 / Real.pi)) := by
  have hint : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal' (μ := 0) (v := 1) 1 ENNReal.one_ne_top).integrable (by norm_num)).abs
  calc ∫⁻ x, ‖x‖ₑ ∂(gaussianReal 0 1)
      = ∫⁻ x, ENNReal.ofReal |x| ∂(gaussianReal 0 1) := by
        simp only [Real.enorm_eq_ofReal_abs]
    _ = ENNReal.ofReal (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) :=
        (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ abs_nonneg x)).symm
    _ = ENNReal.ofReal (√(2 / Real.pi)) := by rw [integral_abs_gaussianReal_zero_one]

/-- The absolute moment of `N(0, t)` in `[0, ∞]`. -/
private lemma lintegral_enorm_gaussianReal (t : ℝ≥0) :
    ∫⁻ x, ‖x‖ₑ ∂(gaussianReal 0 t) = ENNReal.ofReal (√(2 * (t : ℝ) / Real.pi)) := by
  have h := Kallenberg.Internal.Brownian.lintegral_enorm_rpow_gaussianReal t (a := 1) zero_le_one
  simp only [ENNReal.rpow_one] at h
  rw [h, lintegral_enorm_gaussianReal_zero_one]
  have ht_rpow : (t : ℝ≥0∞) ^ (1 / 2 : ℝ) = ENNReal.ofReal (√(t : ℝ)) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rw [ENNReal.ofReal_rpow_of_nonneg t.coe_nonneg (by norm_num)]
    congr 1
    rw [Real.sqrt_eq_rpow]
  rw [ht_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  rw [← Real.sqrt_mul t.coe_nonneg]
  congr 1
  ring

omit [IsProbabilityMeasure P] in
/-- The first absolute moment of a real Brownian motion at time `t` is `√(2 t / π)`. -/
private lemma integral_abs_of_isBrownianReal {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (t : ℝ≥0) :
    ∫ ω, |B t ω| ∂P = √(2 * (t : ℝ) / Real.pi) := by
  have hint : Integrable (fun ω ↦ |B t ω|) P := (hB.integrable_eval t).abs
  have hlin : ENNReal.ofReal (∫ ω, |B t ω| ∂P) = ∫⁻ ω, ‖B t ω‖ₑ ∂P := by
    calc ENNReal.ofReal (∫ ω, |B t ω| ∂P)
        = ∫⁻ ω, ENNReal.ofReal |B t ω| ∂P :=
          ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ abs_nonneg _)
      _ = ∫⁻ ω, ‖B t ω‖ₑ ∂P := by simp only [Real.enorm_eq_ofReal_abs]
  have hcomp : ∫⁻ ω, ‖B t ω‖ₑ ∂P = ∫⁻ x, ‖x‖ₑ ∂(gaussianReal 0 t) :=
    (hB.hasLaw_eval t).lintegral_comp (f := fun x : ℝ ↦ ‖x‖ₑ) (by fun_prop)
  have hof : ENNReal.ofReal (∫ ω, |B t ω| ∂P) = ENNReal.ofReal (√(2 * (t : ℝ) / Real.pi)) := by
    rw [hlin, hcomp, lintegral_enorm_gaussianReal]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ abs_nonneg _) (Real.sqrt_nonneg _)).mp hof

/-- Check of `IsSemimartingaleLocalTime`: for an `𝓕`-Brownian motion `B`, the local time at `0` has
mean `E L_t = E |B_t| = (2 t / π)^{1/2}`. So it is not `0`. -/
theorem integrable_and_integral_isSemimartingaleLocalTime_of_isBrownianReal (h𝓕 : 𝓕.IsCompleteFor P)
    {B L : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hB𝓕 : HasIndepFutureIncrements B 𝓕 P)
    (hL : IsSemimartingaleLocalTime 𝓕 P B 0 L) (t : ℝ≥0) :
    Integrable (L t) P ∧ ∫ ω, L t ω ∂P = √(2 * t / Real.pi) := by
  -- `B` is a continuous local martingale with `[B]_t = t`.
  obtain ⟨hB_lm, hB_cov⟩ := isCovariation_brownian hB hB𝓕
  -- A strongly adapted version `B'` of `B` with continuous paths everywhere.
  have hB_ad : StronglyAdapted 𝓕 B := fun s ↦ (hB𝓕.adapted s).stronglyMeasurable
  obtain ⟨B', hB'_ad, hB'_cont, hB'_ind⟩ :=
    Kallenberg.Internal.StochasticCalculus.exists_continuous_indistinguishable h𝓕 hB_ad hB.cont
  have hB'_lm : IsContinuousLocalMartingale 𝓕 P B' :=
    IsContinuousLocalMartingale.congr h𝓕 hB_lm hB'_ind
  have hB'_cov : IsCovariation 𝓕 P B' B' (fun s _ ↦ (s : ℝ)) :=
    IsCovariation.congr h𝓕 hB_cov hB'_ind hB'_ind (Indistinguishable.refl P _)
  -- The progressive version `V' = leftSign(B')` and its stochastic integral `I'`.
  let V' : ℝ≥0 → Ω → ℝ := fun s ω ↦ Real.leftSign (B' s ω)
  have hV'_prog : IsStronglyProgressive 𝓕 V' :=
    isStronglyProgressive_comp_of_continuous hB'_ad hB'_cont measurable_real_leftSign
  have hV'_mart : IsMartingaleIntegrand 𝓕 P B' V' :=
    Kallenberg.Internal.StochasticCalculus.isMartingaleIntegrand_of_bounded h𝓕 hB'_lm hV'_prog
      (Filter.Eventually.of_forall fun ω s ↦ ⟨1, fun r _ ↦ (abs_real_leftSign _).le⟩)
  obtain ⟨I', hI'_stoch, hI'_reg⟩ := exists_isStochasticIntegral h𝓕 hB'_lm hV'_mart
  have hI'_0 : ∀ ω, I' 0 ω = 0 := fun ω ↦ (hI'_reg ω).2
  -- Identify the integral `I` from `hL` with `I'`.
  obtain ⟨I, hI_sm, hL_ind⟩ := hL
  simp only [sub_zero] at hI_sm hL_ind
  have hI_sm_B' : IsSemimartingaleIntegral 𝓕 P B' (fun s ω ↦ Real.leftSign (B s ω)) I :=
    IsSemimartingaleIntegral.congr h𝓕 hI_sm hB'_ind (Indistinguishable.refl P I)
  have hV_eq : ∀ᵐ ω ∂P, ∀ s, Real.leftSign (B s ω) = V' s ω := by
    filter_upwards [hB'_ind] with ω hω s
    rw [hω s]
  have hI_sm_B'V' : IsSemimartingaleIntegral 𝓕 P B' V' I :=
    IsSemimartingaleIntegral.congr_integrand_ae_all hI_sm_B' hV_eq
  have hXdec : IsContinuousSemimartingaleDecomposition 𝓕 P B' B' (fun _ _ ↦ (0 : ℝ)) :=
    Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hB'_lm
  have hAV' : IsVariationIntegrand 𝓕 P (fun _ _ ↦ (0 : ℝ)) V' := by
    refine ⟨hV'_prog, ?_⟩
    filter_upwards with ω s
    rw [Kallenberg.Internal.StochasticCalculus.pathVariationMeasure_const 0]
    simp
  have hI_ind0 : Indistinguishable P I
      fun s ω ↦ I' s ω + finiteVariationIntegral V' (fun _ _ ↦ (0 : ℝ)) s ω :=
    (isSemimartingaleIntegral_iff_of_decomposition h𝓕 hXdec hI'_stoch hAV'
      (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl)
      (Y := I) (I' := I')).mp hI_sm_B'V'
  have hI_ind : Indistinguishable P I I' := by
    filter_upwards [hI_ind0] with ω hω s
    rw [hω s, Kallenberg.Internal.StochasticCalculus.finiteVariationIntegral_zero_right, add_zero]
  -- The quadratic variation of `I'` is `t`; stopping at `t` gives an `L²`-bounded martingale.
  have hI'_cov0 : IsCovariation 𝓕 P I' I'
      (finiteVariationIntegral (fun s ω ↦ V' s ω * V' s ω) (fun s _ ↦ (s : ℝ))) :=
    isCovariation_isStochasticIntegral h𝓕 hI'_stoch hI'_stoch hB'_cov
  have hI'_cov1 : IsCovariation 𝓕 P I' I'
      (finiteVariationIntegral (fun _ _ ↦ (1 : ℝ)) (fun s _ ↦ (s : ℝ))) := by
    refine IsCovariation.congr h𝓕 hI'_cov0 (Indistinguishable.refl P I')
      (Indistinguishable.refl P I') (Filter.Eventually.of_forall fun ω s ↦ ?_)
    congr 1
    funext r x
    exact (pow_two _).symm.trans (real_leftSign_sq (B' r x))
  have hI'_cov : IsCovariation 𝓕 P I' I' (fun s _ ↦ (s : ℝ)) := by
    refine IsCovariation.congr h𝓕 hI'_cov1 (Indistinguishable.refl P I')
      (Indistinguishable.refl P I') (Filter.Eventually.of_forall fun ω s ↦ ?_)
    exact (Kallenberg.Internal.Semimartingales.pathIntegral_one (locallyBoundedVariationOn_of_monotone NNReal.coe_mono)
      NNReal.continuous_coe.isRightContinuous s).trans (by simp)
  let τ : Ω → WithTop ℝ≥0 := fun _ ↦ (t : WithTop ℝ≥0)
  have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_const 𝓕 t
  let M : ℝ≥0 → Ω → ℝ := stoppedProcess I' τ
  let Q : ℝ≥0 → Ω → ℝ := stoppedProcess (fun s _ ↦ (s : ℝ)) τ
  have hM_lm : IsContinuousLocalMartingale 𝓕 P M :=
    Kallenberg.Internal.StochasticCalculus.isContinuousLocalMartingale_stoppedProcess h𝓕
      hI'_stoch.isContinuousLocalMartingale hτ
  have hM_cov : IsCovariation 𝓕 P M M Q :=
    (isCovariation_stoppedProcess h𝓕 hI'_stoch.isContinuousLocalMartingale
      hI'_stoch.isContinuousLocalMartingale hI'_cov hτ).2
  have hM0 : ∀ᵐ ω ∂P, M 0 ω = 0 := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have h0 : M 0 ω = I' 0 ω :=
      stoppedProcess_eq_of_le (u := I') (τ := τ) (i := 0) (WithTop.coe_le_coe.2 (bot_le : (0 : ℝ≥0) ≤ t))
    rw [h0, hI'_0 ω]
  have hQ_term_le (ω : Ω) : terminalValue Q ω ≤ ENNReal.ofReal (t : ℝ) := by
    refine iSup_le fun s ↦ ?_
    have hQval : Q s ω = min (s : ℝ) (t : ℝ) := by
      by_cases hst : (s : ℝ) ≤ (t : ℝ)
      · rw [min_eq_left hst]
        have hle : (s : WithTop ℝ≥0) ≤ τ ω :=
          WithTop.coe_le_coe.2 (NNReal.coe_le_coe.1 hst)
        have hmin : min (s : WithTop ℝ≥0) (τ ω) = (s : WithTop ℝ≥0) := min_eq_left hle
        simp only [Q, stoppedProcess, τ, hmin]
        rfl
      · have hts : (t : ℝ) ≤ (s : ℝ) := le_of_lt (lt_of_not_ge hst)
        rw [min_eq_right hts]
        have hge : τ ω ≤ (s : WithTop ℝ≥0) :=
          WithTop.coe_le_coe.2 (NNReal.coe_le_coe.1 hts)
        have hmin : min (s : WithTop ℝ≥0) (τ ω) = τ ω := min_eq_right hge
        simp only [Q, stoppedProcess, τ, hmin]
        rfl
    rw [hQval]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  have hint : ∫⁻ ω, terminalValue Q ω ∂P < ∞ := by
    calc ∫⁻ ω, terminalValue Q ω ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (t : ℝ) ∂P := lintegral_mono hQ_term_le
      _ = ENNReal.ofReal (t : ℝ) := by simp
      _ < ∞ := ENNReal.ofReal_lt_top
  have hM_l2 : IsL2BoundedContinuousMartingale 𝓕 P M :=
    Kallenberg.Internal.StochasticCalculus.isL2BoundedContinuousMartingale_of_lintegral_covariation
      h𝓕 hM_lm hM0 hM_cov hint
  have hM_mart : Martingale M 𝓕 P := hM_l2.martingale
  have hM_t_eq_I' : M t = I' t := by
    funext ω
    exact stoppedProcess_eq_of_le (u := I') (τ := τ) (i := t) (WithTop.coe_le_coe.2 le_rfl)
  have hI'_int : Integrable (I' t) P := by
    rw [← hM_t_eq_I']
    exact hM_mart.integrable t
  have hM0_eq : M 0 = 0 := by
    funext ω
    have h0 : M 0 ω = I' 0 ω :=
      stoppedProcess_eq_of_le (u := I') (τ := τ) (i := 0) (WithTop.coe_le_coe.2 (bot_le : (0 : ℝ≥0) ≤ t))
    rw [h0, hI'_0 ω]
    rfl
  have hI'_mean : ∫ ω, I' t ω ∂P = 0 := by
    rw [← hM_t_eq_I']
    have hmean : ∫ ω, M t ω ∂P = ∫ ω, M 0 ω ∂P := by
      calc ∫ ω, M t ω ∂P
          = ∫ ω, P[M t | 𝓕 0] ω ∂P := (integral_condExp (𝓕.le 0) (f := M t)).symm
        _ = ∫ ω, M 0 ω ∂P := integral_congr_ae (hM_mart.condExp_ae_eq (bot_le : (0 : ℝ≥0) ≤ t))
    rw [hmean, hM0_eq]
    simp
  -- Identify `L t` and compute its integral.
  have hL_ae : L t =ᵐ[P] fun ω ↦ |B t ω| - I' t ω := by
    filter_upwards [hL_ind.ae_eq_eval t, hI_ind.ae_eq_eval t, hB.eval_zero_ae_eq_zero] with
      ω hLω hIω hB0
    rw [hLω, hIω, hB0]
    simp
  have hsub : Integrable (fun ω ↦ |B t ω| - I' t ω) P :=
    (hB.integrable_eval t).abs.sub hI'_int
  refine ⟨hsub.congr hL_ae.symm, ?_⟩
  rw [integral_congr_ae hL_ae, integral_sub (hB.integrable_eval t).abs hI'_int,
    hI'_mean, sub_zero, integral_abs_of_isBrownianReal hB t]

/-- For an `𝓕`-Brownian motion, the local time at `0` at time `1` is positive with positive
probability. -/
theorem measure_localTime_pos_of_isBrownianReal (h𝓕 : 𝓕.IsCompleteFor P)
    {B L : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hB𝓕 : HasIndepFutureIncrements B 𝓕 P)
    (hL : IsSemimartingaleLocalTime 𝓕 P B 0 L) :
    0 < P {ω | 0 < L 1 ω} := by
  have h := integrable_and_integral_isSemimartingaleLocalTime_of_isBrownianReal h𝓕 hB hB𝓕 hL 1
  by_contra hle
  have hzero : P {ω | 0 < L 1 ω} = 0 := le_antisymm (not_lt.mp hle) bot_le
  have hae_nonpos : ∀ᵐ ω ∂P, L 1 ω ≤ 0 := by
    rw [ae_iff]
    have hset : {ω | ¬ L 1 ω ≤ 0} = {ω | 0 < L 1 ω} := by
      ext ω
      simp
    rw [hset]
    exact hzero
  have hint_le : ∫ ω, L 1 ω ∂P ≤ ∫ ω, (0 : ℝ) ∂P :=
    integral_mono_ae h.1 (integrable_const 0) hae_nonpos
  rw [h.2, integral_zero] at hint_le
  simp only [NNReal.coe_one] at hint_le
  have hpos : 0 < √(2 * (1 : ℝ) / Real.pi) := by
    norm_num
    positivity
  linarith

end Stochastic

end Kallenberg.Internal.LocalTime
