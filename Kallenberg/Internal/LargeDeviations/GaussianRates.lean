/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Auxiliary results: Gaussian vectors: the transform and the two rates

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.SampleMeans`.

* `cumulantTransform_stdGaussian`: the transform of the standard Gaussian law is `x ↦ |x|² / 2`.
* `stdGaussian_limsup_log_measure_norm_ge`: the upper rate of a Gaussian ball.
* `stdGaussian_le_liminf_log_measure_norm_sub_lt`: the lower rate of a Gaussian ball. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real RealInnerProductSpace Topology

namespace Kallenberg.Internal.LargeDeviations

/-- The cumulant-generating function of the standard Gaussian law on a finite-dimensional real inner
product space is `u ↦ |u|² / 2`. -/
private lemma cumulantFunction_stdGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (u : E) :
    cumulantFunction (stdGaussian E) u = ((‖u‖ ^ 2 / 2 : ℝ) : EReal) := by
  let v : NNReal := ⟨‖u‖ ^ 2, sq_nonneg _⟩
  have hv : Real.toNNReal (‖u‖ ^ 2) = v := by
    rw [Real.toNNReal_of_nonneg (sq_nonneg _)]
    rfl
  have hmap : MeasurePreserving (fun z : E ↦ ⟪u, z⟫) (stdGaussian E) (gaussianReal 0 v) := by
    refine ⟨by fun_prop, ?_⟩
    have h := (isGaussian_stdGaussian (E := E)).map_eq_gaussianReal (innerSL ℝ u)
    have h0 : (stdGaussian E)[innerSL ℝ u] = 0 := integral_strongDual_stdGaussian _
    have hvar : Var[innerSL ℝ u; stdGaussian E] = ‖u‖ ^ 2 := by
      rw [variance_dual_stdGaussian, innerSL_apply_norm]
    rw [h0, hvar, hv] at h
    simpa [innerSL_apply_apply] using h
  have hintg : Integrable (fun x : ℝ => Real.exp x) (gaussianReal 0 v) := by
    simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v) 1
  have hintg' : Integrable (fun x : ℝ => Real.exp x) (Measure.map (fun z : E => ⟪u, z⟫) (stdGaussian E)) := by
    rwa [hmap.map_eq]
  have hint : Integrable (fun z : E => Real.exp ⟪u, z⟫) (stdGaussian E) := by
    have h := (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Real.exp x) _)
      (by fun_prop : AEMeasurable (fun z : E => ⟪u, z⟫) (stdGaussian E))).1 hintg'
    simpa [Function.comp_def] using h
  have hintval : ∫ z, Real.exp ⟪u, z⟫ ∂(stdGaussian E) = Real.exp (‖u‖ ^ 2 / 2) := by
    have h := integral_map (μ := stdGaussian E) (φ := fun z : E => ⟪u, z⟫)
      (by fun_prop : AEMeasurable (fun z : E => ⟪u, z⟫) (stdGaussian E))
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Real.exp x)
        (Measure.map (fun z : E => ⟪u, z⟫) (stdGaussian E)))
    rw [hmap.map_eq] at h
    rw [← h]
    have hm := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) 1
    simp only [mgf, one_mul] at hm
    have hv' : (v : ℝ) = ‖u‖ ^ 2 := rfl
    simpa [hv'] using hm
  have hlint : ∫⁻ z, ENNReal.ofReal (Real.exp ⟪u, z⟫) ∂(stdGaussian E) =
      ENNReal.ofReal (Real.exp (‖u‖ ^ 2 / 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun z ↦ (Real.exp_pos _).le)]
    rw [hintval]
  simp only [cumulantFunction, cumulantFunctional, hlint]
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]

/-- [kallenberg2021], Lemma 24.2 (i): the transform `Λ*` of the standard Gaussian law on a Euclidean
space is `x ↦ |x|² / 2`. The book takes the space `ℝ^d`. -/
theorem cumulantTransform_stdGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (x : E) : cumulantTransform (stdGaussian E) x = ((‖x‖ ^ 2 / 2 : ℝ) : EReal) := by
  unfold cumulantTransform legendreFenchel
  apply le_antisymm
  · apply iSup_le
    intro u
    rw [cumulantFunction_stdGaussian u, ← EReal.coe_sub]
    apply EReal.coe_le_coe_iff.mpr
    have hsq : 0 ≤ ‖x - u‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, real_inner_comm] at hsq
    linarith
  · calc ((‖x‖ ^ 2 / 2 : ℝ) : EReal)
        = ((⟪x, x⟫ : ℝ) : EReal) - cumulantFunction (stdGaussian E) x := by
          rw [cumulantFunction_stdGaussian x, ← EReal.coe_sub, real_inner_self_eq_norm_sq]
          congr 1
          ring
      _ ≤ ⨆ u, ((⟪u, x⟫ : ℝ) : EReal) - cumulantFunction (stdGaussian E) u := by
          exact le_iSup_of_le x le_rfl

private lemma lintegral_exp_quadratic_stdGaussian {κ : Type*} [Fintype κ] (a : ℝ) :
    ∫⁻ z : EuclideanSpace ℝ κ, ENNReal.ofReal (Real.exp (a * ‖z‖ ^ 2)) ∂(stdGaussian (EuclideanSpace ℝ κ))
      = ∏ _ : κ, ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (a * t ^ 2)) ∂(gaussianReal 0 1) := by
  have hmap : (Measure.pi (fun _ : κ => gaussianReal 0 1)).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ κ) :=
    map_pi_eq_stdGaussian
  rw [← hmap, lintegral_map]
  · have hprod : ∀ x : κ → ℝ, ENNReal.ofReal (Real.exp (a * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ κ)‖ ^ 2))
        = ∏ i, ENNReal.ofReal (Real.exp (a * (x i) ^ 2)) := by
      intro x
      have hnorm : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ κ)‖ ^ 2 = ∑ i, (x i) ^ 2 := by
        simpa using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x : EuclideanSpace ℝ κ)
      rw [hnorm, Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
      intro i hi
      exact (Real.exp_pos _).le
    simp only [hprod]
    have hcoord : iIndepFun (fun i (ω : κ → ℝ) => ω i) (Measure.pi (fun _ : κ => gaussianReal 0 1)) :=
      iIndepFun_pi (μ := fun _ : κ => gaussianReal 0 1) (X := fun _ => id) (fun _ => aemeasurable_id)
    have hind : iIndepFun (fun i (x : κ → ℝ) => ENNReal.ofReal (Real.exp (a * (x i) ^ 2)))
        (Measure.pi (fun _ : κ => gaussianReal 0 1)) :=
      hcoord.comp (fun _ => fun t : ℝ => ENNReal.ofReal (Real.exp (a * t ^ 2))) (fun _ => by fun_prop)
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind (fun i => by fun_prop)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [(measurePreserving_eval (fun _ : κ => gaussianReal 0 1) i).lintegral_comp
      (by fun_prop : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (a * t ^ 2))))]
  · exact (by fun_prop : Measurable (fun z : EuclideanSpace ℝ κ => ENNReal.ofReal (Real.exp (a * ‖z‖ ^ 2))))
  · exact (by fun_prop : Measurable (WithLp.toLp 2 : (κ → ℝ) → EuclideanSpace ℝ κ))

private lemma lintegral_exp_quadratic_stdGaussian_ne_top {κ : Type*} [Fintype κ] {a : ℝ} (ha : a < 1 / 2) :
    ∫⁻ z : EuclideanSpace ℝ κ, ENNReal.ofReal (Real.exp (a * ‖z‖ ^ 2)) ∂(stdGaussian (EuclideanSpace ℝ κ)) ≠ ⊤ := by
  rw [lintegral_exp_quadratic_stdGaussian]
  refine ENNReal.prod_ne_top fun _ _ => ?_
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
      (by fun_prop : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (a * t ^ 2))))]
  simp only [Pi.mul_apply]
  have hfun : (fun t : ℝ => gaussianPDF 0 1 t * ENNReal.ofReal (Real.exp (a * t ^ 2)))
      = fun t : ℝ => ENNReal.ofReal ((√(2 * π * 1))⁻¹ * Real.exp (-(1 / 2 - a) * t ^ 2)) := by
    funext t
    simp only [gaussianPDF_def, gaussianPDFReal]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    simp
    ring
  rw [hfun]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · exact ENNReal.ofReal_ne_top
  · have h : Integrable (fun t : ℝ => (√(2 * π * 1))⁻¹ * Real.exp (-(1 / 2 - a) * t ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by linarith : 0 < 1 / 2 - a)).const_mul _
    exact h
  · exact Eventually.of_forall fun t => by positivity

private lemma one_le_lintegral_exp_quadratic_stdGaussian {κ : Type*} [Fintype κ] {a : ℝ} (ha : 0 < a) :
    (1 : ℝ≥0∞) ≤ ∫⁻ z : EuclideanSpace ℝ κ, ENNReal.ofReal (Real.exp (a * ‖z‖ ^ 2)) ∂(stdGaussian (EuclideanSpace ℝ κ)) := by
  calc (1 : ℝ≥0∞) = ∫⁻ _ : EuclideanSpace ℝ κ, 1 ∂(stdGaussian (EuclideanSpace ℝ κ)) := by simp
    _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (a * ‖z‖ ^ 2)) ∂(stdGaussian (EuclideanSpace ℝ κ)) := by
      refine lintegral_mono fun z => ?_
      have h : (1 : ℝ) ≤ Real.exp (a * ‖z‖ ^ 2) := Real.one_le_exp (by positivity)
      simpa using ENNReal.ofReal_le_ofReal h

private lemma exp_quadratic_event_iff {a ρ ε s : ℝ} (ha : 0 < a) (hρ : 0 ≤ ρ) (hε : 0 < ε) (hs : 0 ≤ s) :
    ENNReal.ofReal (Real.exp (a * ρ ^ 2 / ε ^ 2)) ≤ ENNReal.ofReal (Real.exp (a * s ^ 2)) ↔ ρ ≤ ε * s := by
  rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp]
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hεs : 0 ≤ ε * s := mul_nonneg hε.le hs
  constructor
  · intro h
    have h1 : a * ρ ^ 2 ≤ a * s ^ 2 * ε ^ 2 := by
      rwa [div_le_iff₀ hε2] at h
    have h2 : ρ ^ 2 ≤ s ^ 2 * ε ^ 2 := by
      have h1' : a * ρ ^ 2 ≤ a * (s ^ 2 * ε ^ 2) := by
        calc a * ρ ^ 2 ≤ a * s ^ 2 * ε ^ 2 := h1
          _ = a * (s ^ 2 * ε ^ 2) := by ring
      exact (mul_le_mul_iff_right₀ ha).mp h1'
    have h3 : ρ ^ 2 ≤ (ε * s) ^ 2 := by
      calc ρ ^ 2 ≤ s ^ 2 * ε ^ 2 := h2
        _ = (ε * s) ^ 2 := by ring
    exact (sq_le_sq₀ hρ hεs).mp h3
  · intro h
    have h3 : ρ ^ 2 ≤ (ε * s) ^ 2 := (sq_le_sq₀ hρ hεs).mpr h
    have h2 : ρ ^ 2 ≤ s ^ 2 * ε ^ 2 := by
      calc ρ ^ 2 ≤ (ε * s) ^ 2 := h3
        _ = s ^ 2 * ε ^ 2 := by ring
    have h1 : a * ρ ^ 2 ≤ a * s ^ 2 * ε ^ 2 := by
      calc a * ρ ^ 2 ≤ a * (s ^ 2 * ε ^ 2) := mul_le_mul_of_nonneg_left h2 ha.le
        _ = a * s ^ 2 * ε ^ 2 := by ring
    rw [div_le_iff₀ hε2]
    exact h1

/-- Upper rate for the standard Gaussian law on a finite-dimensional Euclidean space:
`limsup_{ε → 0+} ε² log γ {z | ρ ≤ ε |z|} ≤ -ρ² / 2`. -/
theorem stdGaussian_limsup_log_measure_norm_ge {κ : Type*} [Fintype κ] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    limsup (fun ε : ℝ => ((ε ^ 2 : ℝ) : EReal) * ENNReal.log
      (stdGaussian (EuclideanSpace ℝ κ) {z | ρ ≤ ε * ‖z‖})) (𝓝[>] 0) ≤
      ((-(ρ ^ 2 / 2) : ℝ) : EReal) := by
  let γ : Measure (EuclideanSpace ℝ κ) := stdGaussian (EuclideanSpace ℝ κ)
  have hbound : ∀ a : ℝ, 0 < a → a < 1 / 2 →
      limsup (fun ε : ℝ => ((ε ^ 2 : ℝ) : EReal) * ENNReal.log (γ {z | ρ ≤ ε * ‖z‖})) (𝓝[>] 0) ≤
        ((-(a * ρ ^ 2) : ℝ) : EReal) := by
    intro a ha0 ha
    let C : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (Real.exp (a * ‖z‖ ^ 2)) ∂γ
    have hCtop : C ≠ ⊤ := lintegral_exp_quadratic_stdGaussian_ne_top ha
    have hC1 : (1 : ℝ≥0∞) ≤ C := one_le_lintegral_exp_quadratic_stdGaussian ha0
    have hC0 : C ≠ 0 := by
      intro h; rw [h] at hC1; exact not_le_of_gt (by norm_num : (0 : ℝ≥0∞) < 1) hC1
    let c : ℝ := Real.log C.toReal
    have hClog : ENNReal.log C = (c : EReal) := by
      simp only [c]
      exact ENNReal.log_pos_real hC0 hCtop
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ((ε ^ 2 : ℝ) : EReal) * ENNReal.log (γ {z | ρ ≤ ε * ‖z‖}) ≤
          ((ε ^ 2 * c - a * ρ ^ 2 : ℝ) : EReal) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεpos : 0 < ε := hε
      have hset : {z : EuclideanSpace ℝ κ | ρ ≤ ε * ‖z‖} =
          {z | ENNReal.ofReal (Real.exp (a * ρ ^ 2 / ε ^ 2)) ≤ ENNReal.ofReal (Real.exp (a * ‖z‖ ^ 2))} := by
        ext z
        simp only [Set.mem_ofPred_eq]
        exact (exp_quadratic_event_iff ha0 hρ hεpos (norm_nonneg z)).symm
      have hMarkov := mul_meas_ge_le_lintegral₀ (μ := γ)
        (f := fun z : EuclideanSpace ℝ κ => ENNReal.ofReal (Real.exp (a * ‖z‖ ^ 2)))
        (by fun_prop) (ENNReal.ofReal (Real.exp (a * ρ ^ 2 / ε ^ 2)))
      rw [← hset] at hMarkov
      let e : ℝ≥0∞ := ENNReal.ofReal (Real.exp (a * ρ ^ 2 / ε ^ 2))
      have he0 : e ≠ 0 := by
        simp only [e]
        exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      have hetop : e ≠ ⊤ := by
        simp only [e]
        exact ENNReal.ofReal_ne_top
      have hγ : γ {z | ρ ≤ ε * ‖z‖} ≤ ENNReal.ofReal (Real.exp (-(a * ρ ^ 2 / ε ^ 2))) * C := by
        calc γ {z | ρ ≤ ε * ‖z‖} = (e⁻¹ * e) * γ {z | ρ ≤ ε * ‖z‖} := by
              rw [ENNReal.inv_mul_cancel he0 hetop, one_mul]
          _ = e⁻¹ * (e * γ {z | ρ ≤ ε * ‖z‖}) := by rw [mul_assoc]
          _ ≤ e⁻¹ * C := mul_le_mul_of_nonneg_left hMarkov (bot_le)
          _ = ENNReal.ofReal (Real.exp (-(a * ρ ^ 2 / ε ^ 2))) * C := by
              congr 1
              simp only [e]
              rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
      have hlog := ENNReal.log_le_log hγ
      rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, hClog] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr (sq_nonneg ε))
      calc ((ε ^ 2 : ℝ) : EReal) * ENNReal.log (γ {z | ρ ≤ ε * ‖z‖})
          ≤ ((ε ^ 2 : ℝ) : EReal) * (((-(a * ρ ^ 2 / ε ^ 2) : ℝ) : EReal) + (c : EReal)) := hmul
        _ = ((ε ^ 2 : ℝ) : EReal) * (((-(a * ρ ^ 2 / ε ^ 2) + c : ℝ) : EReal)) := by
              rw [← EReal.coe_add]
        _ = ((ε ^ 2 * (-(a * ρ ^ 2 / ε ^ 2) + c) : ℝ) : EReal) := by
              rw [← EReal.coe_mul]
        _ = ((ε ^ 2 * c - a * ρ ^ 2 : ℝ) : EReal) := by
              congr 1
              field_simp
              ring
    rw [limsup_le_iff']
    intro y hy
    induction y using EReal.rec with
    | bot =>
        exact absurd hy (not_lt_of_ge bot_le)
    | top =>
        exact Eventually.of_forall fun _ => le_top
    | coe r =>
        have hr : -(a * ρ ^ 2) < r := by
          exact_mod_cast hy
        have hr' : 0 < r + a * ρ ^ 2 := by linarith
        have htend : Tendsto (fun ε : ℝ => ε ^ 2 * c) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have h : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have := (continuous_pow 2).tendsto (0 : ℝ)
            simpa using this.mono_left nhdsWithin_le_nhds
          simpa using h.mul_const c
        filter_upwards [hev, htend.eventually (gt_mem_nhds hr')] with ε hε hεc
        have h1 : ((ε ^ 2 * c - a * ρ ^ 2 : ℝ) : EReal) < ((r : ℝ) : EReal) := by
          rw [EReal.coe_lt_coe_iff]
          linarith
        exact hε.trans h1.le
  rw [limsup_le_iff']
  intro y hy
  induction y using EReal.rec with
  | bot =>
      exact absurd hy (not_lt_of_ge bot_le)
  | top =>
      exact Eventually.of_forall fun _ => le_top
  | coe r =>
      have hr : -(ρ ^ 2 / 2) < r := by
        exact_mod_cast hy
      by_cases hρ0 : ρ = 0
      · subst hρ0
        have h0 : limsup (fun ε : ℝ => ((ε ^ 2 : ℝ) : EReal) * ENNReal.log (γ {z | 0 ≤ ε * ‖z‖})) (𝓝[>] 0) ≤
            ((0 : ℝ) : EReal) := by
          simpa using hbound (1 / 4) (by norm_num) (by norm_num)
        rw [limsup_le_iff'] at h0
        have hr0 : (0 : ℝ) < r := by linarith
        exact h0 (r : EReal) (by exact_mod_cast hr0)
      · have hρpos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
        have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρpos
        have hδ : (r + ρ ^ 2 / 2) / (2 * ρ ^ 2) > 0 := by
          exact div_pos (by linarith) (mul_pos (by norm_num) hρ2)
        let a : ℝ := 1 / 2 - min (1 / 4) ((r + ρ ^ 2 / 2) / (2 * ρ ^ 2))
        have hmin : 0 < min (1 / 4) ((r + ρ ^ 2 / 2) / (2 * ρ ^ 2)) := lt_min (by norm_num) hδ
        have hmin_le : min (1 / 4) ((r + ρ ^ 2 / 2) / (2 * ρ ^ 2)) ≤ 1 / 4 := min_le_left _ _
        have ha0 : 0 < a := by
          simp only [a]; linarith
        have ha1 : a < 1 / 2 := by
          simp only [a]; linarith
        have hb := hbound a ha0 ha1
        have harget : -(a * ρ ^ 2) < r := by
          have hδle : min (1 / 4) ((r + ρ ^ 2 / 2) / (2 * ρ ^ 2)) ≤
              (r + ρ ^ 2 / 2) / (2 * ρ ^ 2) := min_le_right _ _
          have hmul : min (1 / 4) ((r + ρ ^ 2 / 2) / (2 * ρ ^ 2)) * ρ ^ 2 ≤
              (r + ρ ^ 2 / 2) / (2 * ρ ^ 2) * ρ ^ 2 :=
            by simpa [mul_comm] using mul_le_mul_of_nonneg_left hδle hρ2.le
          have hval : (r + ρ ^ 2 / 2) / (2 * ρ ^ 2) * ρ ^ 2 = (r + ρ ^ 2 / 2) / 2 := by
            field_simp
          have haval : a * ρ ^ 2 = ρ ^ 2 / 2 - min (1 / 4) ((r + ρ ^ 2 / 2) / (2 * ρ ^ 2)) * ρ ^ 2 := by
            simp only [a]
            ring
          nlinarith
        rw [limsup_le_iff'] at hb
        exact hb (r : EReal) (by exact_mod_cast harget)

private lemma stdGaussian_coord_box {κ : Type*} [Fintype κ] (a b : κ → ℝ) :
    stdGaussian (EuclideanSpace ℝ κ) {z : EuclideanSpace ℝ κ | ∀ i, z i ∈ Set.Icc (a i) (b i)}
      = ∏ i : κ, gaussianReal 0 1 (Set.Icc (a i) (b i)) := by
  have hmap : (Measure.pi (fun _ : κ => gaussianReal 0 1)).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ κ) :=
    map_pi_eq_stdGaussian
  rw [← hmap, Measure.map_apply]
  · have hpre : (WithLp.toLp 2 : (κ → ℝ) → EuclideanSpace ℝ κ) ⁻¹'
        {z : EuclideanSpace ℝ κ | ∀ i, z i ∈ Set.Icc (a i) (b i)}
        = Set.univ.pi (fun i => Set.Icc (a i) (b i)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
    rw [hpre, Measure.pi_pi]
  · exact (by fun_prop : Measurable (WithLp.toLp 2 : (κ → ℝ) → EuclideanSpace ℝ κ))
  · have hpi : MeasurableSet (Set.univ.pi (fun i => Set.Icc (a i) (b i))) :=
      MeasurableSet.univ_pi (fun i => measurableSet_Icc)
    have hEq : {z : EuclideanSpace ℝ κ | ∀ i, z i ∈ Set.Icc (a i) (b i)}
        = (WithLp.ofLp : EuclideanSpace ℝ κ → κ → ℝ) ⁻¹'
            Set.univ.pi (fun i => Set.Icc (a i) (b i)) := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
    rw [hEq]
    exact hpi.preimage (by fun_prop : Measurable (WithLp.ofLp : EuclideanSpace ℝ κ → κ → ℝ))

private lemma gaussianReal_Icc_lower_bound {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hbound : ∀ x ∈ Set.Icc a b, |x| ≤ M) :
    ENNReal.ofReal ((b - a) * (√(2 * π))⁻¹ * Real.exp (-(M ^ 2) / 2)) ≤
      gaussianReal 0 1 (Set.Icc a b) := by
  rw [gaussianReal_apply_eq_integral 0 (by norm_num : (1 : NNReal) ≠ 0)]
  apply ENNReal.ofReal_le_ofReal
  have hvol : volume (Set.Icc a b) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hg : IntegrableOn (gaussianPDFReal 0 1) (Set.Icc a b) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hf : IntegrableOn (fun _ : ℝ => (√(2 * π))⁻¹ * Real.exp (-(M ^ 2) / 2)) (Set.Icc a b) volume :=
    integrableOn_const hvol
  have hmono : ∫ x in Set.Icc a b, (√(2 * π))⁻¹ * Real.exp (-(M ^ 2) / 2) ∂volume ≤
      ∫ x in Set.Icc a b, gaussianPDFReal 0 1 x ∂volume := by
    refine setIntegral_mono_on hf hg measurableSet_Icc ?_
    intro x hx
    have hxM : |x| ≤ M := hbound x hx
    have hx2 : x ^ 2 ≤ M ^ 2 := by
      simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg x) hM).mpr hxM
    have hsimp : gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) := by
      simp [gaussianPDFReal]
    rw [hsimp]
    have hle : Real.exp (-x ^ 2 / 2) ≥ Real.exp (-(M ^ 2) / 2) := by
      apply Real.exp_le_exp.mpr
      have hdiv : x ^ 2 / 2 ≤ M ^ 2 / 2 := div_le_div_of_nonneg_right hx2 (by norm_num)
      linarith
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  calc (b - a) * (√(2 * π))⁻¹ * Real.exp (-(M ^ 2) / 2)
      = ∫ x in Set.Icc a b, (√(2 * π))⁻¹ * Real.exp (-(M ^ 2) / 2) ∂volume := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
        ring
    _ ≤ ∫ x in Set.Icc a b, gaussianPDFReal 0 1 x ∂volume := hmono

private lemma gaussianReal_Icc_lower_bound_rescaled {z β ε : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β) :
    ENNReal.ofReal ((2 * β / ε) * (√(2 * π))⁻¹ * Real.exp (-((|z| + β) ^ 2) / (2 * ε ^ 2))) ≤
      gaussianReal 0 1 (Set.Icc ((z - β) / ε) ((z + β) / ε)) := by
  let a : ℝ := (z - β) / ε
  let b : ℝ := (z + β) / ε
  let M : ℝ := (|z| + β) / ε
  have hab : a ≤ b := by
    simp only [a, b]
    exact div_le_div_of_nonneg_right (by linarith [le_abs_self z]) hε.le
  have hM : 0 ≤ M := by
    simp only [M]
    exact div_nonneg (by positivity) hε.le
  have hbound : ∀ x ∈ Set.Icc a b, |x| ≤ M := by
    intro x hx
    rw [abs_le]
    constructor
    · have h1 : a ≤ x := hx.1
      have h2 : -( |z| + β) / ε ≤ a := by
        simp only [a]
        apply div_le_div_of_nonneg_right _ hε.le
        have := neg_abs_le z
        linarith
      have h3 : -M = -( |z| + β) / ε := by
        simp only [M, neg_div]
      linarith
    · have h1 : x ≤ b := hx.2
      have h2 : b ≤ (|z| + β) / ε := by
        simp only [b]
        apply div_le_div_of_nonneg_right _ hε.le
        have := le_abs_self z
        linarith
      have h3 : M = (|z| + β) / ε := rfl
      linarith
  have hmain := gaussianReal_Icc_lower_bound hab hM hbound
  convert hmain using 2
  · congr 1
    · simp only [a, b]
      field_simp
      ring
    · simp only [M]
      field_simp

/-- Lower rate for the standard Gaussian law on a finite-dimensional Euclidean space: for `z₀` and
`η > 0`, `-|z₀|² / 2 ≤ liminf_{ε → 0+} ε² log γ {z | |ε z - z₀| < η}`. -/
theorem stdGaussian_le_liminf_log_measure_norm_sub_lt {κ : Type*} [Fintype κ] (z₀ : EuclideanSpace ℝ κ) {η : ℝ} (hη : 0 < η) :
    ((-(‖z₀‖ ^ 2 / 2) : ℝ) : EReal) ≤
      liminf (fun ε : ℝ => ((ε ^ 2 : ℝ) : EReal) * ENNReal.log
        (stdGaussian (EuclideanSpace ℝ κ) {z | ‖ε • z - z₀‖ < η})) (𝓝[>] 0) := by
  let γ : Measure (EuclideanSpace ℝ κ) := stdGaussian (EuclideanSpace ℝ κ)
  let S : ℝ → ℝ := fun β => ∑ i : κ, (|z₀ i| + β) ^ 2 / 2
  have hbound : ∀ β : ℝ, 0 < β → (Fintype.card κ : ℝ) * β ^ 2 < η ^ 2 →
      ((-S β : ℝ) : EReal) ≤
        liminf (fun ε : ℝ => ((ε ^ 2 : ℝ) : EReal) * ENNReal.log (γ {z | ‖ε • z - z₀‖ < η})) (𝓝[>] 0) := by
    intro β hβ0 hβη
    have hbox_sub : ∀ w : EuclideanSpace ℝ κ, (∀ i, |w i - z₀ i| ≤ β) → ‖w - z₀‖ < η := by
      intro w hw
      have hsq : ‖w - z₀‖ ^ 2 < η ^ 2 := by
        calc ‖w - z₀‖ ^ 2 = ∑ i : κ, (w i - z₀ i) ^ 2 := by
              simpa using EuclideanSpace.real_norm_sq_eq (w - z₀)
          _ ≤ ∑ i : κ, β ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact (by simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg (w i - z₀ i)) hβ0.le).mpr (hw i))
          _ = (Fintype.card κ : ℝ) * β ^ 2 := by simp
          _ < η ^ 2 := hβη
      exact (sq_lt_sq₀ (norm_nonneg _) hη.le).mp hsq
    have hpref_tend : Tendsto (fun ε : ℝ => (2 * β / ε) * (√(2 * π))⁻¹) (𝓝[>] (0 : ℝ)) atTop := by
      have hC : 0 < (2 * β) * (√(2 * π))⁻¹ := by positivity
      have h1 : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
      have h2 : Tendsto (fun ε : ℝ => ε⁻¹ * ((2 * β) * (√(2 * π))⁻¹)) (𝓝[>] (0 : ℝ)) atTop :=
        Filter.Tendsto.atTop_mul_pos hC h1 tendsto_const_nhds
      have heq : (fun ε : ℝ => (2 * β / ε) * (√(2 * π))⁻¹) =
          fun ε : ℝ => ε⁻¹ * ((2 * β) * (√(2 * π))⁻¹) := by
        funext ε
        rw [div_eq_mul_inv]
        ring
      rwa [heq]
    have hpref : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 ≤ (2 * β / ε) * (√(2 * π))⁻¹ :=
      hpref_tend.eventually_ge_atTop 1
    have hkey : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ((-S β : ℝ) : EReal) ≤ ((ε ^ 2 : ℝ) : EReal) * ENNReal.log (γ {z | ‖ε • z - z₀‖ < η}) := by
      filter_upwards [self_mem_nhdsWithin, hpref] with ε hε hprefε
      have hεpos : 0 < ε := hε
      let R : Set (EuclideanSpace ℝ κ) :=
        {z | ∀ i, z i ∈ Set.Icc ((z₀ i - β) / ε) ((z₀ i + β) / ε)}
      have hRsub : R ⊆ {z : EuclideanSpace ℝ κ | ‖ε • z - z₀‖ < η} := by
        intro z hz
        apply hbox_sub (ε • z)
        intro i
        have hzi := hz i
        have h1 : z₀ i - β ≤ ε * z i := by
          have := (div_le_iff₀ hεpos).mp hzi.1
          linarith
        have h2 : ε * z i ≤ z₀ i + β := by
          have := (le_div_iff₀ hεpos).mp hzi.2
          linarith
        rw [abs_le]
        constructor <;> simp only [PiLp.smul_apply, smul_eq_mul] <;> linarith
      have hγR : γ R = ∏ i : κ, gaussianReal 0 1 (Set.Icc ((z₀ i - β) / ε) ((z₀ i + β) / ε)) :=
        stdGaussian_coord_box _ _
      have hprod : ∏ i : κ, ENNReal.ofReal ((2 * β / ε) * (√(2 * π))⁻¹ *
            Real.exp (-((|z₀ i| + β) ^ 2) / (2 * ε ^ 2))) ≤ γ R := by
        rw [hγR]
        exact Finset.prod_le_prod fun i _ => gaussianReal_Icc_lower_bound_rescaled hεpos hβ0.le
      have hprod' : ∏ i : κ, ENNReal.ofReal (Real.exp (-((|z₀ i| + β) ^ 2) / (2 * ε ^ 2))) ≤ γ R := by
        refine le_trans ?_ hprod
        refine Finset.prod_le_prod fun i _ => ?_
        apply ENNReal.ofReal_le_ofReal
        have hexp : 0 < Real.exp (-((|z₀ i| + β) ^ 2) / (2 * ε ^ 2)) := Real.exp_pos _
        calc Real.exp (-((|z₀ i| + β) ^ 2) / (2 * ε ^ 2))
            = 1 * Real.exp (-((|z₀ i| + β) ^ 2) / (2 * ε ^ 2)) := by rw [one_mul]
          _ ≤ ((2 * β / ε) * (√(2 * π))⁻¹) * Real.exp (-((|z₀ i| + β) ^ 2) / (2 * ε ^ 2)) := by
              exact mul_le_mul_of_nonneg_right hprefε hexp.le
      have hball : γ R ≤ γ {z | ‖ε • z - z₀‖ < η} := measure_mono hRsub
      have hprod'' : ∏ i : κ, ENNReal.ofReal (Real.exp (-((|z₀ i| + β) ^ 2) / (2 * ε ^ 2))) ≤
          γ {z | ‖ε • z - z₀‖ < η} := le_trans hprod' hball
      have hprod_exp : ∏ i : κ, ENNReal.ofReal (Real.exp (-((|z₀ i| + β) ^ 2) / (2 * ε ^ 2)))
          = ENNReal.ofReal (Real.exp (-(∑ i : κ, (|z₀ i| + β) ^ 2) / (2 * ε ^ 2))) := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
        congr 1
        rw [← Real.exp_sum]
        congr 1
        simp_rw [neg_div]
        rw [Finset.sum_neg_distrib, Finset.sum_div]
      have hlog := ENNReal.log_le_log hprod''
      rw [hprod_exp, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr (sq_nonneg ε))
      calc ((-S β : ℝ) : EReal)
          = ((ε ^ 2 : ℝ) : EReal) * ((-(∑ i : κ, (|z₀ i| + β) ^ 2) / (2 * ε ^ 2) : ℝ) : EReal) := by
            rw [← EReal.coe_mul]
            congr 1
            have hS_eq : S β = (∑ i : κ, (|z₀ i| + β) ^ 2) / 2 := by
              simp only [S]
              rw [Finset.sum_div]
            rw [hS_eq]
            field_simp
        _ ≤ ((ε ^ 2 : ℝ) : EReal) * ENNReal.log (γ {z | ‖ε • z - z₀‖ < η}) := hmul
    exact le_liminf_of_le (h := hkey)
  -- pass to β -> 0+
  have hsmall : ∀ᶠ β in 𝓝[>] (0 : ℝ), (Fintype.card κ : ℝ) * β ^ 2 < η ^ 2 := by
    have htend : Tendsto (fun β : ℝ => (Fintype.card κ : ℝ) * β ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h : Continuous (fun β : ℝ => (Fintype.card κ : ℝ) * β ^ 2) := by fun_prop
      simpa using (h.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact htend.eventually (gt_mem_nhds (sq_pos_of_pos hη))
  apply le_of_forall_lt
  intro c hc
  induction c using EReal.rec with
  | top => exact absurd hc (not_lt_of_ge le_top)
  | bot =>
      rcases (hsmall.and self_mem_nhdsWithin).exists with ⟨β, hβη, hβ0⟩
      have hb := hbound β hβ0 hβη
      exact lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot _)) hb
  | coe r =>
      have hr : r < -(‖z₀‖ ^ 2 / 2) := by
        exact_mod_cast hc
      have hS_cont : Continuous S := by
        simp only [S]
        fun_prop
      have hS0 : S 0 = ‖z₀‖ ^ 2 / 2 := by
        simp only [S, add_zero]
        rw [← Finset.sum_div, EuclideanSpace.real_norm_sq_eq]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [sq_abs]
      have htend : Tendsto (fun β : ℝ => -(S β)) (𝓝[>] (0 : ℝ)) (𝓝 (-(S 0))) := by
        have h : Tendsto (fun β : ℝ => S β) (𝓝 (0 : ℝ)) (𝓝 (S 0)) := hS_cont.tendsto 0
        exact h.neg.mono_left nhdsWithin_le_nhds
      have hr' : r < -(S 0) := by
        rw [hS0]
        linarith
      have h1 : ∀ᶠ β in 𝓝[>] (0 : ℝ), r < -(S β) :=
        htend.eventually (lt_mem_nhds hr')
      rcases (h1.and (hsmall.and self_mem_nhdsWithin)).exists with ⟨β, hβ1, hβ2, hβ3⟩
      have hb := hbound β hβ3 hβ2
      have hβ1' : (r : EReal) < ((-(S β) : ℝ) : EReal) := by exact_mod_cast hβ1
      exact lt_of_lt_of_le hβ1' hb

end Kallenberg.Internal.LargeDeviations
