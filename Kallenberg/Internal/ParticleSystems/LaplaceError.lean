/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PointProcesses.Laplace
public import Kallenberg.Internal.PointProcesses.RandomMeasureDefinitions
public import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
public import Kallenberg.Internal.ParticleSystems.MarkKernels
public import Kallenberg.ParticleSystems.MotionLaws

/-! # Auxiliary results: Uniform conditional Laplace comparison

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.InvariantScattering`.

The Laplace functional of an independent scattering of a random measure is compared with the one of
a Cox process directed by the convolution. The error is bounded by twice the largest mass that a
displacement law gives to a translate of the support of the test function, so no finiteness of the
random measure is needed. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ParticleSystems.LaplaceError

/-- For `q ∈ [0, 1]` with `1 - q ≤ u ≤ 1/2`, `1 - q ≤ -log q ≤ (1 + 2u)(1 - q)`. -/
private lemma negLog_bounds {q u : ℝ} (hq1 : q ≤ 1) (hqu : 1 - q ≤ u) (hu : u ≤ 1 / 2) :
    ENNReal.ofReal (1 - q) ≤ ENNReal.negLog q ∧
      ENNReal.negLog q ≤ ENNReal.ofReal (1 + 2 * u) * ENNReal.ofReal (1 - q) := by
  have hq : 0 < q := by linarith
  have hu0 : 0 ≤ u := by linarith
  rw [ENNReal.negLog, ite_eq_right hq.not_ge, ← ENNReal.ofReal_mul (by linarith)]
  refine ⟨ENNReal.ofReal_le_ofReal (by linarith [Real.log_le_sub_one_of_pos hq]), ENNReal.ofReal_le_ofReal ?_⟩
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 hq)
  rw [Real.log_inv] at h1
  refine h1.trans ?_
  have h2 : q⁻¹ ≤ 1 + 2 * u := by
    rw [inv_le_iff_one_le_mul₀ hq]
    nlinarith
  calc q⁻¹ - 1 = q⁻¹ * (1 - q) := by field_simp
    _ ≤ (1 + 2 * u) * (1 - q) := mul_le_mul_of_nonneg_right h2 (by linarith)

/-- If `b ≤ a ≤ (1 + 2u) b` in `[0, ∞]`, then `e^{-a}` and `e^{-b}` differ by at most `2u`. -/
private lemma abs_expNeg_sub_le {a b : ℝ≥0∞} {u : ℝ} (hu : 0 ≤ u) (hba : b ≤ a) (hab : a ≤ ENNReal.ofReal (1 + 2 * u) * b) :
    |ENNReal.expNeg a - ENNReal.expNeg b| ≤ 2 * u := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Internal.PointProcesses.expNeg_anti hba))]
  by_cases hb : b = ∞
  · have ha : a = ∞ := top_le_iff.1 (hb ▸ hba)
    simp [ha, hb, hu]
  have hm : ENNReal.ofReal (1 + 2 * u) * b ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb
  have ha : a ≠ ∞ := ne_top_of_le_ne_top hm hab
  have hz : a.toReal ≤ (1 + 2 * u) * b.toReal := by
    have h := ENNReal.toReal_mono hm hab
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h
  simp only [ENNReal.expNeg, ha, hb, ite_false]
  set z := b.toReal with hzdef
  have hz0 : 0 ≤ z := ENNReal.toReal_nonneg
  have h1 : Real.exp (-z) * Real.exp (-(2 * u * z)) ≤ Real.exp (-a.toReal) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h2 := Real.add_one_le_exp (-(2 * u * z))
  have h3 : Real.exp (-z) * z ≤ 1 := by
    calc Real.exp (-z) * z ≤ Real.exp (-z) * Real.exp z :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp z]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  nlinarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-z)).le, mul_le_mul_of_nonneg_left h3 hu]

variable {d : ℕ}

/-- The integral of `1 - e^{-f}` for the convolution `μ ∗ ν`, in terms of the displacement kernel of
`ν`. Only `ν` has to be a law. -/
private lemma lintegral_conv_eq (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] {f : EuclideanSpace ℝ (Fin d) → ℝ≥0}
    (hf : Measurable f) :
    ∫⁻ y, ENNReal.ofReal (1 - ENNReal.expNeg (f y)) ∂(μ ∗ ν) =
      ∫⁻ x, ENNReal.ofReal (1 - ∫ y, ENNReal.expNeg (f y) ∂displacementKernel ν x) ∂μ := by
  have hκ : IsMarkovKernel (displacementKernel ν) := isMarkovKernel_displacementKernel_iff.2 inferInstance
  have he : Measurable fun y ↦ ENNReal.expNeg (f y) := Internal.PointProcesses.measurable_expNeg.comp hf.coe_nnreal_ennreal
  have hh : Measurable fun y ↦ ENNReal.ofReal (1 - ENNReal.expNeg (f y)) := (measurable_const.sub he).ennreal_ofReal
  rw [Measure.lintegral_conv hh]
  refine lintegral_congr fun x ↦ ?_
  have hi : Integrable (fun y ↦ ENNReal.expNeg (f y)) (displacementKernel ν x) :=
    Internal.LimitTheorems.Lind.integrable_expNeg_comp hf.coe_nnreal_ennreal
  have h1 : 1 - ∫ y, ENNReal.expNeg (f y) ∂displacementKernel ν x = ∫ y, (1 - ENNReal.expNeg (f y)) ∂displacementKernel ν x := by
    rw [integral_sub (integrable_const _) hi]
    simp
  have hi' : Integrable (fun y ↦ 1 - ENNReal.expNeg (f y)) (displacementKernel ν x) := (integrable_const _).sub hi
  rw [h1, ofReal_integral_eq_lintegral_ofReal hi'
    (ae_of_all _ fun y ↦ sub_nonneg.2 (Internal.PointProcesses.expNeg_le_one _)), displacementKernel_apply,
    lintegral_map hh (measurable_const_add x)]

/-- The integral of `1 - e^{-f}` for the law of `x + γ` is at most the largest mass that the law `ν`
of `γ` gives to a translate of the support of `f`. -/
private lemma ofReal_one_sub_le (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] {f : EuclideanSpace ℝ (Fin d) → ℝ≥0}
    (hf : Measurable f) (x : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (1 - ∫ y, ENNReal.expNeg (f y) ∂displacementKernel ν x) ≤
      ⨆ x : EuclideanSpace ℝ (Fin d), ν ((x + ·) ⁻¹' Function.support f) := by
  have hB : MeasurableSet (Function.support f) := measurableSet_support hf
  have h := lintegral_conv_eq (Measure.dirac x) ν hf
  have he : Measurable fun y ↦ ENNReal.expNeg (f y) := Internal.PointProcesses.measurable_expNeg.comp hf.coe_nnreal_ennreal
  have hh : Measurable fun y ↦ ENNReal.ofReal (1 - ENNReal.expNeg (f y)) := (measurable_const.sub he).ennreal_ofReal
  rw [Measure.lintegral_conv hh, lintegral_dirac, lintegral_dirac] at h
  rw [← h]
  refine le_trans ?_ (le_iSup (fun x : EuclideanSpace ℝ (Fin d) ↦ ν ((x + ·) ⁻¹' Function.support f)) x)
  rw [← lintegral_indicator_one (measurable_const_add x hB)]
  refine lintegral_mono fun y ↦ ?_
  by_cases hy : f (x + y) = 0
  · simp [hy, Internal.PointProcesses.expNeg_zero]
  · rw [Set.indicator_of_mem (show y ∈ (x + ·) ⁻¹' Function.support f from hy), Pi.one_apply, ENNReal.ofReal_le_one]
    linarith [Internal.PointProcesses.expNeg_nonneg (f (x + y))]

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Let `ν n` be laws on `ℝ^d` for which the largest mass of a translate of any bounded measurable
set tends to `0`. For every random measure `ξ`, the Laplace functional at `f` of an independent
scattering of `ξ` by `ν n` and the one of a Cox process directed by `ξ ∗ ν n` have a difference that
tends to `0`, for every measurable `f ≥ 0` with bounded support. No finiteness of `ξ` or of its
intensity is assumed. -/
theorem close {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hξ : Measurable ξ)
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsProbabilityMeasure (ν n)]
    (he : ∀ B : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet B → Bornology.IsBounded B →
      Tendsto (fun n ↦ ⨆ x : EuclideanSpace ℝ (Fin d), ν n ((x + ·) ⁻¹' B)) atTop (𝓝 0))
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : Measurable f) (hb : Bornology.IsBounded (Function.support f)) :
    Tendsto (fun n ↦
      (∫ ω, ENNReal.expNeg (∫⁻ x, ENNReal.negLog
        (∫ y, ENNReal.expNeg (f y) ∂displacementKernel (ν n) x) ∂ξ ω) ∂P) -
      ∫ ω, ENNReal.expNeg (∫⁻ y, ENNReal.ofReal (1 - ENNReal.expNeg (f y))
        ∂(ξ ω ∗ ν n)) ∂P) atTop (𝓝 0) := by
  have hκ (n : ℕ) : IsMarkovKernel (displacementKernel (ν n)) := isMarkovKernel_displacementKernel_iff.2 inferInstance
  have hu := he _ (measurableSet_support hf) hb
  set u : ℕ → ℝ≥0∞ := fun n ↦ ⨆ x : EuclideanSpace ℝ (Fin d), ν n ((x + ·) ⁻¹' Function.support f) with hu_def
  have hfin (n : ℕ) : u n ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun x ↦ prob_le_one)
  have hr : Tendsto (fun n ↦ (u n).toReal) atTop (𝓝 0) := (ENNReal.tendsto_toReal_zero_iff hfin).2 hu
  have hsmall : ∀ᶠ n in atTop, (u n).toReal ≤ 1 / 2 := hr.eventually_le_const (by norm_num)
  refine squeeze_zero_norm' (a := fun n ↦ 2 * (u n).toReal) ?_ (by simpa using hr.const_mul 2)
  filter_upwards [hsmall] with n hn
  have hq : Measurable fun x ↦ ∫ y, ENNReal.expNeg (f y) ∂displacementKernel (ν n) x :=
    Internal.PointProcesses.measurable_integral_expNeg_kernel hf.coe_nnreal_ennreal
  have hh : Measurable fun y ↦ ENNReal.ofReal (1 - ENNReal.expNeg (f y)) :=
    (measurable_const.sub (Internal.PointProcesses.measurable_expNeg.comp hf.coe_nnreal_ennreal)).ennreal_ofReal
  have hA : Measurable fun ω ↦ ∫⁻ x, ENNReal.negLog (∫ y, ENNReal.expNeg (f y) ∂displacementKernel (ν n) x) ∂ξ ω :=
    (Measure.measurable_lintegral (Internal.PointProcesses.measurable_negLog.comp hq)).comp hξ
  have hC : Measurable fun ω ↦ ∫⁻ y, ENNReal.ofReal (1 - ENNReal.expNeg (f y)) ∂(ξ ω ∗ ν n) :=
    (Measure.measurable_lintegral hh).comp ((Internal.ErgodicTheory.measurable_conv_right (ν n)).comp hξ)
  rw [← integral_sub (Internal.LimitTheorems.Lind.integrable_expNeg_comp hA) (Internal.LimitTheorems.Lind.integrable_expNeg_comp hC)]
  have hq' : Measurable fun x ↦ ENNReal.ofReal (1 - ∫ y, ENNReal.expNeg (f y) ∂displacementKernel (ν n) x) :=
    (measurable_const.sub hq).ennreal_ofReal
  have hbound (x : EuclideanSpace ℝ (Fin d)) :=
    negLog_bounds (q := ∫ y, ENNReal.expNeg (f y) ∂displacementKernel (ν n) x) (u := (u n).toReal)
      (by
        have h := integral_mono (μ := displacementKernel (ν n) x)
          (Internal.LimitTheorems.Lind.integrable_expNeg_comp hf.coe_nnreal_ennreal) (integrable_const 1) fun y ↦ Internal.PointProcesses.expNeg_le_one (f y)
        simpa using h)
      ((ENNReal.ofReal_le_iff_le_toReal (hfin n)).1 (ofReal_one_sub_le (ν n) hf x)) hn
  have hpoint (ω : Ω) := by
    refine abs_expNeg_sub_le (a := ∫⁻ x, ENNReal.negLog (∫ y, ENNReal.expNeg (f y) ∂displacementKernel (ν n) x) ∂ξ ω)
      (b := ∫⁻ y, ENNReal.ofReal (1 - ENNReal.expNeg (f y)) ∂(ξ ω ∗ ν n)) (u := (u n).toReal) ENNReal.toReal_nonneg ?_ ?_
    · rw [lintegral_conv_eq _ _ hf]
      exact lintegral_mono fun x ↦ (hbound x).1
    · rw [lintegral_conv_eq _ _ hf, ← lintegral_const_mul _ hq']
      exact lintegral_mono fun x ↦ (hbound x).2
  refine (norm_integral_le_of_norm_le_const (C := 2 * (u n).toReal) (ae_of_all _ fun ω ↦ ?_)).trans_eq (by simp)
  rw [Real.norm_eq_abs]
  exact hpoint ω

end Kallenberg.Internal.ParticleSystems.LaplaceError
