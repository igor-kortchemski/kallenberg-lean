/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.FiniteVariationChainRule
public import Kallenberg.Internal.StochasticCalculus.StepProcessChecks
public import Kallenberg.Internal.StochasticCalculus.CovariationIntegrability
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Kallenberg.Internal.StochasticCalculus.SamplingTruncation

/-! # Auxiliary results ([kallenberg2021], 18.23: approximation by elementary processes)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.Approximation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Kallenberg.Internal.StochasticCalculus
attribute [local instance] isLocallyFiniteMeasure_pathMeasure
  isLocallyFiniteMeasure_pathVariationMeasure

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-! ### Exponential smoothing along a continuous nondecreasing path -/

section Smoothing

variable {b : ℝ≥0 → ℝ}

/-- The exponential smoothing `n exp (-n b_t) ∫_{(0, t]} exp (n b_s) f_s db_s` of a function `f`
along a continuous nondecreasing path `b`. -/
noncomputable def expSmoothing (b : ℝ≥0 → ℝ) (n : ℝ) (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  n * Real.exp (-(n * b t)) * ∫ s in Set.Ioc 0 t, Real.exp (n * b s) * f s ∂pathMeasure b

private lemma pathVariationMeasure_of_monotone (hb : Monotone b) (hbc : Continuous b) :
    pathVariationMeasure b = pathMeasure b :=
  ((pathIntegral_spec (locallyBoundedVariationOn_of_monotone hb) hbc.isRightContinuous).2.2.2 hb).1

private lemma pathIntegral_of_monotone (hb : Monotone b) (hbc : Continuous b) (v : ℝ≥0 → ℝ) (t : ℝ≥0) :
    pathIntegral v b t = ∫ s in Set.Ioc 0 t, v s ∂pathMeasure b :=
  ((pathIntegral_spec (locallyBoundedVariationOn_of_monotone hb) hbc.isRightContinuous).2.2.2 hb).2 v t

private lemma integrableOn_of_continuous {v : ℝ≥0 → ℝ} (hv : Continuous v) (r t : ℝ≥0) :
    IntegrableOn v (Set.Ioc r t) (pathMeasure b) :=
  (hv.integrableOn_Icc (a := 0) (b := t)).mono_set fun _ hs ↦ ⟨zero_le, hs.2⟩

private lemma integrableOn_exp_mul (hbc : Continuous b) (n : ℝ) {f : ℝ≥0 → ℝ} {r t : ℝ≥0}
    (hf : IntegrableOn f (Set.Ioc r t) (pathMeasure b)) :
    IntegrableOn (fun s ↦ Real.exp (n * b s) * f s) (Set.Ioc r t) (pathMeasure b) := by
  have hcont : Continuous fun s ↦ Real.exp (n * b s) := by fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := r) (b := t)).exists_bound_of_continuousOn hcont.continuousOn
  refine Integrable.bdd_mul (c := C) hf hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hC s ⟨hs.1.le, hs.2⟩

/-- The substitution rule for `-exp (-n b)` along a continuous nondecreasing path. -/
private lemma integral_exp_neg_pathMeasure (hb : Monotone b) (hbc : Continuous b) (n : ℝ) {r t : ℝ≥0} (hrt : r ≤ t) :
    ∫ s in Set.Ioc r t, n * Real.exp (-(n * b s)) ∂pathMeasure b =
      Real.exp (-(n * b r)) - Real.exp (-(n * b t)) := by
  let F : (Fin 1 → ℝ) → ℝ := fun y ↦ Real.exp (-(n * y 0))
  have hF : ContDiff ℝ 1 F := by
    have h : ContDiff ℝ 1 (fun y : Fin 1 → ℝ ↦ -(n * y 0)) := by fun_prop
    exact Real.contDiff_exp.comp h
  have hd (y : Fin 1 → ℝ) : partialDeriv 0 F y = -(n * Real.exp (-(n * y 0))) := by
    have h : HasFDerivAt F (Real.exp (-(n * y 0)) •
        -(n • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)) y :=
      (((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) y).const_mul n).neg).exp
    rw [partialDeriv, h.fderiv]
    simp
    ring
  have hv : Continuous fun s ↦ n * Real.exp (-(n * b s)) := by fun_prop
  have key (u : ℝ≥0) : Real.exp (-(n * b u)) =
      Real.exp (-(n * b 0)) - ∫ s in Set.Ioc 0 u, n * Real.exp (-(n * b s)) ∂pathMeasure b := by
    have h := comp_eq_add_sum_pathIntegral (x := fun s (_ : Fin 1) ↦ b s) (continuous_pi fun _ ↦ hbc)
      (fun _ ↦ locallyBoundedVariationOn_of_monotone hb) hF u
    simp only [Fin.sum_univ_one, hd, pathIntegral_of_monotone hb hbc, integral_neg, ← sub_eq_add_neg] at h
    exact h
  have hunion : ∫ s in Set.Ioc 0 t, n * Real.exp (-(n * b s)) ∂pathMeasure b =
      (∫ s in Set.Ioc 0 r, n * Real.exp (-(n * b s)) ∂pathMeasure b) +
        ∫ s in Set.Ioc r t, n * Real.exp (-(n * b s)) ∂pathMeasure b := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ r) hrt]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (integrableOn_of_continuous hv 0 r) (integrableOn_of_continuous hv r t)
  have h1 := key r
  have h2 := key t
  linarith

private lemma lintegral_exp_neg_pathMeasure (hb : Monotone b) (hbc : Continuous b) {n : ℝ} (hn : 0 < n) {r t : ℝ≥0}
    (hrt : r ≤ t) :
    ∫⁻ s in Set.Ioc r t, ENNReal.ofReal (n * Real.exp (-(n * b s))) ∂pathMeasure b =
      ENNReal.ofReal (Real.exp (-(n * b r)) - Real.exp (-(n * b t))) := by
  have hv : Continuous fun s ↦ n * Real.exp (-(n * b s)) := by fun_prop
  rw [← integral_exp_neg_pathMeasure hb hbc n hrt]
  exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_of_continuous hv r t)
    (.of_forall fun s ↦ by positivity)).symm

/-- The exponential smoothing is a contraction in `L¹` on every interval `(0, T]`. -/
theorem lintegral_expSmoothing_le (hb : Monotone b) (hbc : Continuous b) {n : ℝ} (hn : 0 < n) {f : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : AEMeasurable f ((pathMeasure b).restrict (Set.Ioc 0 T))) :
    ∫⁻ t in Set.Ioc 0 T, ‖expSmoothing b n f t‖ₑ ∂pathMeasure b ≤ ∫⁻ s in Set.Ioc 0 T, ‖f s‖ₑ ∂pathMeasure b := by
  have : IsFiniteMeasure ((pathMeasure b).restrict (Set.Ioc 0 T)) :=
    ⟨by simpa using pathMeasure_lt_top hb hbc.isRightContinuous T⟩
  let K : ℝ≥0 → ℝ≥0 → ℝ≥0∞ := fun t s ↦ {p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1}.indicator
    (fun p ↦ ENNReal.ofReal (n * Real.exp (-(n * b p.1))) * ENNReal.ofReal (Real.exp (n * b p.2))) (t, s)
  have hK : Measurable (Function.uncurry K) := by
    refine Measurable.indicator ?_ (measurableSet_le measurable_snd measurable_fst)
    have hbm := hbc.measurable
    fun_prop
  have h1 : ∀ t ∈ Set.Ioc 0 T, ‖expSmoothing b n f t‖ₑ ≤
      ∫⁻ s in Set.Ioc 0 T, K t s * ‖f s‖ₑ ∂pathMeasure b := by
    intro t ht
    calc ‖expSmoothing b n f t‖ₑ
        = ENNReal.ofReal (n * Real.exp (-(n * b t))) *
            ‖∫ s in Set.Ioc 0 t, Real.exp (n * b s) * f s ∂pathMeasure b‖ₑ := by
          rw [expSmoothing, enorm_mul, Real.enorm_of_nonneg (by positivity)]
      _ ≤ ENNReal.ofReal (n * Real.exp (-(n * b t))) *
            ∫⁻ s in Set.Ioc 0 t, ‖Real.exp (n * b s) * f s‖ₑ ∂pathMeasure b := by
          gcongr
          exact enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ s in Set.Ioc 0 t, K t s * ‖f s‖ₑ ∂pathMeasure b := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          have hmem : (t, s) ∈ {p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1} := hs.2
          simp only [K]
          rw [Set.indicator_of_mem hmem, enorm_mul, Real.enorm_of_nonneg (Real.exp_pos _).le, mul_assoc]
      _ ≤ ∫⁻ s in Set.Ioc 0 T, K t s * ‖f s‖ₑ ∂pathMeasure b :=
          lintegral_mono_set (Set.Ioc_subset_Ioc_right ht.2)
  have h2 : ∀ s ∈ Set.Ioc 0 T, ∫⁻ t in Set.Ioc 0 T, K t s * ‖f s‖ₑ ∂pathMeasure b ≤ ‖f s‖ₑ := by
    intro s hs
    rw [lintegral_mul_const' _ _ enorm_ne_top]
    refine mul_le_of_le_one_left zero_le ?_
    have hs0 : pathMeasure b {s} = 0 := (continuous_iff_pathMeasure_singleton hb hbc.isRightContinuous).1 hbc s
    calc ∫⁻ t in Set.Ioc 0 T, K t s ∂pathMeasure b
        ≤ ∫⁻ t in Set.Icc s T, ENNReal.ofReal (n * Real.exp (-(n * b t))) *
            ENNReal.ofReal (Real.exp (n * b s)) ∂pathMeasure b := by
          rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Icc]
          refine lintegral_mono fun t ↦ ?_
          by_cases ht : t ∈ Set.Ioc 0 T
          · by_cases hst : s ≤ t
            · have hmem : (t, s) ∈ {p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1} := hst
              have hmem' : t ∈ Set.Icc s T := ⟨hst, ht.2⟩
              rw [Set.indicator_of_mem ht, Set.indicator_of_mem hmem']
              simp only [K]
              rw [Set.indicator_of_mem hmem]
            · have hmem : (t, s) ∉ {p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1} := hst
              rw [Set.indicator_of_mem ht]
              simp only [K]
              rw [Set.indicator_of_notMem hmem]
              exact zero_le
          · rw [Set.indicator_of_notMem ht]
            exact zero_le
      _ = ∫⁻ t in Set.Ioc s T, ENNReal.ofReal (n * Real.exp (-(n * b t))) *
            ENNReal.ofReal (Real.exp (n * b s)) ∂pathMeasure b := by
          rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc' hs0)]
      _ = ENNReal.ofReal ((Real.exp (-(n * b s)) - Real.exp (-(n * b T))) * Real.exp (n * b s)) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_exp_neg_pathMeasure hb hbc hn hs.2,
            ENNReal.ofReal_mul' (Real.exp_pos _).le]
      _ ≤ 1 := by
          rw [ENNReal.ofReal_le_one, sub_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
          have : 0 < Real.exp (-(n * b T)) * Real.exp (n * b s) := by positivity
          linarith
  calc ∫⁻ t in Set.Ioc 0 T, ‖expSmoothing b n f t‖ₑ ∂pathMeasure b
      ≤ ∫⁻ t in Set.Ioc 0 T, ∫⁻ s in Set.Ioc 0 T, K t s * ‖f s‖ₑ ∂pathMeasure b ∂pathMeasure b :=
        setLIntegral_mono' measurableSet_Ioc h1
    _ = ∫⁻ s in Set.Ioc 0 T, ∫⁻ t in Set.Ioc 0 T, K t s * ‖f s‖ₑ ∂pathMeasure b ∂pathMeasure b := by
        refine lintegral_lintegral_swap (f := fun t s ↦ K t s * ‖f s‖ₑ) ?_
        exact hK.aemeasurable.mul (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).enorm
    _ ≤ ∫⁻ s in Set.Ioc 0 T, ‖f s‖ₑ ∂pathMeasure b := setLIntegral_mono' measurableSet_Ioc h2

/-- The exponential smoothing of a function integrable on every interval `(0, t]` is continuous. -/
theorem continuous_expSmoothing (hb : Monotone b) (hbc : Continuous b) (n : ℝ) {f : ℝ≥0 → ℝ}
    (hf : ∀ t, IntegrableOn f (Set.Ioc 0 t) (pathMeasure b)) : Continuous (expSmoothing b n f) := by
  have h : Continuous (pathIntegral (fun s ↦ Real.exp (n * b s) * f s) b) := by
    refine continuous_pathIntegral (locallyBoundedVariationOn_of_monotone hb) hbc fun t ↦ ?_
    rw [pathVariationMeasure_of_monotone hb hbc]
    exact integrableOn_exp_mul hbc n (hf t)
  have h2 : expSmoothing b n f =
      fun t ↦ n * Real.exp (-(n * b t)) * pathIntegral (fun s ↦ Real.exp (n * b s) * f s) b t := by
    funext t
    rw [expSmoothing, pathIntegral_of_monotone hb hbc]
  rw [h2]
  fun_prop

private lemma aestronglyMeasurable_expSmoothing (hb : Monotone b) (hbc : Continuous b) (n : ℝ) {f : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : IntegrableOn f (Set.Ioc 0 T) (pathMeasure b)) :
    AEStronglyMeasurable (expSmoothing b n f) ((pathMeasure b).restrict (Set.Ioc 0 T)) := by
  have hg : Integrable ((Set.Ioc 0 T).indicator f) (pathMeasure b) := (integrable_indicator_iff measurableSet_Ioc).2 hf
  have h := (continuous_expSmoothing hb hbc n (f := (Set.Ioc 0 T).indicator f) fun t ↦ hg.integrableOn)
  refine h.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [expSmoothing, expSmoothing]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hs' : s ∈ Set.Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  simp only [Set.indicator_of_mem hs']

/-- The integral over `(r, t]` of `n exp (n b) f` is at most that of `n exp (n b) C`, for `|f| ≤ C`.
-/
private lemma abs_integral_exp_mul_le (hb : Monotone b) (hbc : Continuous b) {n : ℝ} (hn : 0 < n) {f : ℝ≥0 → ℝ}
    {r t : ℝ≥0} (hrt : r ≤ t) {C : ℝ} (hC : ∀ s ∈ Set.Ioc r t, |f s| ≤ C) :
    |n * ∫ s in Set.Ioc r t, Real.exp (n * b s) * f s ∂pathMeasure b| ≤
      C * (Real.exp (n * b t) - Real.exp (n * b r)) := by
  have hv : Continuous fun s ↦ n * Real.exp (n * b s) := by fun_prop
  rw [← integral_const_mul, ← integral_exp_mul_pathMeasure hbc hb n hn hrt, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrableOn_of_continuous hv r t).const_mul C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have h1 : 0 ≤ n * Real.exp (n * b s) := by positivity
  rw [Real.norm_eq_abs, ← mul_assoc, abs_mul, abs_of_nonneg h1, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC s hs) h1

/-- The exponential smoothing of a function bounded by `C` is bounded by `C`. -/
theorem abs_expSmoothing_le (hb : Monotone b) (hbc : Continuous b) {n : ℝ} (hn : 0 < n) {f : ℝ≥0 → ℝ} {t : ℝ≥0}
    {C : ℝ} (h0 : 0 ≤ C) (hC : ∀ s ∈ Set.Ioc 0 t, |f s| ≤ C) : |expSmoothing b n f t| ≤ C := by
  have h := abs_integral_exp_mul_le hb hbc hn (zero_le (a := t)) hC
  have h2 : expSmoothing b n f t =
      Real.exp (-(n * b t)) * (n * ∫ s in Set.Ioc 0 t, Real.exp (n * b s) * f s ∂pathMeasure b) := by
    rw [expSmoothing]
    ring
  rw [h2, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(n * b t)) * |n * ∫ s in Set.Ioc 0 t, Real.exp (n * b s) * f s ∂pathMeasure b|
      ≤ Real.exp (-(n * b t)) * (C * Real.exp (n * b t)) := by
        refine mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left ?_ h0)) (Real.exp_pos _).le
        linarith [Real.exp_pos (n * b 0)]
    _ = C * (Real.exp (-(n * b t)) * Real.exp (n * b t)) := by ring
    _ = C := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- The difference between a bounded function and its exponential smoothing at `t`, when the
function is within `ε` of its value at `t` on `(r, t]`. -/
private lemma abs_expSmoothing_sub_le (hb : Monotone b) (hbc : Continuous b) {n : ℝ} (hn : 0 < n) {f : ℝ≥0 → ℝ}
    {r t : ℝ≥0} (hrt : r ≤ t) (hf : IntegrableOn f (Set.Ioc 0 t) (pathMeasure b)) {C ε : ℝ} (h0 : 0 ≤ C) (hε : 0 ≤ ε)
    (hC : ∀ s, |f s| ≤ C) (hfε : ∀ s ∈ Set.Ioc r t, |f s - f t| ≤ ε) :
    |expSmoothing b n f t - f t| ≤ ε + 2 * C * Real.exp (-(n * (b t - b r))) := by
  have hf1 := hf.mono_set (Set.Ioc_subset_Ioc_right hrt)
  have hf2 := hf.mono_set (Set.Ioc_subset_Ioc_left (zero_le (a := r)))
  have hv : Continuous fun s ↦ Real.exp (n * b s) := by fun_prop
  have hA := abs_integral_exp_mul_le hb hbc hn (zero_le (a := r)) (f := f) (C := C) fun s _ ↦ hC s
  have hB := abs_integral_exp_mul_le hb hbc hn hrt (f := fun s ↦ f s - f t) hfε
  have hexp := integral_exp_mul_pathMeasure hbc hb n hn hrt
  rw [integral_const_mul] at hexp
  have hunion : ∫ s in Set.Ioc 0 t, Real.exp (n * b s) * f s ∂pathMeasure b =
      (∫ s in Set.Ioc 0 r, Real.exp (n * b s) * f s ∂pathMeasure b) +
        ∫ s in Set.Ioc r t, Real.exp (n * b s) * f s ∂pathMeasure b := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ r) hrt]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (integrableOn_exp_mul hbc n hf1) (integrableOn_exp_mul hbc n hf2)
  have hsplit : ∫ s in Set.Ioc r t, Real.exp (n * b s) * (f s - f t) ∂pathMeasure b =
      (∫ s in Set.Ioc r t, Real.exp (n * b s) * f s ∂pathMeasure b) -
        (∫ s in Set.Ioc r t, Real.exp (n * b s) ∂pathMeasure b) * f t := by
    simp only [mul_sub]
    rw [integral_sub (integrableOn_exp_mul hbc n hf2) ((integrableOn_of_continuous hv r t).mul_const _),
      integral_mul_const]
  set I1 := ∫ s in Set.Ioc 0 r, Real.exp (n * b s) * f s ∂pathMeasure b
  set I2 := ∫ s in Set.Ioc r t, Real.exp (n * b s) * (f s - f t) ∂pathMeasure b
  have hone : Real.exp (-(n * b t)) * Real.exp (n * b t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hdecomp : expSmoothing b n f t - f t =
      Real.exp (-(n * b t)) * (n * I1 + n * I2 - Real.exp (n * b r) * f t) := by
    rw [expSmoothing, hunion, hsplit]
    linear_combination f t * hone + Real.exp (-(n * b t)) * f t * hexp
  rw [hdecomp, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h3 : |n * I1 + n * I2 - Real.exp (n * b r) * f t| ≤
      C * Real.exp (n * b r) + ε * Real.exp (n * b t) + Real.exp (n * b r) * C := by
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact hA.trans (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (n * b 0)]) h0)
    · exact hB.trans (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (n * b r)]) hε)
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hC t) (Real.exp_pos _).le
  have hexp2 : Real.exp (-(n * (b t - b r))) = Real.exp (-(n * b t)) * Real.exp (n * b r) := by
    rw [← Real.exp_add]
    ring_nf
  calc _ ≤ Real.exp (-(n * b t)) * (C * Real.exp (n * b r) + ε * Real.exp (n * b t) + Real.exp (n * b r) * C) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = ε + 2 * C * Real.exp (-(n * (b t - b r))) := by
        rw [hexp2]
        linear_combination ε * hone

/-- The exponential smoothing of a bounded continuous function converges to it at every time
`t > 0`. -/
private lemma tendsto_expSmoothing (hb : StrictMono b) (hbc : Continuous b) {f : ℝ≥0 → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ s, |f s| ≤ C) {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ expSmoothing b (n + 1) f t) atTop (𝓝 (f t)) := by
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr, hrt⟩ : ∃ r < t, ∀ s ∈ Set.Ioc r t, |f s - f t| ≤ ε / 2 := by
    have h1 : ∀ᶠ s in 𝓝 t, |f s - f t| ≤ ε / 2 := by
      have h2 := (Metric.tendsto_nhds.1 (hf.continuousAt (x := t)).tendsto) (ε / 2) (by positivity)
      filter_upwards [h2] with s hs
      exact (Real.dist_eq _ _ ▸ hs).le
    obtain ⟨r, hr, hrs⟩ := exists_Ioc_subset_of_mem_nhds h1 ⟨0, ht⟩
    exact ⟨r, hr, fun s hs ↦ hrs hs⟩
  have hpos : 0 < b t - b r := sub_pos.2 (hb hr)
  have hlim : Tendsto (fun n : ℕ ↦ 2 * C * Real.exp (-(((n : ℝ) + 1) * (b t - b r)))) atTop (𝓝 (2 * C * 0)) := by
    refine Tendsto.const_mul _ (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
    exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const hpos
  rw [mul_zero] at hlim
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := abs_expSmoothing_sub_le hb.monotone hbc (show (0 : ℝ) < (n : ℝ) + 1 by positivity) hr.le
    (integrableOn_of_continuous hf 0 t) h0 (show 0 ≤ ε / 2 by positivity) hC hrt
  have h2 := hN n hn
  linarith

/-- For a strictly increasing continuous path `b`, the exponential smoothings of a function
integrable on `(0, T]` for `db` converge to it in `L¹` on `(0, T]`. This is a statement for one
path. -/
theorem tendsto_lintegral_expSmoothing_sub (hb : StrictMono b) (hbc : Continuous b) {f : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : IntegrableOn f (Set.Ioc 0 T) (pathMeasure b)) :
    Tendsto (fun n : ℕ ↦ ∫⁻ t in Set.Ioc 0 T, ‖expSmoothing b (n + 1) f t - f t‖ₑ ∂pathMeasure b) atTop (𝓝 0) := by
  have hfin : IsFiniteMeasure ((pathMeasure b).restrict (Set.Ioc 0 T)) :=
    ⟨by simpa using pathMeasure_lt_top hb.monotone hbc.isRightContinuous T⟩
  refine tendsto_lintegral_smoothing (μ := (pathMeasure b).restrict (Set.Ioc 0 T))
    (fun (n : ℕ) f ↦ expSmoothing b (n + 1) f) ?_ ?_ ?_ ?_ hf
  · intro n f g hf hg
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hf' := integrableOn_exp_mul hbc ((n : ℝ) + 1) (IntegrableOn.mono_set hf (Set.Ioc_subset_Ioc_right ht.2))
    have hg' := integrableOn_exp_mul hbc ((n : ℝ) + 1) (IntegrableOn.mono_set hg (Set.Ioc_subset_Ioc_right ht.2))
    simp only [Pi.sub_apply, expSmoothing, mul_sub]
    rw [integral_sub hf' hg', mul_sub]
  · intro n f hf
    exact aestronglyMeasurable_expSmoothing hb.monotone hbc _ hf
  · intro n f hf
    exact lintegral_expSmoothing_le hb.monotone hbc (by positivity) hf.aestronglyMeasurable.aemeasurable
  · intro g
    have hC (s : ℝ≥0) : |g s| ≤ ‖g‖ := g.norm_coe_le_norm s
    have hcont (n : ℕ) : Continuous (expSmoothing b ((n : ℝ) + 1) g) :=
      continuous_expSmoothing hb.monotone hbc _ fun t ↦ integrableOn_of_continuous g.continuous 0 t
    have h := tendsto_lintegral_of_dominated_convergence (μ := (pathMeasure b).restrict (Set.Ioc 0 T))
      (F := fun (n : ℕ) t ↦ ‖expSmoothing b (n + 1) g t - g t‖ₑ) (f := fun _ ↦ 0)
      (fun _ ↦ ENNReal.ofReal (2 * ‖g‖)) (fun n ↦ ((hcont n).sub g.continuous).measurable.enorm) ?_ ?_ ?_
    · simpa using h
    · intro n
      refine .of_forall fun t ↦ ?_
      change ‖expSmoothing b (n + 1) g t - g t‖ₑ ≤ ENNReal.ofReal (2 * ‖g‖)
      rw [Real.enorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans ?_)
      have h1 := abs_expSmoothing_le hb.monotone hbc (show (0 : ℝ) < (n : ℝ) + 1 by positivity) (t := t) (norm_nonneg g)
        fun s _ ↦ hC s
      linarith [hC t]
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h1 := (tendsto_expSmoothing hb hbc g.continuous hC ht.1).sub_const (g t)
      simpa using h1.enorm

end Smoothing

/-! ### The approximation error of a process -/

section ApproxError

/-- An adapted process whose paths are all continuous and nondecreasing. -/
private structure IsRegularClock (𝓕 : Filtration ℝ≥0 m) (Q : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : Adapted 𝓕 Q
  mono : ∀ ω, Monotone fun t ↦ Q t ω
  continuous : ∀ ω, Continuous fun t ↦ Q t ω

/-- The error `∫_0^T U² dQ + ∫_0^T |U| dR`. -/
private noncomputable def approxError (Q R U : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  increasingIntegral (fun s ω ↦ ‖U s ω‖ₑ ^ 2) Q T ω + increasingIntegral (fun s ω ↦ ‖U s ω‖ₑ) R T ω

private lemma approxError_mono (Q R U : ℝ≥0 → Ω → ℝ) {S T : ℝ≥0} (h : S ≤ T) (ω : Ω) :
    approxError Q R U S ω ≤ approxError Q R U T ω :=
  add_le_add (lintegral_mono_set (Set.Ioc_subset_Ioc_right h)) (lintegral_mono_set (Set.Ioc_subset_Ioc_right h))

private lemma isStronglyProgressive_sub {U V : ℝ≥0 → Ω → ℝ} (hU : IsStronglyProgressive 𝓕 U)
    (hV : IsStronglyProgressive 𝓕 V) : IsStronglyProgressive 𝓕 fun s ω ↦ U s ω - V s ω :=
  fun t ↦ (hU t).sub (hV t)

private lemma isStronglyProgressive_toProcess (W : StepProcess 𝓕) : IsStronglyProgressive 𝓕 W.toProcess :=
  (stepProcess_isStronglyPredictable_and_zero W).1.isStronglyProgressive

private lemma enorm_add_sq_le (a b : ℝ) : ‖a + b‖ₑ ^ 2 ≤ 4 * ‖a‖ₑ ^ 2 + 4 * ‖b‖ₑ ^ 2 := by
  have h4 (x : ℝ≥0∞) : (x + x) ^ 2 = 4 * x ^ 2 := by ring
  rcases le_total ‖a‖ₑ ‖b‖ₑ with h | h
  · calc ‖a + b‖ₑ ^ 2 ≤ (‖b‖ₑ + ‖b‖ₑ) ^ 2 :=
          pow_le_pow_left₀ zero_le ((enorm_add_le a b).trans (add_le_add h le_rfl)) 2
      _ ≤ _ := by rw [h4]; exact le_add_self
  · calc ‖a + b‖ₑ ^ 2 ≤ (‖a‖ₑ + ‖a‖ₑ) ^ 2 :=
          pow_le_pow_left₀ zero_le ((enorm_add_le a b).trans (add_le_add le_rfl h)) 2
      _ ≤ _ := by rw [h4]; exact le_self_add

private lemma approxError_add_le {Q R U V : ℝ≥0 → Ω → ℝ} (hU : IsStronglyProgressive 𝓕 U)
    (hV : IsStronglyProgressive 𝓕 V) (T : ℝ≥0) (ω : Ω) :
    approxError Q R (fun s ω ↦ U s ω + V s ω) T ω ≤ 4 * approxError Q R U T ω + 4 * approxError Q R V T ω := by
  have hUm := (measurable_section_of_isStronglyProgressive hU ω).enorm
  have hVm := (measurable_section_of_isStronglyProgressive hV ω).enorm
  have key (μ : Measure ℝ≥0) (f g h : ℝ≥0 → ℝ≥0∞) (hf : Measurable f) (hle : ∀ s, h s ≤ 4 * f s + 4 * g s) :
      ∫⁻ s, h s ∂μ ≤ 4 * ∫⁻ s, f s ∂μ + 4 * ∫⁻ s, g s ∂μ := by
    rw [← lintegral_const_mul' 4 f (by norm_num), ← lintegral_const_mul' 4 g (by norm_num),
      ← lintegral_add_left (hf.const_mul 4)]
    exact lintegral_mono hle
  have h1 := key ((pathMeasure fun s ↦ Q s ω).restrict (Set.Ioc 0 T)) (fun s ↦ ‖U s ω‖ₑ ^ 2) (fun s ↦ ‖V s ω‖ₑ ^ 2)
    (fun s ↦ ‖U s ω + V s ω‖ₑ ^ 2) (hUm.pow_const 2) fun s ↦ enorm_add_sq_le _ _
  have h2 := key ((pathMeasure fun s ↦ R s ω).restrict (Set.Ioc 0 T)) (fun s ↦ ‖U s ω‖ₑ) (fun s ↦ ‖V s ω‖ₑ)
    (fun s ↦ ‖U s ω + V s ω‖ₑ) hUm fun s ↦ (enorm_add_le _ _).trans
      (add_le_add (le_mul_of_one_le_left zero_le (by norm_num)) (le_mul_of_one_le_left zero_le (by norm_num)))
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  simp only [approxError, increasingIntegral]
  ring

variable {P : Measure Ω} [IsProbabilityMeasure P]

private lemma tendsto_measure_le_of_ae {E : ℕ → Ω → ℝ≥0∞} (hE : ∀ k, Measurable (E k))
    (h : ∀ᵐ ω ∂P, Tendsto (fun k ↦ E k ω) atTop (𝓝 0)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun k ↦ P {ω | ε ≤ E k ω}) atTop (𝓝 0) := by
  have h1 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) atTop (A := ∅)
    (As := fun k ↦ {ω | ε ≤ E k ω}) MeasurableSet.empty (fun k ↦ measurableSet_le measurable_const (hE k)) ?_
  · simpa using h1
  · filter_upwards [h] with ω hω
    filter_upwards [hω.eventually (gt_mem_nhds hε)] with k hk
    simpa using hk

/-- A process is approximable if, on every interval `[0, T]`, elementary processes are close to it
in probability. -/
private def IsApproximable (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (Q R V : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ (T : ℝ≥0) (ε : ℝ≥0∞), 0 < ε → ∃ W : StepProcess 𝓕, W.IsElementary ∧
    P {ω | ε ≤ approxError Q R (fun s ω ↦ W.toProcess s ω - V s ω) T ω} ≤ ε

omit [IsProbabilityMeasure P] in
private lemma measurable_approxError (h𝓕 : 𝓕.IsCompleteFor P) {Q R U : ℝ≥0 → Ω → ℝ} (hQ : IsRegularClock 𝓕 Q)
    (hR : IsRegularClock 𝓕 R) (hU : IsStronglyProgressive 𝓕 U) (T : ℝ≥0) : Measurable (approxError Q R U T) := by
  have h1 := (adapted_increasingIntegral_and_continuous_of_lt_top h𝓕 hQ.adapted (.of_forall hQ.mono) (.of_forall hQ.continuous)
    (V := fun s ω ↦ ‖U s ω‖ₑ ^ 2) fun t ↦ ((measurable_enorm.pow_const 2).comp (hU t).measurable).stronglyMeasurable).1 T
  have h2 := (adapted_increasingIntegral_and_continuous_of_lt_top h𝓕 hR.adapted (.of_forall hR.mono) (.of_forall hR.continuous)
    (V := fun s ω ↦ ‖U s ω‖ₑ) fun t ↦ (measurable_enorm.comp (hU t).measurable).stronglyMeasurable).1 T
  exact (h1.mono (𝓕.le T) le_rfl).add (h2.mono (𝓕.le T) le_rfl)

/-- A limit of approximable processes, almost surely for the error on every interval, is
approximable. -/
private lemma IsApproximable.of_tendsto (h𝓕 : 𝓕.IsCompleteFor P) {Q R V : ℝ≥0 → Ω → ℝ} {U : ℕ → ℝ≥0 → Ω → ℝ}
    (hQ : IsRegularClock 𝓕 Q) (hR : IsRegularClock 𝓕 R) (hU : ∀ j, IsStronglyProgressive 𝓕 (U j))
    (hV : IsStronglyProgressive 𝓕 V) (h : ∀ j, IsApproximable 𝓕 P Q R (U j))
    (hlim : ∀ T, ∀ᵐ ω ∂P, Tendsto (fun j ↦ approxError Q R (fun s ω ↦ U j s ω - V s ω) T ω) atTop (𝓝 0)) :
    IsApproximable 𝓕 P Q R V := by
  intro T ε hε
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧ δ * 8 = ε :=
    ⟨ε / 8, ENNReal.div_pos hε.ne' (by norm_num), ENNReal.div_mul_cancel (by norm_num) (by norm_num)⟩
  have h1 := tendsto_measure_le_of_ae (P := P)
    (fun j ↦ measurable_approxError h𝓕 hQ hR (isStronglyProgressive_sub (hU j) hV) T) (hlim T) hδ
  obtain ⟨j, hj⟩ := (h1.eventually (ge_mem_nhds hδ)).exists
  obtain ⟨W, hW, hWP⟩ := h j T δ hδ
  refine ⟨W, hW, ?_⟩
  calc P {ω | ε ≤ approxError Q R (fun s ω ↦ W.toProcess s ω - V s ω) T ω}
      ≤ P ({ω | δ ≤ approxError Q R (fun s ω ↦ W.toProcess s ω - U j s ω) T ω} ∪
          {ω | δ ≤ approxError Q R (fun s ω ↦ U j s ω - V s ω) T ω}) := by
        refine measure_mono fun ω (hω : ε ≤ _) ↦ ?_
        by_contra hcon
        rw [Set.mem_union, not_or] at hcon
        have ha : approxError Q R (fun s ω ↦ W.toProcess s ω - U j s ω) T ω < δ := not_le.1 hcon.1
        have hb : approxError Q R (fun s ω ↦ U j s ω - V s ω) T ω < δ := not_le.1 hcon.2
        have h3 := approxError_add_le (Q := Q) (R := R)
          (isStronglyProgressive_sub (isStronglyProgressive_toProcess W) (hU j)) (isStronglyProgressive_sub (hU j) hV) T ω
        simp only [sub_add_sub_cancel] at h3
        generalize approxError Q R (fun s ω ↦ W.toProcess s ω - U j s ω) T ω = a at ha h3
        generalize approxError Q R (fun s ω ↦ U j s ω - V s ω) T ω = b at hb h3
        have h4 : a + b < δ + δ := ENNReal.add_lt_add ha hb
        have h5 : (a + b + (a + b)) + (a + b + (a + b)) < (δ + δ + (δ + δ)) + (δ + δ + (δ + δ)) :=
          ENNReal.add_lt_add (ENNReal.add_lt_add h4 h4) (ENNReal.add_lt_add h4 h4)
        refine absurd (hω.trans h3) (not_le.2 ?_)
        calc 4 * a + 4 * b = (a + b + (a + b)) + (a + b + (a + b)) := by ring
          _ < (δ + δ + (δ + δ)) + (δ + δ + (δ + δ)) := h5
          _ = δ * 8 := by ring
          _ = ε := hδε
    _ ≤ δ + δ := (measure_union_le _ _).trans (add_le_add hWP hj)
    _ = δ * 2 := by ring
    _ ≤ δ * 8 := mul_le_mul_right (by norm_num) δ
    _ = ε := hδε

private lemma isApproximable_of_continuous (h𝓕 : 𝓕.IsCompleteFor P) {Q R V : ℝ≥0 → Ω → ℝ} (hQ : IsRegularClock 𝓕 Q)
    (hR : IsRegularClock 𝓕 R) (hV : Adapted 𝓕 V) (hVc : ∀ ω, Continuous fun t ↦ V t ω) {C : ℝ}
    (hC : ∀ t ω, |V t ω| ≤ C) : IsApproximable 𝓕 P Q R V := by
  refine IsApproximable.of_tendsto h𝓕 (U := fun k ↦ (dyadicSampledStep V hV k).toProcess) hQ hR
    (fun k ↦ isStronglyProgressive_toProcess _) (hV.stronglyAdapted.isStronglyProgressive_of_continuous hVc)
    (fun k T ε hε ↦ ⟨dyadicSampledStep V hV k, sampledStep_isElementary hV hC k, ?_⟩) fun T ↦ .of_forall fun ω ↦ ?_
  · have h : {ω | ε ≤ approxError Q R
        (fun s ω ↦ (dyadicSampledStep V hV k).toProcess s ω - (dyadicSampledStep V hV k).toProcess s ω) T ω} = ∅ := by
      ext ω
      simp [approxError, increasingIntegral, hε.ne']
    rw [h, measure_empty]
    exact zero_le
  · have h := (tendsto_lintegral_sampledStep_sub_sq hV hVc hC
      (pathMeasure_lt_top (hQ.mono ω) (hQ.continuous ω).isRightContinuous T) ω).add
        (tendsto_lintegral_sampledStep_sub hV hVc hC
          (pathMeasure_lt_top (hR.mono ω) (hR.continuous ω).isRightContinuous T) ω)
    rw [add_zero] at h
    exact h

omit [IsProbabilityMeasure P] in
/-- The exponential smoothing of a bounded progressive process along a regular clock is adapted. -/
private lemma adapted_expSmoothing (h𝓕 : 𝓕.IsCompleteFor P) {B V : ℝ≥0 → Ω → ℝ} (hB : IsRegularClock 𝓕 B)
    (hV : IsStronglyProgressive 𝓕 V) {C : ℝ} (hC : ∀ t ω, |V t ω| ≤ C) (n : ℝ) :
    Adapted 𝓕 fun t ω ↦ expSmoothing (fun s ↦ B s ω) n (fun s ↦ V s ω) t := by
  have hBp := hB.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hB.continuous
  have hint (ω : Ω) (t : ℝ≥0) : IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t) (pathMeasure fun s ↦ B s ω) :=
    IntegrableOn.of_bound (pathMeasure_lt_top (hB.mono ω) (hB.continuous ω).isRightContinuous t)
      (measurable_section_of_isStronglyProgressive hV ω).aestronglyMeasurable C (.of_forall fun s ↦ hC s ω)
  have hI : IsVariationIntegrand 𝓕 P B fun s ω ↦ Real.exp (n * B s ω) * V s ω := by
    refine ⟨fun t ↦ (Real.continuous_exp.comp_stronglyMeasurable ((hBp t).const_mul n)).mul (hV t),
      .of_forall fun ω t ↦ ?_⟩
    rw [pathVariationMeasure_of_monotone (hB.mono ω) (hB.continuous ω)]
    exact (integrableOn_exp_mul (hB.continuous ω) n (hint ω t)).hasFiniteIntegral
  have h1 := (finiteVariationIntegral_adapted_continuous_zero_and_hasLocallyFiniteVariation h𝓕 hB.adapted (.of_forall hB.continuous)
    (.of_forall fun ω ↦ locallyBoundedVariationOn_of_monotone (hB.mono ω)) hI).1
  intro t
  have h2 : (fun ω ↦ expSmoothing (fun s ↦ B s ω) n (fun s ↦ V s ω) t) = fun ω ↦ n * Real.exp (-(n * B t ω)) *
      finiteVariationIntegral (fun s ω ↦ Real.exp (n * B s ω) * V s ω) B t ω := by
    funext ω
    rw [expSmoothing, finiteVariationIntegral, pathIntegral_of_monotone (hB.mono ω) (hB.continuous ω)]
  have h3 : Measurable fun x : ℝ ↦ n * Real.exp (-(n * x)) := by fun_prop
  change Measurable[𝓕 t] fun ω ↦ expSmoothing (fun s ↦ B s ω) n (fun s ↦ V s ω) t
  rw [h2]
  exact (h3.comp (hB.adapted t)).mul (h1 t)

private lemma isApproximable_of_bounded (h𝓕 : 𝓕.IsCompleteFor P) {Q R V : ℝ≥0 → Ω → ℝ} (hQ : IsRegularClock 𝓕 Q)
    (hR : IsRegularClock 𝓕 R) (hV : IsStronglyProgressive 𝓕 V) {C : ℝ} (h0 : 0 ≤ C)
    (hC : ∀ t ω, |V t ω| ≤ C) : IsApproximable 𝓕 P Q R V := by
  let B : ℝ≥0 → Ω → ℝ := fun t ω ↦ Q t ω + (R t ω + (t : ℝ))
  have hidm : Monotone fun t : ℝ≥0 ↦ (t : ℝ) := fun _ _ h ↦ h
  have hBs (ω : Ω) : StrictMono fun t ↦ B t ω := fun s t hst ↦
    add_lt_add_of_le_of_lt (hQ.mono ω hst.le) (add_lt_add_of_le_of_lt (hR.mono ω hst.le) (NNReal.coe_lt_coe.2 hst))
  have hRc (ω : Ω) : Continuous fun t : ℝ≥0 ↦ R t ω + (t : ℝ) := (hR.continuous ω).add NNReal.continuous_coe
  have hB : IsRegularClock 𝓕 B := by
    refine ⟨fun t ↦ (hQ.adapted t).add ((hR.adapted t).add_const _), fun ω ↦ (hBs ω).monotone, fun ω ↦ ?_⟩
    exact (hQ.continuous ω).add (hRc ω)
  have hμ (ω : Ω) : pathMeasure (fun t ↦ B t ω) = (pathMeasure fun t ↦ Q t ω) +
      ((pathMeasure fun t ↦ R t ω) + pathMeasure fun t : ℝ≥0 ↦ (t : ℝ)) := by
    rw [← pathMeasure_add (hR.mono ω) (hR.continuous ω).isRightContinuous hidm
      NNReal.continuous_coe.isRightContinuous]
    exact pathMeasure_add (hQ.mono ω) (hQ.continuous ω).isRightContinuous ((hR.mono ω).add hidm)
      (hRc ω).isRightContinuous
  have hint (ω : Ω) (t : ℝ≥0) : IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t) (pathMeasure fun s ↦ B s ω) :=
    IntegrableOn.of_bound (pathMeasure_lt_top (hB.mono ω) (hB.continuous ω).isRightContinuous t)
      (measurable_section_of_isStronglyProgressive hV ω).aestronglyMeasurable C (.of_forall fun s ↦ hC s ω)
  let U : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ expSmoothing (fun s ↦ B s ω) (n + 1) (fun s ↦ V s ω) t
  have hUad (n : ℕ) : Adapted 𝓕 (U n) := adapted_expSmoothing h𝓕 hB hV hC _
  have hUc (n : ℕ) (ω : Ω) : Continuous fun t ↦ U n t ω :=
    continuous_expSmoothing (hB.mono ω) (hB.continuous ω) _ (hint ω)
  have hUb (n : ℕ) (t : ℝ≥0) (ω : Ω) : |U n t ω| ≤ C :=
    abs_expSmoothing_le (hB.mono ω) (hB.continuous ω) (by positivity) h0 fun s _ ↦ hC s ω
  refine IsApproximable.of_tendsto h𝓕 (U := U) hQ hR
    (fun n ↦ (hUad n).stronglyAdapted.isStronglyProgressive_of_continuous (hUc n)) hV
    (fun n ↦ isApproximable_of_continuous h𝓕 hQ hR (hUad n) (hUc n) (hUb n)) fun T ↦ .of_forall fun ω ↦ ?_
  have hlim := tendsto_lintegral_expSmoothing_sub (hBs ω) (hB.continuous ω) (hint ω T)
  have hc : ENNReal.ofReal (2 * C) + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
  have hlim' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * C) + 1) hlim (Or.inr hc)
  rw [mul_zero] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim' (fun _ ↦ zero_le) fun n ↦ ?_
  have hQB : (pathMeasure fun t ↦ Q t ω) ≤ pathMeasure fun t ↦ B t ω := by
    rw [hμ ω]
    exact Measure.le_add_right le_rfl
  have hRB : (pathMeasure fun t ↦ R t ω) ≤ pathMeasure fun t ↦ B t ω := by
    rw [hμ ω]
    exact Measure.le_add_left (Measure.le_add_right le_rfl)
  have hD (s : ℝ≥0) : ‖U n s ω - V s ω‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * C) * ‖U n s ω - V s ω‖ₑ := by
    rw [sq]
    refine mul_le_mul_left ?_ _
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans ?_)
    linarith [hUb n s ω, hC s ω]
  calc approxError Q R (fun s ω ↦ U n s ω - V s ω) T ω
      ≤ ENNReal.ofReal (2 * C) * (∫⁻ s in Set.Ioc 0 T, ‖U n s ω - V s ω‖ₑ ∂pathMeasure fun t ↦ B t ω) +
          ∫⁻ s in Set.Ioc 0 T, ‖U n s ω - V s ω‖ₑ ∂pathMeasure fun t ↦ B t ω := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact add_le_add (lintegral_mono' (Measure.restrict_mono le_rfl hQB) hD)
          (lintegral_mono' (Measure.restrict_mono le_rfl hRB) le_rfl)
    _ = _ := by rw [add_mul, one_mul]

private lemma isApproximable_of_lt_top (h𝓕 : 𝓕.IsCompleteFor P) {Q R V : ℝ≥0 → Ω → ℝ} (hQ : IsRegularClock 𝓕 Q)
    (hR : IsRegularClock 𝓕 R) (hV : IsStronglyProgressive 𝓕 V)
    (hfin : ∀ᵐ ω ∂P, ∀ T, approxError Q R V T ω < ∞) : IsApproximable 𝓕 P Q R V := by
  refine IsApproximable.of_tendsto h𝓕 (U := fun n : ℕ ↦ truncateProcess V n) hQ hR
    (fun n ↦ isStronglyProgressive_truncateProcess hV n) hV
    (fun n ↦ isApproximable_of_bounded h𝓕 hQ hR (isStronglyProgressive_truncateProcess hV n) (Nat.cast_nonneg n)
      (abs_truncateProcess_le V (Nat.cast_nonneg n))) fun T ↦ ?_
  filter_upwards [hfin] with ω hω
  obtain ⟨h1, h2⟩ := ENNReal.add_lt_top.1 (hω T)
  have h := (tendsto_lintegral_truncateProcess_sub_sq hV ω h1).add (tendsto_lintegral_truncateProcess_sub hV ω h2)
  rw [add_zero] at h
  exact h

/-- The error of an elementary process is finite. -/
private lemma approxError_toProcess_lt_top {Q R : ℝ≥0 → Ω → ℝ} (hQ : IsRegularClock 𝓕 Q)
    (hR : IsRegularClock 𝓕 R) {W : StepProcess 𝓕} (hW : W.IsElementary) (T : ℝ≥0) (ω : Ω) :
    approxError Q R W.toProcess T ω < ∞ := by
  obtain ⟨C, hC⟩ := hW.bounded
  have hle (s : ℝ≥0) : ‖W.toProcess s ω‖ₑ ≤ ENNReal.ofReal C := by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hC s ω)
  have key (μ : Measure ℝ≥0) (hμ : μ (Set.Ioc 0 T) < ∞) (f : ℝ≥0 → ℝ≥0∞) (c : ℝ≥0∞) (hc : c ≠ ∞) (hf : ∀ s, f s ≤ c) :
      ∫⁻ s in Set.Ioc 0 T, f s ∂μ < ∞ := by
    refine (lintegral_mono hf).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top hc.lt_top hμ
  exact ENNReal.add_lt_top.2
    ⟨key _ (pathMeasure_lt_top (hQ.mono ω) (hQ.continuous ω).isRightContinuous T) _ _
      (ENNReal.pow_ne_top (n := 2) ENNReal.ofReal_ne_top) fun s ↦ pow_le_pow_left₀ zero_le (hle s) 2,
    key _ (pathMeasure_lt_top (hR.mono ω) (hR.continuous ω).isRightContinuous T) _ _ ENNReal.ofReal_ne_top hle⟩

/-- The choice of the approximating elementary processes, for regular clocks. -/
private lemma exists_isElementary_of_regular (h𝓕 : 𝓕.IsCompleteFor P) {Q R V : ℝ≥0 → Ω → ℝ}
    (hQ : IsRegularClock 𝓕 Q) (hR : IsRegularClock 𝓕 R) (hV : IsStronglyProgressive 𝓕 V)
    (hfin : ∀ᵐ ω ∂P, ∀ T, approxError Q R V T ω < ∞) :
    ∃ W : ℕ → StepProcess 𝓕, (∀ n, (W n).IsElementary) ∧ ∀ᵐ ω ∂P,
      (∑' n : ℕ, approxError Q R (fun s ω ↦ (W n).toProcess s ω - V s ω) n ω < ∞) ∧
        ∀ T : ℕ, Tendsto (fun n ↦ approxError Q R (fun s ω ↦ (W n).toProcess s ω - V s ω) T ω) atTop (𝓝 0) := by
  have happ := isApproximable_of_lt_top h𝓕 hQ hR hV hfin
  choose W hW hP using fun k : ℕ ↦ happ k ((2 : ℝ≥0∞)⁻¹ ^ k) (ENNReal.pow_pos (by simp) k)
  have hgeom : Tendsto (fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  let E : ℕ → ℕ → Ω → ℝ≥0∞ := fun n k ω ↦ approxError Q R (fun s ω ↦ (W k).toProcess s ω - V s ω) n ω
  have hE : ∀ n ε, 0 < ε → Tendsto (fun k ↦ P {ω | ε ≤ E n k ω}) atTop (𝓝 0) := by
    intro n ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ge_atTop n, hgeom.eventually (ge_mem_nhds hε)] with k hk hkε
    refine (measure_mono fun ω (hω : ε ≤ _) ↦ ?_).trans (hP k)
    exact hkε.trans (hω.trans (approxError_mono _ _ _ (by exact_mod_cast hk) ω))
  have hEfin : ∀ n k, ∀ᵐ ω ∂P, E n k ω < ∞ := by
    intro n k
    filter_upwards [hfin] with ω hω
    have hneg : IsStronglyProgressive 𝓕 fun s ω ↦ -V s ω := fun t ↦ (hV t).neg
    have h := approxError_add_le (Q := Q) (R := R) (isStronglyProgressive_toProcess (W k)) hneg n ω
    have h2 : approxError Q R (fun s ω ↦ -V s ω) n ω = approxError Q R V n ω := by
      simp only [approxError, enorm_neg]
    rw [h2] at h
    simp only [← sub_eq_add_neg] at h
    exact h.trans_lt (ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top (by norm_num) (approxError_toProcess_lt_top hQ hR (hW k) _ ω),
        ENNReal.mul_lt_top (by norm_num) (hω _)⟩)
  obtain ⟨k, hk⟩ := exists_index_ae_tsum_lt_top_and_tendsto E hE
    (fun n k ω ↦ approxError_mono _ _ _ (by exact_mod_cast n.le_succ) ω) hEfin
  exact ⟨fun n ↦ W (k n), fun n ↦ hW _, hk⟩

end ApproxError

/-! ### Approximation by elementary processes -/

section Approximation

variable {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- Variant of [kallenberg2021], Lemma 18.23, in summable form: For a continuous semi-martingale
`X = M + A`, with `Q = [M]`, and `V` in `L(X)`, there are elementary step processes `W n` such that,
almost surely, the errors `∫_0^n |W n - V|² dQ + ∫_0^n |W n - V| |dA|` have a finite sum over `n`,
and the errors on `[0, T]` tend to `0` for every `T`. -/
theorem exists_isElementary_tsum_lt_top (h𝓕 : 𝓕.IsCompleteFor P) {X M A Q V : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) (hQ : IsCovariation 𝓕 P M M Q)
    (hV : IsSemimartingaleIntegrand 𝓕 P X V) :
    ∃ W : ℕ → StepProcess 𝓕, (∀ n, (W n).IsElementary) ∧ ∀ᵐ ω ∂P,
      (∑' n : ℕ, (increasingIntegral (fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ 2) Q n ω +
        ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), ‖(W n).toProcess s ω - V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω)) < ∞) ∧
      ∀ T : ℝ≥0, Tendsto (fun n ↦ increasingIntegral (fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ 2) Q T ω +
        ∫⁻ s in Set.Ioc 0 T, ‖(W n).toProcess s ω - V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω)) atTop (𝓝 0) := by
  obtain ⟨M₀, A₀, hX₀, hVM, hVA⟩ := hV
  obtain ⟨hM, hA⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hX₀ hX
  have hVM' := IsMartingaleIntegrand.congr_integrator h𝓕 hX₀.isContinuousLocalMartingale hM hVM
  obtain ⟨-, Q', hQ', hQi, hQc⟩ := isCovariation_self_monotone h𝓕 hX.isContinuousLocalMartingale
  have hQQ' := isCovariation_unique h𝓕 hX.isContinuousLocalMartingale hX.isContinuousLocalMartingale hQ hQ'
  have hfinQ := (((isMartingaleIntegrand_iff_and_stepProcess h𝓕 hX.isContinuousLocalMartingale hQ').1 V).1 hVM').2
  have h0 : LocallyBoundedVariationOn (fun _ : ℝ≥0 ↦ (0 : ℝ)) Set.univ :=
    locallyBoundedVariationOn_of_monotone monotone_const
  obtain ⟨A', hA'ad, hA'reg, hAA'⟩ := exists_continuous_indistinguishable_of_ae h𝓕 hX.adapted_variation.stronglyAdapted
    hX.continuous_variation (p := fun x ↦ LocallyBoundedVariationOn x Set.univ) h0 hX.hasLocallyFiniteVariation
  let R : ℝ≥0 → Ω → ℝ := fun t ω ↦ pathVariation (fun s ↦ A' s ω) t
  have hQr : IsRegularClock 𝓕 Q' := ⟨hQi.adapted, hQi.mono, hQc⟩
  have hRr : IsRegularClock 𝓕 R :=
    ⟨adapted_pathVariation hA'ad.adapted fun ω ↦ (hA'reg ω).1.isRightContinuous,
      fun ω ↦ monotone_pathVariation (hA'reg ω).2, fun ω ↦ continuous_pathVariation (hA'reg ω).2 (hA'reg ω).1⟩
  have hfin : ∀ᵐ ω ∂P, ∀ T, approxError Q' R V T ω < ∞ := by
    filter_upwards [hfinQ, hVA.lt_top, hA, hAA'] with ω h1 h2 h3 h4 T
    have h5 : (fun s ↦ A₀ s ω) = fun s ↦ A' s ω := funext fun s ↦ (h3 s).trans (h4 s)
    rw [h5] at h2
    exact ENNReal.add_lt_top.2 ⟨h1 T, h2 T⟩
  obtain ⟨W, hW, hlim⟩ := exists_isElementary_of_regular h𝓕 hQr hRr hVM.isStronglyProgressive hfin
  refine ⟨W, hW, ?_⟩
  filter_upwards [hlim, hQQ', hAA'] with ω h1 h2 h3
  have hq : (fun s ↦ Q s ω) = fun s ↦ Q' s ω := funext h2
  have ha : (fun s ↦ A s ω) = fun s ↦ A' s ω := funext h3
  have key (n : ℕ) (T : ℝ≥0) : increasingIntegral (fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ 2) Q T ω +
      ∫⁻ s in Set.Ioc 0 T, ‖(W n).toProcess s ω - V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω) =
        approxError Q' R (fun s ω ↦ (W n).toProcess s ω - V s ω) T ω := by
    simp only [approxError, increasingIntegral, hq, ha]
    rfl
  simp only [key]
  refine ⟨h1.1, fun T ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge T
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1.2 N) (fun _ ↦ zero_le)
    fun n ↦ approxError_mono _ _ _ hN ω

/-- [kallenberg2021], Lemma 18.23: for a continuous semi-martingale `X = M + A`, with `Q = [M]`, and
`V` in `L(X)`, there are processes `W n` of the class `𝓔` such that, almost surely, for all `t`
together, `((W n - V)² · [M])_t + ((W n - V) · A)*_t → 0`. Moreover `∫_0^t |W n - V| |dA| → 0`. -/
theorem exists_isElementary_tendsto (h𝓕 : 𝓕.IsCompleteFor P) {X M A Q V : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) (hQ : IsCovariation 𝓕 P M M Q)
    (hV : IsSemimartingaleIntegrand 𝓕 P X V) :
    ∃ W : ℕ → StepProcess 𝓕, (∀ n, (W n).IsElementary) ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Tendsto (fun n ↦ increasingIntegral (fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ 2) Q t ω +
        runningSup (finiteVariationIntegral (fun s ω ↦ (W n).toProcess s ω - V s ω) A) t ω) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫⁻ s in Set.Ioc 0 t, ‖(W n).toProcess s ω - V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω))
        atTop (𝓝 0) := by
  obtain ⟨W, hW, hlim⟩ := exists_isElementary_tsum_lt_top h𝓕 hX hQ hV
  refine ⟨W, hW, ?_⟩
  filter_upwards [hlim, hX.continuous_variation, hX.hasLocallyFiniteVariation] with ω h1 h2 h3 t
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1.2 t) (fun _ ↦ zero_le)
      fun n ↦ add_le_add le_rfl (runningSup_finiteVariationIntegral_le h3 h2)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1.2 t) (fun _ ↦ zero_le)
      fun n ↦ le_add_self

end Approximation

end Kallenberg.Internal.StochasticCalculus
