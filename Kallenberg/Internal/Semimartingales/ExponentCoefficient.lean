/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Mathlib.Analysis.Calculus.LHopital

/-! # The coefficients of the exponential inequalities

The coefficients `z ↦ -(z + log (1 - z)) / z²` and `z ↦ (exp z - 1 - z) / z²` of the exponential
inequalities for the optional and the predictable covariation: integral formulas over `[0, 1]`,
monotonicity, and continuity, at `0` too. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Exact integral formula for `optionalExponentCoeff` on `(-∞, 1)`. -/
theorem optionalExponentCoeff_eq_integral {z : ℝ} (hz : z < 1) :
    optionalExponentCoeff z = ∫ s in (0 : ℝ)..1, s / (1 - z * s) := by
  by_cases hz0 : z = 0
  · subst z
    simp only [optionalExponentCoeff, ↓reduceIte, zero_mul, sub_zero, div_one]
    rw [integral_id]
    norm_num
  · simp only [optionalExponentCoeff, hz0, ↓reduceIte]
    have hden : ∀ s ∈ Set.Icc (0 : ℝ) 1, 1 - z * s ≠ 0 := by
      intro s hs
      have hzs : z * s < 1 := by
        by_cases hzneg : z ≤ 0
        · have hs0 : 0 ≤ s := hs.1
          nlinarith [mul_nonneg (neg_nonneg.mpr hzneg) hs0]
        · push Not at hzneg
          have hs1 : s ≤ 1 := hs.2
          nlinarith [mul_le_mul_of_nonneg_left hs1 hzneg.le]
      linarith
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => -(u / z + Real.log (1 - z * u) / z ^ 2))
          (s / (1 - z * s)) s := by
      intro s hs
      have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := by
        simpa [Set.uIcc_of_le zero_le_one] using hs
      have hds : 1 - z * s ≠ 0 := hden s hsIcc
      have ha : HasDerivAt (fun u : ℝ => u / z) (z⁻¹) s := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id' s).mul_const z⁻¹
      have hlin : HasDerivAt (fun u : ℝ => 1 - z * u) (-z) s := by
        have h := HasDerivAt.const_sub (1 : ℝ) ((hasDerivAt_id' s).const_mul z)
        simpa using h
      have hlog : HasDerivAt (fun u : ℝ => Real.log (1 - z * u)) ((-z) * (1 - z * s)⁻¹) s := by
        have h := (Real.hasDerivAt_log hds).comp s hlin
        simpa [Function.comp_def, mul_comm] using h
      have hlogdiv : HasDerivAt (fun u : ℝ => Real.log (1 - z * u) / z ^ 2)
          (((-z) * (1 - z * s)⁻¹) / z ^ 2) s := hlog.div_const (z ^ 2)
      have hsum := ha.add hlogdiv
      have hneg := hsum.neg
      convert hneg using 1
      have hds' : 1 - s * z ≠ 0 := by simpa [mul_comm] using hds
      field_simp [hz0, hds']
      ring
    have hint : IntervalIntegrable (fun s : ℝ => s / (1 - z * s)) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      have hdencont : ContinuousOn (fun s : ℝ => 1 - z * s) (Set.Icc (0 : ℝ) 1) := by fun_prop
      apply ContinuousOn.div continuousOn_id hdencont
      intro s hs
      show 1 - z * s ≠ 0
      exact hden s hs
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [h]
    simp only [mul_one, mul_zero, sub_zero, Real.log_one]
    field_simp [hz0]
    ring

/-- Integral representation of `(1 - s)` on an interval. -/
private lemma integral_one_sub_eq (a b : ℝ) :
    ∫ s in a..b, (1 - s) = (b - a) - (b ^ 2 - a ^ 2) / 2 := by
  have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b :=
    continuous_const.intervalIntegrable a b
  have h2 : IntervalIntegrable (fun s : ℝ => s) volume a b :=
    continuous_id.intervalIntegrable a b
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const, integral_id]
  ring

/-- Exact integral formula for `predictableExponentCoeff`. -/
private lemma predictableExponentCoeff_eq_integral (z : ℝ) :
    predictableExponentCoeff z = ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (z * s) := by
  by_cases hz0 : z = 0
  · subst z
    simp only [predictableExponentCoeff, ↓reduceIte, zero_mul, Real.exp_zero, mul_one]
    rw [integral_one_sub_eq]
    norm_num
  · simp only [predictableExponentCoeff, hz0, ↓reduceIte]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => (1 - u) * Real.exp (z * u) / z + Real.exp (z * u) / z ^ 2)
          ((1 - s) * Real.exp (z * s)) s := by
      intro s hs
      have h1s : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := by
        simpa using HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id' s)
      have hlin : HasDerivAt (fun u : ℝ => z * u) z s := by
        simpa using (hasDerivAt_id' s).const_mul z
      have hexp : HasDerivAt (fun u : ℝ => Real.exp (z * u)) (Real.exp (z * s) * z) s := by
        have h := (Real.hasDerivAt_exp (z * s)).comp s hlin
        simpa [Function.comp_def, mul_comm] using h
      have hprod : HasDerivAt (fun u : ℝ => (1 - u) * Real.exp (z * u))
          ((-1) * Real.exp (z * s) + (1 - s) * (Real.exp (z * s) * z)) s := h1s.mul hexp
      have hproddiv : HasDerivAt (fun u : ℝ => (1 - u) * Real.exp (z * u) / z)
          (((-1) * Real.exp (z * s) + (1 - s) * (Real.exp (z * s) * z)) / z) s :=
        hprod.div_const z
      have hexpdiv : HasDerivAt (fun u : ℝ => Real.exp (z * u) / z ^ 2)
          ((Real.exp (z * s) * z) / z ^ 2) s := hexp.div_const (z ^ 2)
      have hsum := hproddiv.add hexpdiv
      convert hsum using 1
      field_simp [hz0]
      ring
    have hint : IntervalIntegrable (fun s : ℝ => (1 - s) * Real.exp (z * s)) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [h]
    simp only [mul_one, mul_zero, sub_zero, sub_self, Real.exp_zero, mul_zero]
    field_simp [hz0]
    ring

/-- The derivative of `z ↦ -(z + log (1 - z))` on `z < 1`. -/
private lemma hasDerivAt_neg_add_log_one_sub {c : ℝ} (hc' : c < 1) :
    HasDerivAt (fun z : ℝ => -(z + Real.log (1 - z))) (c / (1 - c)) c := by
  have hc1 : 1 - c ≠ 0 := by linarith
  have h1 : HasDerivAt (fun z : ℝ => 1 - z) (-1) c := by
    have h := HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id' c)
    simpa using h
  have hlog : HasDerivAt (fun z : ℝ => Real.log (1 - z)) (-1 * (1 - c)⁻¹) c := by
    have h := (Real.hasDerivAt_log hc1).comp c h1
    simpa [Function.comp_def, mul_comm] using h
  have h2 : HasDerivAt (fun z : ℝ => z + Real.log (1 - z)) (1 + -1 * (1 - c)⁻¹) c :=
    (hasDerivAt_id' c).add hlog
  have h3 := h2.neg
  convert h3 using 1
  field_simp
  ring

/-- Right-hand limit at `0` of the formula of `optionalExponentCoeff`. -/
private lemma tendsto_neg_add_log_div_sq_zero_right :
    Tendsto (fun c : ℝ => -(c + Real.log (1 - c)) / c ^ 2) (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
  refine HasDerivAt.lhopital_zero_nhdsGT
    (f := fun c : ℝ => -(c + Real.log (1 - c)))
    (f' := fun c : ℝ => c / (1 - c))
    (g := fun c : ℝ => c ^ 2)
    (g' := fun c : ℝ => 2 * c) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one] with c _ hc1
    exact hasDerivAt_neg_add_log_one_sub hc1.2
  · filter_upwards [self_mem_nhdsWithin] with c _
    have h : HasDerivAt (fun z : ℝ => z ^ 2) (2 * c ^ (2 - 1)) c := hasDerivAt_pow 2 c
    simpa using h
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact mul_ne_zero (by norm_num) (ne_of_gt hc)
  · have hsub : ContinuousAt (fun z : ℝ => 1 - z) 0 := by fun_prop
    have hlog : ContinuousAt (fun z : ℝ => Real.log (1 - z)) 0 := by
      apply ContinuousAt.log hsub
      norm_num
    have hcont : ContinuousAt (fun z : ℝ => -(z + Real.log (1 - z))) 0 :=
      (continuousAt_id.add hlog).neg
    have h0 : (fun z : ℝ => -(z + Real.log (1 - z))) 0 = 0 := by simp
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [h0] using h
  · have hcont : ContinuousAt (fun z : ℝ => z ^ 2) 0 := by fun_prop
    have h0 : (fun z : ℝ => z ^ 2) 0 = 0 := by simp
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [h0] using h
  · have hlim : Tendsto (fun x : ℝ => 1 / (2 * (1 - x))) (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
      have hcont : ContinuousAt (fun x : ℝ => 1 / (2 * (1 - x))) 0 := by
        apply ContinuousAt.div continuousAt_const _ (by norm_num)
        fun_prop
      have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    field_simp

/-- Right-hand limit at `0` of the formula of `predictableExponentCoeff`. -/
private lemma tendsto_exp_sub_one_sub_div_sq_zero_right :
    Tendsto (fun c : ℝ => (Real.exp c - 1 - c) / c ^ 2) (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
  refine HasDerivAt.lhopital_zero_nhdsGT
    (f := fun c : ℝ => Real.exp c - 1 - c)
    (f' := fun c : ℝ => Real.exp c - 1)
    (g := fun c : ℝ => c ^ 2)
    (g' := fun c : ℝ => 2 * c) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards with c
    have h1 : HasDerivAt (fun z : ℝ => Real.exp z - 1) (Real.exp c) c := by
      simpa using (Real.hasDerivAt_exp c).sub_const 1
    convert h1.sub (hasDerivAt_id' c) using 1
  · filter_upwards [self_mem_nhdsWithin] with c _
    have h : HasDerivAt (fun z : ℝ => z ^ 2) (2 * c ^ (2 - 1)) c := hasDerivAt_pow 2 c
    simpa using h
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact mul_ne_zero (by norm_num) (ne_of_gt hc)
  · have hcont : ContinuousAt (fun z : ℝ => Real.exp z - 1 - z) 0 := by fun_prop
    have h0 : (fun z : ℝ => Real.exp z - 1 - z) 0 = 0 := by simp
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [h0] using h
  · have hcont : ContinuousAt (fun z : ℝ => z ^ 2) 0 := by fun_prop
    have h0 : (fun z : ℝ => z ^ 2) 0 = 0 := by simp
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [h0] using h
  · have hexp : Tendsto (fun x : ℝ => (Real.exp x - 1) / x) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
      have h := (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
      simpa [div_eq_mul_inv, mul_comm] using h
    have hmul : Tendsto (fun x : ℝ => (1 / 2) * ((Real.exp x - 1) / x))
        (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
      simpa using hexp.const_mul (1 / 2 : ℝ)
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    field_simp

/-- Integrability of `s ↦ s / (1 - z * s)` on `[0, 1]` for `z < 1`. -/
private lemma integrableOn_inv_one_sub_mul {z : ℝ} (hz : z < 1) :
    IntervalIntegrable (fun s : ℝ => s / (1 - z * s)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  have hdencont : ContinuousOn (fun s : ℝ => 1 - z * s) (Set.Icc (0 : ℝ) 1) := by fun_prop
  apply ContinuousOn.div continuousOn_id hdencont
  intro s hs
  have hzs : z * s < 1 := by
    by_cases hzneg : z ≤ 0
    · have hs0 : 0 ≤ s := hs.1
      nlinarith [mul_nonneg (neg_nonneg.mpr hzneg) hs0]
    · push Not at hzneg
      have hs1 : s ≤ 1 := hs.2
      nlinarith [mul_le_mul_of_nonneg_left hs1 hzneg.le]
  show 1 - z * s ≠ 0
  linarith

/-- `optionalExponentCoeff` is nondecreasing on `(-∞, 1)`. -/
theorem monotoneOn_optionalExponentCoeff :
    MonotoneOn optionalExponentCoeff (Set.Iio 1) := by
  intro x hx y hy hxy
  rw [optionalExponentCoeff_eq_integral hx, optionalExponentCoeff_eq_integral hy]
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact integrableOn_inv_one_sub_mul hx
  · exact integrableOn_inv_one_sub_mul hy
  · intro s hs
    have hy1 : y < 1 := hy
    have hys : y * s < 1 := by
      by_cases hyneg : y ≤ 0
      · have hs0 : 0 ≤ s := hs.1
        nlinarith [mul_nonneg (neg_nonneg.mpr hyneg) hs0]
      · push Not at hyneg
        have hs1 : s ≤ 1 := hs.2
        nlinarith [mul_le_mul_of_nonneg_left hs1 hyneg.le, hy1]
    have hpos : 0 < 1 - y * s := by linarith
    have hle : 1 - y * s ≤ 1 - x * s := by nlinarith [mul_le_mul_of_nonneg_right hxy hs.1]
    exact div_le_div₀ hs.1 le_rfl hpos hle

/-- Integrability of `s ↦ (1 - s) * exp (z * s)` on `[0, 1]`. -/
private lemma integrableOn_exp_mul (z : ℝ) :
    IntervalIntegrable (fun s : ℝ => (1 - s) * Real.exp (z * s)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  fun_prop

/-- `predictableExponentCoeff` is nondecreasing on `ℝ`. -/
theorem monotone_predictableExponentCoeff :
    Monotone predictableExponentCoeff := by
  intro x y hxy
  rw [predictableExponentCoeff_eq_integral, predictableExponentCoeff_eq_integral]
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact integrableOn_exp_mul x
  · exact integrableOn_exp_mul y
  · intro s hs
    have h1 : 0 ≤ 1 - s := by linarith [hs.2]
    have h2 : Real.exp (x * s) ≤ Real.exp (y * s) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy hs.1)
    exact mul_le_mul_of_nonneg_left h2 h1

/-- Continuity of `optionalExponentCoeff` on `[0, 1)`. -/
theorem continuousOn_optionalExponentCoeff :
    ContinuousOn optionalExponentCoeff (Set.Ico 0 1) := by
  intro c hc
  rcases eq_or_lt_of_le hc.1 with rfl | hpos
  · rw [ContinuousWithinAt, nhdsWithin_Ico_eq_nhdsGE hc.2]
    rw [show optionalExponentCoeff 0 = 1 / 2 by simp [optionalExponentCoeff]]
    rw [← nhdsGT_sup_nhdsWithin_singleton (0 : ℝ), tendsto_sup]
    refine ⟨?_, ?_⟩
    · refine tendsto_neg_add_log_div_sq_zero_right.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := ne_of_gt hx
      simp [optionalExponentCoeff, hx0]
    · rw [nhdsWithin_singleton]
      simpa [optionalExponentCoeff] using tendsto_pure_nhds optionalExponentCoeff 0
  · have hc1 : c < 1 := hc.2
    have hformula : ContinuousAt (fun z : ℝ => -(z + Real.log (1 - z)) / z ^ 2) c := by
      have hsub : ContinuousAt (fun z : ℝ => 1 - z) c := by fun_prop
      have hlog : ContinuousAt (fun z : ℝ => Real.log (1 - z)) c := by
        apply ContinuousAt.log hsub
        linarith
      have hnum : ContinuousAt (fun z : ℝ => -(z + Real.log (1 - z))) c :=
        (continuousAt_id.add hlog).neg
      exact hnum.div (continuousAt_id.pow 2) (pow_ne_zero 2 (ne_of_gt hpos))
    refine (hformula.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds hpos] with z hz0
    have hzpos : 0 < z := hz0
    simp [optionalExponentCoeff, ne_of_gt hzpos]

/-- Continuity of `predictableExponentCoeff` on `[0, ∞)`. -/
theorem continuousOn_predictableExponentCoeff :
    ContinuousOn predictableExponentCoeff (Set.Ici 0) := by
  intro c hc
  have hc0 : 0 ≤ c := hc
  rcases eq_or_lt_of_le hc0 with rfl | hpos
  · rw [ContinuousWithinAt]
    rw [show predictableExponentCoeff 0 = 1 / 2 by simp [predictableExponentCoeff]]
    rw [← nhdsGT_sup_nhdsWithin_singleton (0 : ℝ), tendsto_sup]
    refine ⟨?_, ?_⟩
    · refine tendsto_exp_sub_one_sub_div_sq_zero_right.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := ne_of_gt hx
      simp [predictableExponentCoeff, hx0]
    · rw [nhdsWithin_singleton]
      simpa [predictableExponentCoeff] using tendsto_pure_nhds predictableExponentCoeff 0
  · have hformula : ContinuousAt (fun z : ℝ => (Real.exp z - 1 - z) / z ^ 2) c := by
      have hnum : ContinuousAt (fun z : ℝ => Real.exp z - 1 - z) c := by fun_prop
      exact hnum.div (continuousAt_id.pow 2) (pow_ne_zero 2 (ne_of_gt hpos))
    refine (hformula.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds hpos] with z hz0
    have hzpos : 0 < z := hz0
    simp [predictableExponentCoeff, ne_of_gt hzpos]

end Kallenberg.Internal.Semimartingales
