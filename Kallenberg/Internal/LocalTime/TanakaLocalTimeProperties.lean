/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LocalTime.ProcessCompositionIntegrands
public import Kallenberg.Internal.LocalTime.LeftSignOccupationMeasure
public import Kallenberg.StochasticCalculus.Ito
public import Kallenberg.StochasticCalculus.PathsAndSteps
public import Kallenberg.StochasticCalculus.SemimartingaleIntegral
public import Kallenberg.Internal.StochasticCalculus.TimeChangeCrossing
public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationConstruction
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Kallenberg.Internal.StochasticCalculus.Paths
public import Kallenberg.Compensator.PredictableTimes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Auxiliary results: The local time is nondecreasing and carried by the level set

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.TanakaFormula`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

open Kallenberg.Internal.StochasticCalculus

/-! ### The tent approximation of the absolute value -/

/-- The continuous tent supported on `[a, a + h]` with integral `2`. -/
private noncomputable def approxTent (a h : ℝ) (x : ℝ) : ℝ :=
  (4 / h) * max 0 (1 - |(2 / h) * (x - (a + h / 2))|)

/-- The derivative of the approximation of `|x - a|`, equal to `-1` up to `a`, rising to `1` across
`[a, a + h]`, and equal to `1` from `a + h` on. -/
private noncomputable def approxSlope (a h : ℝ) (x : ℝ) : ℝ :=
  -1 + ∫ u in a..x, approxTent a h u

/-- The `C²` approximation of `|x - a|` with second derivative `approxTent a h`. -/
private noncomputable def approxAbs (a h : ℝ) (x : ℝ) : ℝ :=
  ∫ u in a..x, approxSlope a h u

/-- The tent `approxTent a h` is continuous. -/
private lemma continuous_approxTent (a h : ℝ) : Continuous (approxTent a h) := by
  unfold approxTent
  refine continuous_const.mul ?_
  refine (continuous_const.max ?_)
  refine continuous_const.sub ?_
  refine continuous_abs.comp ?_
  refine continuous_const.mul ?_
  fun_prop

/-- The tent `approxTent a h` is nonnegative when `0 < h`. -/
private lemma approxTent_nonneg {a h : ℝ} (hh : 0 < h) (x : ℝ) : 0 ≤ approxTent a h x := by
  unfold approxTent
  have h4 : 0 ≤ 4 / h := by positivity
  exact mul_nonneg h4 (le_max_left 0 _)

/-- The tent `approxTent a h` vanishes to the left of `a`. -/
private lemma approxTent_eq_zero_of_le {a h x : ℝ} (hh : 0 < h) (hx : x ≤ a) :
    approxTent a h x = 0 := by
  have hxi : 1 - |(2 / h) * (x - (a + h / 2))| ≤ 0 := by
    have h1 : (1 : ℝ) ≤ (2 / h) * (a + h / 2 - x) := by
      have hx' : 0 ≤ a - x := sub_nonneg.mpr hx
      have : a + h / 2 - x = (a - x) + h / 2 := by ring
      rw [this]
      have h2 : (2 / h) * (h / 2) = 1 := by field_simp
      have h3 : 0 ≤ (2 / h) * (a - x) := mul_nonneg (by positivity) hx'
      nlinarith
    have hxle : x - (a + h / 2) ≤ 0 := by linarith [hx]
    have habs : |(2 / h) * (x - (a + h / 2))| = (2 / h) * (a + h / 2 - x) := by
      rw [abs_of_nonpos]
      · ring
      · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    rw [habs]
    linarith
  unfold approxTent
  rw [max_eq_left hxi, mul_zero]

/-- The tent `approxTent a h` vanishes to the right of `a + h`. -/
private lemma approxTent_eq_zero_of_ge {a h x : ℝ} (hh : 0 < h) (hx : a + h ≤ x) :
    approxTent a h x = 0 := by
  have hxi : 1 - |(2 / h) * (x - (a + h / 2))| ≤ 0 := by
    have h1 : (1 : ℝ) ≤ (2 / h) * (x - (a + h / 2)) := by
      have hx' : 0 ≤ x - (a + h) := sub_nonneg.mpr hx
      have : x - (a + h / 2) = (x - (a + h)) + h / 2 := by ring
      rw [this]
      have h2 : (2 / h) * (h / 2) = 1 := by field_simp
      have h3 : 0 ≤ (2 / h) * (x - (a + h)) := mul_nonneg (by positivity) hx'
      nlinarith
    have hxle : 0 ≤ x - (a + h / 2) := by linarith [hx]
    have habs : |(2 / h) * (x - (a + h / 2))| = (2 / h) * (x - (a + h / 2)) := by
      rw [abs_of_nonneg]
      exact mul_nonneg (by positivity) hxle
    rw [habs]
    linarith
  unfold approxTent
  rw [max_eq_left hxi, mul_zero]

/-- The tent `approxTent a h` vanishes on `{x | |x - a| ≥ δ}` when `h < δ`. -/
private lemma approxTent_eq_zero_of_abs_sub_ge {a h δ x : ℝ} (hh : 0 < h) (hδ : h < δ)
    (hx : δ ≤ |x - a|) : approxTent a h x = 0 := by
  rcases le_or_gt x a with hxa | hxa
  · exact approxTent_eq_zero_of_le hh hxa
  · have hxa' : δ ≤ x - a := by
      have := abs_of_pos (sub_pos.mpr hxa)
      rwa [this] at hx
    exact approxTent_eq_zero_of_ge hh (by linarith)

/-- On `[a, a + h / 2]`, the tent is the linear function `8 (x - a) / h²`. -/
private lemma approxTent_eq_left {a h x : ℝ} (hh : 0 < h) (hxa : a ≤ x) (hx : x ≤ a + h / 2) :
    approxTent a h x = 8 * (x - a) / h ^ 2 := by
  have hxle : x - (a + h / 2) ≤ 0 := by linarith
  have habs : |(2 / h) * (x - (a + h / 2))| = (2 / h) * (a + h / 2 - x) := by
    rw [abs_of_nonpos]
    · ring
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hxle
  have h1 : 1 - (2 / h) * (a + h / 2 - x) = 2 * (x - a) / h := by
    field_simp
    ring
  unfold approxTent
  rw [habs, h1]
  have hnonneg : 0 ≤ 2 * (x - a) / h := by
    have : 0 ≤ x - a := sub_nonneg.mpr hxa
    positivity
  rw [max_eq_right hnonneg]
  field_simp
  ring

/-- On `[a + h / 2, a + h]`, the tent is the linear function `8 (a + h - x) / h²`. -/
private lemma approxTent_eq_right {a h x : ℝ} (hh : 0 < h) (hxa : a + h / 2 ≤ x)
    (hx : x ≤ a + h) :
    approxTent a h x = 8 * (a + h - x) / h ^ 2 := by
  have hxge : 0 ≤ x - (a + h / 2) := by linarith
  have habs : |(2 / h) * (x - (a + h / 2))| = (2 / h) * (x - (a + h / 2)) := by
    rw [abs_of_nonneg]
    exact mul_nonneg (by positivity) hxge
  have h1 : 1 - (2 / h) * (x - (a + h / 2)) = 2 * (a + h - x) / h := by
    field_simp
    ring
  unfold approxTent
  rw [habs, h1]
  have hnonneg : 0 ≤ 2 * (a + h - x) / h := by
    have : 0 ≤ a + h - x := sub_nonneg.mpr hx
    positivity
  rw [max_eq_right hnonneg]
  field_simp
  ring

/-- The integral of the tent over its support is `2`. -/
private lemma integral_approxTent {a h : ℝ} (hh : 0 < h) :
    ∫ x in a..(a + h), approxTent a h x = 2 := by
  have hmid : a ≤ a + h / 2 := by linarith
  have hmid2 : a + h / 2 ≤ a + h := by linarith
  have hcont : Continuous (approxTent a h) := continuous_approxTent a h
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (f := approxTent a h) (hcont.intervalIntegrable a (a + h / 2))
    (hcont.intervalIntegrable (a + h / 2) (a + h))
  rw [← hadj]
  have hleft : ∫ x in a..(a + h / 2), approxTent a h x = 1 := by
    have hderiv : ∀ x ∈ Set.uIcc a (a + h / 2),
        HasDerivAt (fun y : ℝ ↦ 4 * (y - a) ^ 2 / h ^ 2) (approxTent a h x) x := by
      intro x hx
      rw [Set.uIcc_of_le hmid] at hx
      have hxa : a ≤ x := hx.1
      have hxmid : x ≤ a + h / 2 := hx.2
      have hfun : (fun y : ℝ ↦ 4 * (y - a) ^ 2 / h ^ 2) =
          fun y ↦ (4 / h ^ 2) * (y - a) ^ 2 := by
        funext y; ring
      rw [hfun]
      have hd : HasDerivAt (fun y : ℝ ↦ (4 / h ^ 2) * (y - a) ^ 2)
          ((4 / h ^ 2) * (2 * (x - a))) x := by
        have h0 : HasDerivAt (fun y : ℝ ↦ y - a) 1 x := (hasDerivAt_id x).sub_const a
        have hpow := h0.pow 2
        have h1 : HasDerivAt (fun y : ℝ ↦ (y - a) ^ 2) (2 * (x - a)) x := by
          convert hpow using 1
          ring
        exact h1.const_mul (4 / h ^ 2)
      convert hd using 1
      rw [approxTent_eq_left hh hxa hxmid]
      field_simp
      ring
    have hint := hcont.intervalIntegrable (μ := volume) a (a + h / 2)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [hFTC]
    have h1 : a + h / 2 - a = h / 2 := by ring
    have h0 : a - a = 0 := sub_self a
    rw [h1, h0]
    have hhne : h ≠ 0 := ne_of_gt hh
    field_simp
    ring
  have hright : ∫ x in (a + h / 2)..(a + h), approxTent a h x = 1 := by
    have hderiv : ∀ x ∈ Set.uIcc (a + h / 2) (a + h),
        HasDerivAt (fun y : ℝ ↦ -(4 * (a + h - y) ^ 2 / h ^ 2)) (approxTent a h x) x := by
      intro x hx
      rw [Set.uIcc_of_le hmid2] at hx
      have hxmid : a + h / 2 ≤ x := hx.1
      have hxah : x ≤ a + h := hx.2
      have hfun : (fun y : ℝ ↦ -(4 * (a + h - y) ^ 2 / h ^ 2)) =
          fun y ↦ -(4 / h ^ 2) * (a + h - y) ^ 2 := by
        funext y; ring
      rw [hfun]
      have hinner : HasDerivAt (fun y : ℝ ↦ a + h - y) (-1) x :=
        (hasDerivAt_id x).const_sub (a + h)
      have hpow := hinner.pow 2
      have h1 : HasDerivAt (fun y : ℝ ↦ (a + h - y) ^ 2) (2 * (a + h - x) * (-1)) x := by
        convert hpow using 1
        ring
      have h2 : HasDerivAt (fun y : ℝ ↦ -(4 / h ^ 2) * (a + h - y) ^ 2)
          (-(4 / h ^ 2) * (2 * (a + h - x) * (-1))) x := h1.const_mul (-(4 / h ^ 2))
      convert h2 using 1
      rw [approxTent_eq_right hh hxmid hxah]
      field_simp
      ring
    have hint := hcont.intervalIntegrable (μ := volume) (a + h / 2) (a + h)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [hFTC]
    have h1 : a + h - (a + h) = 0 := by ring
    have h2 : a + h - (a + h / 2) = h / 2 := by ring
    rw [h1, h2]
    have hhne : h ≠ 0 := ne_of_gt hh
    field_simp
    ring
  rw [hleft, hright]
  norm_num

/-- The integral of the tent from `a` to `x ≤ a` is zero. -/
private lemma integral_approxTent_of_le {a h x : ℝ} (hh : 0 < h) (hx : x ≤ a) :
    ∫ u in a..x, approxTent a h u = 0 := by
  rw [intervalIntegral.integral_symm]
  have hzero : ∫ u in x..a, approxTent a h u = 0 := by
    have hcongr : ∫ u in x..a, approxTent a h u = ∫ u in x..a, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hx] at hu
      exact approxTent_eq_zero_of_le hh hu.2
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hzero, neg_zero]

/-- The integral of the tent from `a` to `x ≥ a + h` is its total mass `2`. -/
private lemma integral_approxTent_of_ge {a h x : ℝ} (hh : 0 < h) (hx : a + h ≤ x) :
    ∫ u in a..x, approxTent a h u = 2 := by
  have hcont := continuous_approxTent a h
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (f := approxTent a h) (hcont.intervalIntegrable (μ := volume) a (a + h))
    (hcont.intervalIntegrable (μ := volume) (a + h) x)
  rw [← hadj, integral_approxTent hh]
  have hzero : ∫ u in (a + h)..x, approxTent a h u = 0 := by
    have hcongr : ∫ u in (a + h)..x, approxTent a h u = ∫ u in (a + h)..x, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hx] at hu
      exact approxTent_eq_zero_of_ge hh hu.1
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hzero, add_zero]

/-- The integral of the tent from `a` to `x` lies in `[0, 2]`. -/
private lemma integral_approxTent_mem_Icc {a h : ℝ} (hh : 0 < h) (x : ℝ) :
    0 ≤ ∫ u in a..x, approxTent a h u ∧ ∫ u in a..x, approxTent a h u ≤ 2 := by
  rcases le_or_gt x a with hxa | hxa
  · rw [integral_approxTent_of_le hh hxa]
    norm_num
  · have hxa' : a ≤ x := le_of_lt hxa
    let y : ℝ := min x (a + h)
    have hay : a ≤ y := le_min hxa' (by linarith)
    have hyah : y ≤ a + h := min_le_right _ _
    have hEqInt : ∫ u in a..x, approxTent a h u = ∫ u in a..y, approxTent a h u := by
      rcases le_total x (a + h) with hxle | hxge
      · have hyx : y = x := min_eq_left hxle
        rw [hyx]
      · have hy : y = a + h := min_eq_right hxge
        rw [hy]
        have hcont := continuous_approxTent a h
        have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (f := approxTent a h) (hcont.intervalIntegrable (μ := volume) a (a + h))
          (hcont.intervalIntegrable (μ := volume) (a + h) x)
        rw [← hadj]
        have hzero : ∫ u in (a + h)..x, approxTent a h u = 0 := by
          have hcongr : ∫ u in (a + h)..x, approxTent a h u = ∫ u in (a + h)..x, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro u hu
            rw [Set.uIcc_of_le hxge] at hu
            exact approxTent_eq_zero_of_ge hh hu.1
          rw [hcongr, intervalIntegral.integral_zero]
        rw [hzero, add_zero]
    rw [hEqInt]
    constructor
    · exact intervalIntegral.integral_nonneg hay (fun u _ => approxTent_nonneg hh u)
    · have hfi : IntervalIntegrable (approxTent a h) volume a (a + h) :=
        (continuous_approxTent a h).intervalIntegrable (μ := volume) a (a + h)
      have hle : ∫ u in a..y, approxTent a h u ≤ ∫ u in a..(a + h), approxTent a h u :=
        intervalIntegral.integral_mono_interval (μ := volume) (f := approxTent a h)
          (c := a) (d := a + h) (a := a) (b := y) le_rfl hay hyah
          (Eventually.of_forall fun u => approxTent_nonneg hh u) hfi
      rwa [integral_approxTent hh] at hle

/-- The approximation slope is `-1` on `(-∞, a]`. -/
private lemma approxSlope_eq_neg_one_of_le {a h x : ℝ} (hh : 0 < h) (hx : x ≤ a) :
    approxSlope a h x = -1 := by
  unfold approxSlope
  rw [integral_approxTent_of_le hh hx]
  ring

/-- The approximation slope is `1` on `[a + h, ∞)`. -/
private lemma approxSlope_eq_one_of_ge {a h x : ℝ} (hh : 0 < h) (hx : a + h ≤ x) :
    approxSlope a h x = 1 := by
  unfold approxSlope
  rw [integral_approxTent_of_ge hh hx]
  norm_num

/-- The approximation slope is continuous. -/
private lemma continuous_approxSlope (a h : ℝ) : Continuous (approxSlope a h) := by
  unfold approxSlope
  have hdiff : Differentiable ℝ (fun x : ℝ ↦ ∫ u in a..x, approxTent a h u) :=
    intervalIntegral.differentiable_integral_of_continuous (continuous_approxTent a h)
  exact continuous_const.add hdiff.continuous

/-- The approximation slope is differentiable. -/
private lemma differentiable_approxSlope (a h : ℝ) : Differentiable ℝ (approxSlope a h) := by
  unfold approxSlope
  have hdiff : Differentiable ℝ (fun x : ℝ ↦ ∫ u in a..x, approxTent a h u) :=
    intervalIntegral.differentiable_integral_of_continuous (continuous_approxTent a h)
  exact (differentiable_const (-1 : ℝ)).add hdiff

/-- The derivative of the approximation slope is the tent. -/
private lemma deriv_approxSlope (a h x : ℝ) :
    deriv (approxSlope a h) x = approxTent a h x := by
  unfold approxSlope
  rw [deriv_const_add]
  exact Continuous.deriv_integral (approxTent a h) (continuous_approxTent a h) a x

/-- The approximation slope is bounded by `1` in absolute value. -/
private lemma abs_approxSlope_le_one {a h : ℝ} (hh : 0 < h) (x : ℝ) :
    |approxSlope a h x| ≤ 1 := by
  have hmem := integral_approxTent_mem_Icc (a := a) hh x
  unfold approxSlope
  rw [abs_le]
  constructor <;> linarith [hmem.1, hmem.2]

/-- The approximation of the absolute value is differentiable. -/
private lemma differentiable_approxAbs (a h : ℝ) : Differentiable ℝ (approxAbs a h) := by
  unfold approxAbs
  exact intervalIntegral.differentiable_integral_of_continuous (continuous_approxSlope a h)

/-- The derivative of the approximation of `|x - a|` is the approximation slope. -/
private lemma deriv_approxAbs (a h x : ℝ) :
    deriv (approxAbs a h) x = approxSlope a h x := by
  unfold approxAbs
  exact Continuous.deriv_integral (approxSlope a h) (continuous_approxSlope a h) a x

/-- The second derivative of the approximation of `|x - a|` is the tent. -/
private lemma deriv_deriv_approxAbs (a h x : ℝ) :
    deriv (deriv (approxAbs a h)) x = approxTent a h x := by
  have hderiv : deriv (approxAbs a h) = approxSlope a h := funext (deriv_approxAbs a h)
  rw [hderiv]
  exact deriv_approxSlope a h x

/-- The approximation of `|x - a|` is of class `C²`. -/
private lemma contDiff_approxAbs (a h : ℝ) : ContDiff ℝ 2 (approxAbs a h) := by
  have h1 : ContDiff ℝ 1 (approxSlope a h) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨differentiable_approxSlope a h, ?_⟩
    have hderiv : deriv (approxSlope a h) = approxTent a h := funext (deriv_approxSlope a h)
    rw [hderiv]
    exact continuous_approxTent a h
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) (approxAbs a h) := by
    rw [contDiff_succ_iff_deriv]
    refine ⟨differentiable_approxAbs a h, ?_, ?_⟩
    · intro hω
      simp at hω
    · have hderiv : deriv (approxAbs a h) = approxSlope a h := funext (deriv_approxAbs a h)
      rw [hderiv]
      exact h1
  convert h2 using 1
  norm_num

/-- The approximation of `|x - a|` stays within `2 h` of `|x - a|`. -/
private lemma abs_approxAbs_sub_abs_le {a h : ℝ} (hh : 0 < h) (x : ℝ) :
    abs (approxAbs a h x - |x - a|) ≤ 2 * h := by
  rcases le_or_gt x a with hxa | hxa
  · have hEq : approxAbs a h x = a - x := by
      unfold approxAbs
      have hcongr : ∫ u in a..x, approxSlope a h u = ∫ u in a..x, (-1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_ge hxa] at hu
        exact approxSlope_eq_neg_one_of_le hh hu.2
      rw [hcongr, intervalIntegral.integral_const]
      ring
    have hxabs : |x - a| = a - x := by rw [abs_of_nonpos (sub_nonpos.mpr hxa)]; ring
    rw [hEq, hxabs, sub_self, abs_zero]
    have hnonneg : 0 ≤ h := le_of_lt hh
    linarith
  · have hxa' : a ≤ x := le_of_lt hxa
    have hsub : approxAbs a h x - (x - a) = ∫ u in a..x, (approxSlope a h u - 1) := by
      unfold approxAbs
      have hint1 : IntervalIntegrable (approxSlope a h) volume a x :=
        (continuous_approxSlope a h).intervalIntegrable (μ := volume) a x
      have hint2 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a x :=
        (continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).intervalIntegrable (μ := volume) a x
      rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const]
      ring
    have hxabs : |x - a| = x - a := abs_of_nonneg (sub_nonneg.mpr hxa')
    have hbound : abs (approxAbs a h x - |x - a|) = |∫ u in a..x, (approxSlope a h u - 1)| := by
      rw [hxabs]
      have : approxAbs a h x - (x - a) = ∫ u in a..x, (approxSlope a h u - 1) := hsub
      rw [this]
    rw [hbound]
    have hzero_ge : ∀ u, a + h ≤ u → approxSlope a h u - 1 = 0 := by
      intro u hu
      rw [approxSlope_eq_one_of_ge hh hu]
      ring
    let y : ℝ := min x (a + h)
    have hay : a ≤ y := le_min hxa' (by linarith)
    have hEqInt : ∫ u in a..x, (approxSlope a h u - 1) =
        ∫ u in a..y, (approxSlope a h u - 1) := by
      rcases le_total x (a + h) with hxle | hxge
      · have hyx : y = x := min_eq_left hxle
        rw [hyx]
      · have hy : y = a + h := min_eq_right hxge
        rw [hy]
        have hcont1 : Continuous fun u : ℝ ↦ approxSlope a h u - 1 :=
          (continuous_approxSlope a h).sub continuous_const
        have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (f := fun u : ℝ ↦ approxSlope a h u - 1)
          (hcont1.intervalIntegrable (μ := volume) a (a + h))
          (hcont1.intervalIntegrable (μ := volume) (a + h) x)
        rw [← hadj]
        have hzero : ∫ u in (a + h)..x, (approxSlope a h u - 1) = 0 := by
          have hcongr : ∫ u in (a + h)..x, (approxSlope a h u - 1) =
              ∫ u in (a + h)..x, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro u hu
            rw [Set.uIcc_of_le hxge] at hu
            exact hzero_ge u hu.1
          rw [hcongr, intervalIntegral.integral_zero]
        rw [hzero, add_zero]
    rw [hEqInt]
    have hint_abs : IntervalIntegrable (fun u : ℝ ↦ |approxSlope a h u - 1|) volume a y :=
      (continuous_abs.comp ((continuous_approxSlope a h).sub continuous_const)).intervalIntegrable
        (μ := volume) a y
    have hint_two : IntervalIntegrable (fun _ : ℝ ↦ (2 : ℝ)) volume a y :=
      continuous_const.intervalIntegrable (μ := volume) a y
    have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun u : ℝ ↦ approxSlope a h u - 1) hay
    have hle2 : ∀ u ∈ Set.Icc a y, |approxSlope a h u - 1| ≤ 2 := by
      intro u _
      have hu := abs_approxSlope_le_one (a := a) hh u
      rw [abs_le] at hu ⊢
      constructor <;> linarith [hu.1, hu.2]
    have hInt2 : ∫ u in a..y, |approxSlope a h u - 1| ≤ ∫ u in a..y, (2 : ℝ) :=
      intervalIntegral.integral_mono_on (μ := volume) hay hint_abs hint_two hle2
    have hconst : ∫ u in a..y, (2 : ℝ) = 2 * (y - a) := by
      rw [intervalIntegral.integral_const]
      ring
    have hya : y - a ≤ h := by
      have := min_le_right x (a + h)
      dsimp [y]
      linarith
    calc |∫ u in a..y, (approxSlope a h u - 1)|
        ≤ ∫ u in a..y, |approxSlope a h u - 1| := habs
      _ ≤ ∫ u in a..y, (2 : ℝ) := hInt2
      _ = 2 * (y - a) := hconst
      _ ≤ 2 * h := by nlinarith

/-- Pointwise convergence of the approximation slope to the left-continuous sign. -/
private lemma approxSlope_tendsto_leftSign (a x : ℝ) :
    Tendsto (fun n : ℕ ↦ approxSlope a (1 / ((n : ℝ) + 1)) x) atTop
      (𝓝 (Real.leftSign (x - a))) := by
  rcases le_or_gt x a with hxa | hxa
  · have hleft : Real.leftSign (x - a) = -1 := by
      unfold Real.leftSign
      split_ifs with h
      · linarith
      · rfl
    rw [hleft]
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards with n
    have hh : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    exact (approxSlope_eq_neg_one_of_le hh hxa).symm
  · have hright : Real.leftSign (x - a) = 1 := by
      unfold Real.leftSign
      split_ifs with h
      · rfl
      · linarith
    rw [hright]
    have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hev : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ x - a :=
      hlim.eventually (Iic_mem_nhds (by linarith))
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hev] with n hn
    have hh : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have hn' : a + 1 / ((n : ℝ) + 1) ≤ x := by
      calc a + 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) + a := by ring
        _ ≤ (x - a) + a := by linarith [hn]
        _ = x := by ring
    exact (approxSlope_eq_one_of_ge hh hn').symm

/-! ### Integrals against the path measure of a monotone continuous path -/

/-- A continuous function is integrable on `(0, t]` against the path measure of a monotone
continuous path. -/
private lemma integrableOn_pathMeasure_of_continuous {x f : ℝ≥0 → ℝ} (hx_mono : Monotone x)
    (hx_cont : Continuous x) (hf : Continuous f) (t : ℝ≥0) :
    IntegrableOn f (Set.Ioc 0 t) (pathMeasure x) := by
  have hfin : pathMeasure x (Set.Ioc 0 t) < ∞ :=
    pathMeasure_lt_top hx_mono hx_cont.isRightContinuous t
  obtain ⟨C, hC⟩ := exists_abs_le_of_continuous hf t
  refine IntegrableOn.of_bound hfin ?_ C ?_
  · exact hf.aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs]
    exact hC s hs.2

/-- If a function vanishes on `(p, q]`, its integral over `(0, q]` equals its integral over
`(0, p]`. -/
private lemma setIntegral_Ioc_eq_Ioc_of_eq_zero {μ : Measure ℝ≥0} {g : ℝ≥0 → ℝ} {p q : ℝ≥0}
    (hpq : p ≤ q) (hint : IntegrableOn g (Set.Ioc 0 q) μ)
    (hzero : ∀ s ∈ Set.Ioc p q, g s = 0) :
    ∫ s in Set.Ioc 0 q, g s ∂μ = ∫ s in Set.Ioc 0 p, g s ∂μ := by
  have hunion : Set.Ioc 0 q = Set.Ioc 0 p ∪ Set.Ioc p q := by
    ext x
    constructor
    · rintro ⟨h0, hq⟩
      by_cases hxp : x ≤ p
      · exact Or.inl ⟨h0, hxp⟩
      · exact Or.inr ⟨lt_of_not_ge hxp, hq⟩
    · rintro (⟨h0, hp⟩ | ⟨hp, hq⟩)
      · exact ⟨h0, hp.trans hpq⟩
      · exact ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ p) hp, hq⟩
  have hdisj : Disjoint (Set.Ioc 0 p) (Set.Ioc p q) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact (not_le_of_gt hx2.1) hx1.2
  have hint1 : IntegrableOn g (Set.Ioc 0 p) μ :=
    hint.mono_set fun x hx => ⟨hx.1, hx.2.trans hpq⟩
  have hint2 : IntegrableOn g (Set.Ioc p q) μ :=
    hint.mono_set fun x hx => ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ p) hx.1, hx.2⟩
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
  have hz : ∫ s in Set.Ioc p q, g s ∂μ = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun s hs => hzero s hs)]
    simp
  rw [hz, add_zero]

/-- The quadratic variation of a continuous semi-martingale has almost surely nondecreasing and
continuous paths. -/
theorem ae_monotone_continuous_of_isSemimartingaleCovariation_self {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ}
    (hQ : IsSemimartingaleCovariation 𝓕 P X X Q) :
    ∀ᵐ ω ∂P, Monotone (fun t ↦ Q t ω) ∧ Continuous fun t ↦ Q t ω := by
  have hQ' := hQ
  obtain ⟨M, A, -, -, hX, -, -⟩ := hQ'
  have hM := (isSemimartingaleCovariation_iff h𝓕 hX hX Q).1 hQ
  exact ((isCovariation_self_monotone h𝓕 hX.isContinuousLocalMartingale).1 Q hM).and hM.continuous

/-- If the running suprema of `Z n` on `[0, T]` tend to `0`, then `Z n u` tends to `0` for every
`u ≤ T`. -/
theorem tendsto_zero_of_tendsto_runningSup {Ω : Type*} {Z : ℕ → ℝ≥0 → Ω → ℝ} {T u : ℝ≥0} {ω : Ω}
    (h : Tendsto (fun n ↦ runningSup (Z n) T ω) atTop (𝓝 0)) (hu : u ≤ T) : Tendsto (fun n ↦ Z n u ω) atTop (𝓝 0) :=
  tendsto_zero_iff_enorm_tendsto_zero.2 <| tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun n ↦ le_iSup₂_of_le (f := fun (s : ℝ≥0) (_ : s ≤ T) ↦ ‖Z n s ω‖ₑ) u hu le_rfl

/-- Given `t > 0` and `δ > 0`, there is a nonnegative rational `p < t` with `|p - t| < δ`. -/
private lemma exists_ratNNReal_lt_and_near {t : ℝ≥0} {δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) :
    ∃ p : ℚ≥0, (p : ℝ≥0) < t ∧ |(p : ℝ) - (t : ℝ)| < δ := by
  have hmax : max (0 : ℝ) ((t : ℝ) - δ / 2) < (t : ℝ) := by
    refine max_lt ?_ (by linarith)
    exact_mod_cast ht
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hmax
  have hrpos_real : (0 : ℝ) < (r : ℝ) :=
    lt_of_le_of_lt (le_max_left (0 : ℝ) ((t : ℝ) - δ / 2)) hr1
  have hrpos : 0 < r := by exact_mod_cast hrpos_real
  let p : ℚ≥0 := ⟨r, le_of_lt hrpos⟩
  refine ⟨p, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe]
    have hcoe : ((p : ℝ≥0) : ℝ) = (r : ℝ) := by norm_cast
    rw [hcoe]
    exact hr2
  · rw [abs_lt]
    have hcoe : (p : ℝ) = (r : ℝ) := by norm_cast
    rw [hcoe]
    have h1 : (t : ℝ) - δ / 2 < (r : ℝ) := lt_of_le_of_lt (le_max_right _ _) hr1
    constructor <;> linarith

/-- Given `t` and `δ > 0`, there is a nonnegative rational `q > t` with `|q - t| < δ`. -/
private lemma exists_ratNNReal_gt_and_near {t : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℚ≥0, t < (q : ℝ≥0) ∧ |(q : ℝ) - (t : ℝ)| < δ := by
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + δ / 2 by linarith)
  have hrnonneg_real : (0 : ℝ) ≤ (r : ℝ) :=
    le_of_lt (lt_of_le_of_lt (NNReal.coe_nonneg t) hr1)
  have hrnonneg : 0 ≤ r := by exact_mod_cast hrnonneg_real
  let q : ℚ≥0 := ⟨r, hrnonneg⟩
  refine ⟨q, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe]
    have hcoe : ((q : ℝ≥0) : ℝ) = (r : ℝ) := by norm_cast
    rw [hcoe]
    exact hr1
  · rw [abs_lt]
    have hcoe : (q : ℝ) = (r : ℝ) := by norm_cast
    rw [hcoe]
    constructor <;> linarith

/-- If a continuous path is not at `a` at a time `t > 0`, then `t` lies in a rational interval
`(p, q]` on which the path stays at a positive distance from `a`. -/
private lemma exists_rat_Ioc_subset_of_ne {g : ℝ≥0 → ℝ} (hg : Continuous g) {a : ℝ} {t : ℝ≥0}
    (ht : 0 < t) (hne : g t ≠ a) :
    ∃ p q : ℚ≥0, (p : ℝ≥0) < t ∧ t < (q : ℝ≥0) ∧
      ∃ δ > 0, ∀ s ∈ Set.Icc (p : ℝ≥0) (q : ℝ≥0), δ ≤ |g s - a| := by
  let ε : ℝ := |g t - a| / 2
  have hgt_pos : 0 < |g t - a| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hcont : ContinuousAt (fun s : ℝ≥0 ↦ |g s - a|) t :=
    (hg.sub continuous_const).abs.continuousAt
  have hev : ∀ᶠ s in 𝓝 t, ε < |g s - a| :=
    hcont.eventually (Ioi_mem_nhds (by dsimp [ε]; linarith))
  obtain ⟨δ0, hδ0pos, hδ0⟩ := Metric.mem_nhds_iff.1 hev
  obtain ⟨p, hpt, hpnear⟩ := exists_ratNNReal_lt_and_near ht hδ0pos
  obtain ⟨q, htq, hqnear⟩ := exists_ratNNReal_gt_and_near (t := t) hδ0pos
  refine ⟨p, q, hpt, htq, ε, hε, ?_⟩
  intro s hs
  have hsp : (p : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.1
  have hsq : (s : ℝ) ≤ (q : ℝ) := by exact_mod_cast hs.2
  have htp : (p : ℝ) < (t : ℝ) := by exact_mod_cast hpt
  have htq' : (t : ℝ) < (q : ℝ) := by exact_mod_cast htq
  have hdist_s : dist s t < δ0 := by
    rw [NNReal.dist_eq]
    rcases le_total (s : ℝ) (t : ℝ) with hst | hts
    · rw [abs_of_nonpos (sub_nonpos.mpr hst)]
      have hnearp : |((p : ℝ) - (t : ℝ))| < δ0 := hpnear
      rw [abs_of_nonpos (sub_nonpos.mpr htp.le)] at hnearp
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
      have hnearq : |((q : ℝ) - (t : ℝ))| < δ0 := hqnear
      rw [abs_of_nonneg (sub_nonneg.mpr htq'.le)] at hnearq
      linarith
  have hs_mem : s ∈ Metric.ball t δ0 := by
    rw [Metric.mem_ball]
    exact hdist_s
  exact le_of_lt (hδ0 hs_mem)

section Stochastic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 29.1 (i): almost surely, the local time at `a` is nondecreasing,
continuous, and carried by the set `{t ≥ 0 ; X_t = a}`: its measure gives no mass to the complement.
The book takes `a = 0`. -/
theorem ae_monotone_continuous_pathMeasure_eq_zero_of_isSemimartingaleLocalTime (h𝓕 : 𝓕.IsCompleteFor P)
    {X L : ℝ≥0 → Ω → ℝ} {a : ℝ}
    (hL : IsSemimartingaleLocalTime 𝓕 P X a L) :
    ∀ᵐ ω ∂P, Monotone (fun t ↦ L t ω) ∧ Continuous (fun t ↦ L t ω) ∧
      pathMeasure (fun t ↦ L t ω) {t | X t ω = a}ᶜ = 0 := by
  classical
  have hL_keep : IsSemimartingaleLocalTime 𝓕 P X a L := hL
  obtain ⟨I, hI, hLind⟩ := hL
  have hXsm : IsContinuousSemimartingale 𝓕 P X :=
    (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hI).1
  obtain ⟨X', hX'strong, hX'cont, hXX'⟩ :=
    exists_continuous_indistinguishable h𝓕 (IsContinuousSemimartingale.adapted hXsm).stronglyAdapted
      (IsContinuousSemimartingale.continuous hXsm)
  have hI0 : IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ Real.leftSign (X' t ω - a)) I := by
    refine IsSemimartingaleIntegral.congr_integrand_ae_all hI ?_
    filter_upwards [hXX'] with ω hω s
    rw [hω s]
  have hI' : IsSemimartingaleIntegral 𝓕 P X' (fun t ω ↦ Real.leftSign (X' t ω - a)) I :=
    IsSemimartingaleIntegral.congr h𝓕 hI0 hXX' (Indistinguishable.refl P I)
  have hLind' : Indistinguishable P L fun t ω ↦ |X' t ω - a| - |X' 0 ω - a| - I t ω := by
    filter_upwards [hLind, hXX'] with ω hLω hXω t
    rw [hLω t, hXω t, hXω 0]
  have hL' : IsSemimartingaleLocalTime 𝓕 P X' a L := ⟨I, hI', hLind'⟩
  have hX'sm : IsContinuousSemimartingale 𝓕 P X' :=
    (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hI').1
  obtain ⟨⟨Q, hQ⟩, -⟩ := exists_isSemimartingaleCovariation_and_unique h𝓕 hX'sm hX'sm
  have hQmc : ∀ᵐ ω ∂P, Monotone (fun t ↦ Q t ω) ∧ Continuous (fun t ↦ Q t ω) :=
    ae_monotone_continuous_of_isSemimartingaleCovariation_self h𝓕 hQ
  let hN : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hNpos : ∀ n, 0 < hN n := fun n ↦ by dsimp [hN]; positivity
  have hNtendsto : Tendsto hN atTop (𝓝 0) := by
    dsimp [hN]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let f : ℕ → ℝ → ℝ := fun n ↦ approxAbs a (hN n)
  have hf_contDiff (n : ℕ) : ContDiff ℝ 2 (f n) := contDiff_approxAbs a (hN n)
  have hderiv_meas (n : ℕ) : Measurable (deriv (f n)) := by
    have hderiv : deriv (f n) = approxSlope a (hN n) := funext (deriv_approxAbs a (hN n))
    rw [hderiv]
    exact (continuous_approxSlope a (hN n)).measurable
  have hderiv_bdd (n : ℕ) : ∀ r : ℝ, ∃ C : ℝ, ∀ x, |x| ≤ r → |deriv (f n) x| ≤ C := by
    intro r
    refine ⟨1, fun x _ => ?_⟩
    have hderiv : deriv (f n) x = approxSlope a (hN n) x := deriv_approxAbs a (hN n) x
    rw [hderiv]
    exact abs_approxSlope_le_one (a := a) (hNpos n) x
  choose I_n hI_n using fun n ↦
    exists_isSemimartingaleIntegral_comp h𝓕 hX'sm (hderiv_meas n) (hderiv_bdd n)
  let ψ : ℕ → ℝ → ℝ := fun n ↦ approxTent a (hN n)
  have hIto' (n : ℕ) : Indistinguishable P (fun t ω ↦ f n (X' t ω))
      (fun t ω ↦ f n (X' 0 ω) + I_n n t ω + (1 / 2) * finiteVariationIntegral
        (fun s ω ↦ ψ n (X' s ω)) Q t ω) := by
    have hIto := ito_formula_real h𝓕 (hf_contDiff n) (hI_n n) hQ
    have hψ : (fun s ω ↦ deriv (deriv (f n)) (X' s ω)) =
        fun s ω ↦ ψ n (X' s ω) := by
      funext s ω
      dsimp [ψ]
      exact deriv_deriv_approxAbs a (hN n) (X' s ω)
    simpa [hψ] using hIto
  let Y : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ f n (X' t ω) - f n (X' 0 ω) - I_n n t ω
  have hY_ind (n : ℕ) : Indistinguishable P (Y n)
      (fun t ω ↦ (1 / 2) * finiteVariationIntegral (fun s ω ↦ ψ n (X' s ω)) Q t ω) := by
    filter_upwards [hIto' n] with ω hω t
    dsimp [Y]
    linarith [hω t]
  have hY_mono_ae : ∀ᵐ ω ∂P, ∀ n, Monotone fun t ↦ Y n t ω := by
    filter_upwards [hQmc, ae_all_iff.2 hY_ind] with ω hQω hYω n
    intro s t hst
    let μ : Measure ℝ≥0 := pathMeasure (fun r ↦ Q r ω)
    have hspec := Kallenberg.Internal.StochasticCalculus.pathIntegral_spec
      (locallyBoundedVariationOn_of_monotone hQω.1) hQω.2.isRightContinuous
    have hInt (u : ℝ≥0) :
        Y n u ω = (1 / 2) * ∫ x in Set.Ioc 0 u, ψ n (X' x ω) ∂ μ := by
      have hEq := hYω n u
      have hpath := (hspec.2.2.2 hQω.1).2 (fun x : ℝ≥0 ↦ ψ n (X' x ω)) u
      dsimp [finiteVariationIntegral] at hEq
      rw [hEq, hpath]
    change Y n s ω ≤ Y n t ω
    rw [hInt s, hInt t]
    have hcont_g : Continuous fun x : ℝ≥0 ↦ ψ n (X' x ω) :=
      (continuous_approxTent a (hN n)).comp (hX'cont ω)
    have hint : IntegrableOn (fun x : ℝ≥0 ↦ ψ n (X' x ω)) (Set.Ioc 0 t) μ :=
      integrableOn_pathMeasure_of_continuous hQω.1 hQω.2 hcont_g t
    have hmonoInt : ∫ x in Set.Ioc 0 s, ψ n (X' x ω) ∂ μ ≤
        ∫ x in Set.Ioc 0 t, ψ n (X' x ω) ∂ μ :=
      setIntegral_mono_set hint (ae_of_all _ fun x ↦ approxTent_nonneg (hNpos n) (X' x ω)) (Set.Ioc_subset_Ioc_right hst).eventuallyLE
    nlinarith
  have hU : IsSemimartingaleIntegrand 𝓕 P X' (fun _ _ ↦ 1) := by
    refine isSemimartingaleIntegrand_of_bounded h𝓕 hX'sm (isStronglyProgressive_const 𝓕 (1 : ℝ)) ?_
    filter_upwards with ω t
    exact ⟨1, fun s _ => by norm_num⟩
  have hV : IsStronglyProgressive 𝓕 (fun t ω ↦ Real.leftSign (X' t ω - a)) := by
    refine isStronglyProgressive_comp_of_continuous (h := fun x : ℝ ↦ Real.leftSign (x - a))
      hX'strong hX'cont ?_
    exact measurable_real_leftSign.comp (measurable_id.sub_const a)
  have hW (n : ℕ) : IsStronglyProgressive 𝓕 (fun t ω ↦ deriv (f n) (X' t ω)) :=
    isStronglyProgressive_comp_of_continuous hX'strong hX'cont (hderiv_meas n)
  have hlim : ∀ᵐ ω ∂P, ∀ s, Tendsto (fun n ↦ deriv (f n) (X' s ω)) atTop
      (𝓝 (Real.leftSign (X' s ω - a))) := by
    filter_upwards with ω s
    have hfun : (fun n : ℕ ↦ deriv (f n) (X' s ω)) =
        fun n : ℕ ↦ approxSlope a (hN n) (X' s ω) := by
      funext n
      exact deriv_approxAbs a (hN n) (X' s ω)
    rw [hfun]
    dsimp [hN]
    exact approxSlope_tendsto_leftSign a (X' s ω)
  have hbound : ∀ᵐ ω ∂P, ∀ n s, |deriv (f n) (X' s ω)| ≤ 1 := by
    filter_upwards with ω n s
    have hderiv : deriv (f n) (X' s ω) = approxSlope a (hN n) (X' s ω) :=
      deriv_approxAbs a (hN n) (X' s ω)
    rw [hderiv]
    exact abs_approxSlope_le_one (a := a) (hNpos n) (X' s ω)
  have hres := tendstoInMeasure_runningSup_integral h𝓕 hU hV hW hlim hbound
  have hIucp : ∀ t : ℝ≥0, TendstoInMeasure P
      (fun n ↦ runningSup (fun s ω ↦ I_n n s ω - I s ω) t) atTop (fun _ ↦ 0) :=
    fun t => hres.2.2 I I_n hI' hI_n t
  have hY_L_bound : ∀ (n : ℕ) (s : ℝ≥0) (ω : Ω),
      L s ω = |X' s ω - a| - |X' 0 ω - a| - I s ω →
      ‖Y n s ω - L s ω‖ₑ ≤ ‖I_n n s ω - I s ω‖ₑ + ENNReal.ofReal (4 * hN n) := by
    intro n s ω hLω
    have hf1 : abs (f n (X' s ω) - |X' s ω - a|) ≤ 2 * hN n :=
      abs_approxAbs_sub_abs_le (a := a) (h := hN n) (hNpos n) (X' s ω)
    have hf0 : abs (f n (X' 0 ω) - |X' 0 ω - a|) ≤ 2 * hN n :=
      abs_approxAbs_sub_abs_le (a := a) (h := hN n) (hNpos n) (X' 0 ω)
    have hEq : Y n s ω - L s ω =
        (f n (X' s ω) - |X' s ω - a|) - (f n (X' 0 ω) - |X' 0 ω - a|) -
          (I_n n s ω - I s ω) := by
      rw [hLω]
      dsimp [Y]
      ring
    rw [hEq]
    have h1 : ‖f n (X' s ω) - |X' s ω - a|‖ₑ ≤ ENNReal.ofReal (2 * hN n) := by
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hf1
    have h2 : ‖f n (X' 0 ω) - |X' 0 ω - a|‖ₑ ≤ ENNReal.ofReal (2 * hN n) := by
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hf0
    set A : ℝ := f n (X' s ω) - |X' s ω - a|
    set B : ℝ := f n (X' 0 ω) - |X' 0 ω - a|
    set C : ℝ := I_n n s ω - I s ω
    have hAB : ‖A - B‖ₑ ≤ ‖A‖ₑ + ‖B‖ₑ := enorm_sub_le
    have hABC : ‖A - B - C‖ₑ ≤ (‖A‖ₑ + ‖B‖ₑ) + ‖C‖ₑ :=
      enorm_sub_le.trans (add_le_add_left hAB ‖C‖ₑ)
    calc ‖A - B - C‖ₑ
        ≤ (‖A‖ₑ + ‖B‖ₑ) + ‖C‖ₑ := hABC
      _ ≤ (ENNReal.ofReal (2 * hN n) + ENNReal.ofReal (2 * hN n)) + ‖C‖ₑ :=
            add_le_add_left (add_le_add h1 h2) ‖C‖ₑ
      _ = ENNReal.ofReal (4 * hN n) + ‖C‖ₑ := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring_nf
      _ = ‖C‖ₑ + ENNReal.ofReal (4 * hN n) := by rw [add_comm]
  have hconst : TendstoInMeasure P (fun n _ ↦ ENNReal.ofReal (4 * hN n)) atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_zero_of_ae (fun n ↦ aemeasurable_const) ?_
    filter_upwards with ω
    have hlim4 : Tendsto (fun n : ℕ ↦ 4 * hN n) atTop (𝓝 0) := by
      have h := hNtendsto.const_mul 4
      simpa [mul_comm] using h
    have hlim_real : Tendsto (fun n : ℕ ↦ (4 : ℝ) * hN n) atTop (𝓝 0) := by
      simpa [mul_comm] using hlim4
    have hENN := ENNReal.tendsto_ofReal hlim_real
    simpa using hENN
  have hYucp : ∀ t : ℝ≥0, TendstoInMeasure P
      (fun n ↦ runningSup (fun s ω ↦ Y n s ω - L s ω) t) atTop (fun _ ↦ 0) := by
    intro t
    have hdom : ∀ n, ∀ᵐ ω ∂P,
        runningSup (fun s ω ↦ Y n s ω - L s ω) t ω ≤
          runningSup (fun s ω ↦ I_n n s ω - I s ω) t ω + ENNReal.ofReal (4 * hN n) := by
      intro n
      filter_upwards [hLind'] with ω hLω
      refine iSup₂_le fun s hs => ?_
      have hb := hY_L_bound n s ω (hLω s)
      have hle : ‖I_n n s ω - I s ω‖ₑ ≤ runningSup (fun s ω ↦ I_n n s ω - I s ω) t ω :=
        le_iSup₂_of_le (f := fun (s : ℝ≥0) (_ : s ≤ t) ↦ ‖I_n n s ω - I s ω‖ₑ) s hs le_rfl
      calc ‖Y n s ω - L s ω‖ₑ ≤ ‖I_n n s ω - I s ω‖ₑ + ENNReal.ofReal (4 * hN n) := hb
        _ ≤ runningSup (fun s ω ↦ I_n n s ω - I s ω) t ω + ENNReal.ofReal (4 * hN n) :=
            add_le_add_left hle _
    exact tendstoInMeasure_zero_of_le hdom (tendstoInMeasure_zero_add (hIucp t) hconst)
  obtain ⟨φ, hφ_strict, hφ_ae⟩ := exists_subseq_ae_tendsto_runningSup hYucp
  have hY_pointwise : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Tendsto (fun k ↦ Y (φ k) t ω) atTop (𝓝 (L t ω)) := by
    filter_upwards [hφ_ae] with ω hω t
    have hsub : Tendsto (fun k ↦ Y (φ k) t ω - L t ω) atTop (𝓝 0) :=
      tendsto_zero_of_tendsto_runningSup (hω t) le_rfl
    have hadd : Tendsto (fun k ↦ (Y (φ k) t ω - L t ω) + L t ω) atTop (𝓝 (0 + L t ω)) :=
      hsub.add tendsto_const_nhds
    simpa using hadd
  have hL_mono_ae : ∀ᵐ ω ∂P, Monotone fun t ↦ L t ω := by
    filter_upwards [hY_mono_ae, hY_pointwise] with ω hYω hYlim
    intro s t hst
    refine le_of_tendsto_of_tendsto (hYlim s) (hYlim t) ?_
    filter_upwards with k
    exact hYω (φ k) hst
  have hL_cont_ae : ∀ᵐ ω ∂P, Continuous fun t ↦ L t ω := by
    have h := ((exists_isSemimartingaleLocalTime_and_unique h𝓕 hXsm a).2.2 L hL_keep).2
    filter_upwards [h] with ω hω
    exact hω.1
  have hCarried' : ∀ᵐ ω ∂P, pathMeasure (fun t ↦ L t ω) {t | X' t ω = a}ᶜ = 0 := by
    filter_upwards [hQmc, ae_all_iff.2 hY_ind, hY_pointwise, hL_mono_ae, hL_cont_ae]
      with ω hQω hYω hYlim hLmono hLcont
    let μ : Measure ℝ≥0 := pathMeasure (fun t ↦ L t ω)
    let Qμ : Measure ℝ≥0 := pathMeasure (fun t ↦ Q t ω)
    have hspec := Kallenberg.Internal.StochasticCalculus.pathIntegral_spec
      (locallyBoundedVariationOn_of_monotone hQω.1) hQω.2.isRightContinuous
    have hY_int (n : ℕ) (u : ℝ≥0) :
        Y n u ω = (1 / 2) * ∫ s in Set.Ioc 0 u, approxTent a (hN n) (X' s ω) ∂ Qμ := by
      have hEq := hYω n u
      have hpath := (hspec.2.2.2 hQω.1).2
        (fun s : ℝ≥0 ↦ approxTent a (hN n) (X' s ω)) u
      dsimp [finiteVariationIntegral] at hEq
      rw [hEq, hpath]
    have hInterval : ∀ (p q : ℚ≥0),
        (∃ δ > 0, ∀ s ∈ Set.Icc (p : ℝ≥0) (q : ℝ≥0), δ ≤ |X' s ω - a|) →
        μ (Set.Ioc (p : ℝ≥0) (q : ℝ≥0)) = 0 := by
      intro p q hδ
      by_cases hpq : (p : ℝ≥0) ≤ (q : ℝ≥0)
      · obtain ⟨δ, hδpos, hδ⟩ := hδ
        have hNlt : ∀ᶠ n : ℕ in atTop, hN n < δ :=
          hNtendsto.eventually (Iio_mem_nhds hδpos)
        obtain ⟨N, hNgt⟩ := eventually_atTop.1 hNlt
        have hEq_eventually : ∀ᶠ k : ℕ in atTop,
            Y (φ k) (q : ℝ≥0) ω = Y (φ k) (p : ℝ≥0) ω := by
          filter_upwards [eventually_ge_atTop N] with k hk
          have hφk : N ≤ φ k := le_trans hk (hφ_strict.id_le k)
          have hsmall : hN (φ k) < δ := hNgt (φ k) hφk
          have hcont_g : Continuous fun s : ℝ≥0 ↦ approxTent a (hN (φ k)) (X' s ω) :=
            (continuous_approxTent a (hN (φ k))).comp (hX'cont ω)
          have hint : IntegrableOn (fun s : ℝ≥0 ↦ approxTent a (hN (φ k)) (X' s ω))
              (Set.Ioc 0 (q : ℝ≥0)) Qμ :=
            integrableOn_pathMeasure_of_continuous hQω.1 hQω.2 hcont_g (q : ℝ≥0)
          have hzero : ∀ s ∈ Set.Ioc (p : ℝ≥0) (q : ℝ≥0),
              approxTent a (hN (φ k)) (X' s ω) = 0 := by
            intro s hs
            have hs' : s ∈ Set.Icc (p : ℝ≥0) (q : ℝ≥0) := ⟨hs.1.le, hs.2⟩
            exact approxTent_eq_zero_of_abs_sub_ge (hNpos (φ k)) hsmall (hδ s hs')
          have hIntEq := setIntegral_Ioc_eq_Ioc_of_eq_zero hpq hint hzero
          rw [hY_int (φ k) (q : ℝ≥0), hY_int (φ k) (p : ℝ≥0), hIntEq]
        have hlim_p' : Tendsto (fun k ↦ Y (φ k) (p : ℝ≥0) ω) atTop (𝓝 (L (q : ℝ≥0) ω)) :=
          (hYlim (q : ℝ≥0)).congr' hEq_eventually
        have hL_eq : L (q : ℝ≥0) ω = L (p : ℝ≥0) ω :=
          tendsto_nhds_unique hlim_p' (hYlim (p : ℝ≥0))
        have hspecL := (Kallenberg.Internal.Compensator.pathMeasure_spec hLmono hLcont.isRightContinuous).1
          (p : ℝ≥0) (q : ℝ≥0)
        rw [hspecL, hL_eq, sub_self, ENNReal.ofReal_zero]
      · have hempty : Set.Ioc (p : ℝ≥0) (q : ℝ≥0) = ∅ :=
          Set.Ioc_eq_empty_of_le (le_of_not_ge hpq)
        rw [hempty, measure_empty]
    let U0 : Set ℝ≥0 := {t : ℝ≥0 | 0 < t ∧ X' t ω ≠ a}
    have hU0_subset : U0 ⊆ ⋃ (p : ℚ≥0), ⋃ (q : ℚ≥0),
        (if h : ∃ δ > 0, ∀ s ∈ Set.Icc (p : ℝ≥0) (q : ℝ≥0), δ ≤ |X' s ω - a| then
          Set.Ioc (p : ℝ≥0) (q : ℝ≥0) else ∅) := by
      intro t ht
      obtain ⟨p, q, hpt, htq, hprops⟩ :=
        exists_rat_Ioc_subset_of_ne (hX'cont ω) ht.1 ht.2
      refine Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨q, ?_⟩⟩
      rw [dite_eq_left hprops]
      exact ⟨hpt, htq.le⟩
    have hU0_null : μ U0 = 0 := by
      refine measure_mono_null hU0_subset ?_
      refine measure_iUnion_null fun p => ?_
      refine measure_iUnion_null fun q => ?_
      split_ifs with h
      · exact hInterval p q h
      · exact measure_empty
    have hU_subset : {t : ℝ≥0 | X' t ω = a}ᶜ ⊆ ({0} : Set ℝ≥0) ∪ U0 := by
      intro t ht
      have hne : X' t ω ≠ a := ht
      by_cases ht0 : t = 0
      · exact Or.inl ht0
      · exact Or.inr ⟨lt_of_le_of_ne (zero_le : (0 : ℝ≥0) ≤ t) (Ne.symm ht0), hne⟩
    refine measure_mono_null hU_subset (measure_union_null ?_ hU0_null)
    exact pathMeasure_singleton_zero_of_continuous hLcont 0
  filter_upwards [hL_mono_ae, hL_cont_ae, hCarried', hXX'] with ω hmono hcont hcar hXeq
  refine ⟨hmono, hcont, ?_⟩
  have hset : {t : ℝ≥0 | X t ω = a}ᶜ = {t : ℝ≥0 | X' t ω = a}ᶜ := by
    ext t
    simp [hXeq t]
  rw [hset]
  exact hcar

/-- Consequence of Theorem 29.1 (i) of [kallenberg2021]: almost surely, the local time at `a` is
constant on every time interval `[p, q]` on which `X` never equals `a`. -/
theorem ae_forall_eq_on_Icc_of_isSemimartingaleLocalTime_of_ne (h𝓕 : 𝓕.IsCompleteFor P)
    {X L : ℝ≥0 → Ω → ℝ} {a : ℝ} (hL : IsSemimartingaleLocalTime 𝓕 P X a L) :
    ∀ᵐ ω ∂P, ∀ p q : ℝ≥0, p ≤ q → (∀ s ∈ Set.Icc p q, X s ω ≠ a) →
      ∀ s ∈ Set.Icc p q, L s ω = L p ω := by
  filter_upwards [ae_monotone_continuous_pathMeasure_eq_zero_of_isSemimartingaleLocalTime h𝓕 hL]
    with ω hgood
  intro p q hpq hX
  have hsub : Set.Ioc p q ⊆ {t : ℝ≥0 | X t ω = a}ᶜ := by
    intro t ht
    have hts : t ∈ Set.Icc p q := ⟨ht.1.le, ht.2⟩
    exact hX t hts
  have hpt : pathMeasure (fun t ↦ L t ω) (Set.Ioc p q) = 0 :=
    measure_mono_null hsub hgood.2.2
  have hspec :=
    (Kallenberg.Internal.Compensator.pathMeasure_spec hgood.1 hgood.2.1.isRightContinuous).1 p q
  have hof : ENNReal.ofReal (L q ω - L p ω) = 0 := by
    rw [← hspec]
    exact hpt
  have hnonpos : L q ω - L p ω ≤ 0 := by
    by_contra hpos
    push Not at hpos
    exact (ENNReal.ofReal_pos.mpr hpos).ne' hof
  have hLpq : L p ω ≤ L q ω := hgood.1 hpq
  have hEq : L q ω = L p ω := by linarith
  intro s hs
  have h1 : L p ω ≤ L s ω := hgood.1 hs.1
  have h2 : L s ω ≤ L q ω := hgood.1 hs.2
  linarith

end Stochastic

end Kallenberg.Internal.LocalTime
