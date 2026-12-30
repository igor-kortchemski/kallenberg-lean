/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Auxiliary results: The measure of a convex function

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ConvexMeasures`. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-- The left derivative of a convex function on `ℝ` is left-continuous. -/
theorem tendsto_leftDeriv_nhdsLT_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : ℝ) :
    Tendsto (fun z ↦ derivWithin f (Set.Iio z) z) (𝓝[<] x) (𝓝 (derivWithin f (Set.Iio x) x)) := by
  have hmono := hf.monotone_leftDeriv_of_univ
  have hfcont : Continuous f := by simpa using hf.continuousOn isOpen_univ
  have hderiv : HasDerivWithinAt f (derivWithin f (Set.Iio x) x) (Set.Iio x) x :=
    hf.hasDerivWithinAt_leftDeriv_of_mem_interior (by simp)
  have hslope : Tendsto (slope f x) (𝓝[<] x) (𝓝 (derivWithin f (Set.Iio x) x)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hderiv
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨y, hby, hyx⟩ := (((tendsto_order.1 hslope).1 b hb).and self_mem_nhdsWithin).exists
    have hyx : y < x := hyx
    have hcont : ContinuousAt (slope f y) x := by
      simp only [slope_fun_def_field]
      exact (hfcont.continuousAt.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hyx.ne')
    have h1 : ∀ᶠ z in 𝓝 x, b < slope f y z := (tendsto_order.1 hcont.tendsto).1 b (by rwa [slope_comm])
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds (eventually_gt_nhds hyx)] with z hbz hyz
    exact hbz.trans_le (hf.slope_le_leftDeriv_of_mem_interior (by simp) (by simp) hyz)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hmono (le_of_lt hz)).trans_lt hb

/-- The left limit of the right-continuous version of the left derivative is the left derivative. -/
theorem leftLim_rightLim_leftDeriv_eq {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : ℝ) :
    Function.leftLim (Function.rightLim fun z ↦ derivWithin f (Set.Iio z) z) x = derivWithin f (Set.Iio x) x := by
  have hl := tendsto_leftDeriv_nhdsLT_of_convexOn hf x
  have hl' : Function.leftLim (fun z ↦ derivWithin f (Set.Iio z) z) x = derivWithin f (Set.Iio x) x := leftLim_eq_of_tendsto hl
  rw [leftLim_rightLim (by rwa [hl']), hl']

/-- [kallenberg2021], before Theorem 29.5: the measure of a convex function gives the increment of
its left derivative on half-open intervals, and it is determined by these values. -/
theorem secondDerivMeasure_Ico {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    (∀ x y : ℝ, hf.secondDerivMeasure (Set.Ico x y) =
        ENNReal.ofReal (derivWithin f (Set.Iio y) y - derivWithin f (Set.Iio x) x)) ∧
      ∀ μ : Measure ℝ, (∀ x y : ℝ, x ≤ y → μ (Set.Ico x y) =
        ENNReal.ofReal (derivWithin f (Set.Iio y) y - derivWithin f (Set.Iio x) x)) → μ = hf.secondDerivMeasure := by
  have hIco : ∀ x y : ℝ, hf.secondDerivMeasure (Set.Ico x y) =
      ENNReal.ofReal (derivWithin f (Set.Iio y) y - derivWithin f (Set.Iio x) x) := by
    intro x y
    change (hf.monotone_leftDeriv_of_univ.stieltjesFunction).measure (Set.Ico x y) = _
    rw [StieltjesFunction.measure_Ico]
    change ENNReal.ofReal (Function.leftLim (Function.rightLim fun z ↦ derivWithin f (Set.Iio z) z) y -
        Function.leftLim (Function.rightLim fun z ↦ derivWithin f (Set.Iio z) z) x) = _
    rw [leftLim_rightLim_leftDeriv_eq hf y, leftLim_rightLim_leftDeriv_eq hf x]
  refine ⟨hIco, ?_⟩
  intro μ hμ
  refine Measure.ext_of_Ico' μ hf.secondDerivMeasure ?_ ?_
  · intro a b hab
    rw [hμ a b hab.le]
    exact ENNReal.ofReal_ne_top
  · intro a b hab
    rw [hμ a b hab.le, hIco a b]

/-- The left derivative of `x ↦ |x - a|` is `-1` up to `a` and `1` afterwards. -/
private lemma leftDeriv_abs_sub (a x : ℝ) :
    derivWithin (fun y : ℝ ↦ |y - a|) (Set.Iio x) x = if x ≤ a then -1 else 1 := by
  by_cases hxa : x ≤ a
  · simp only [hxa, ↓reduceIte]
    have hcongr : derivWithin (fun y : ℝ ↦ |y - a|) (Set.Iio x) x =
        derivWithin (fun y : ℝ ↦ a - y) (Set.Iio x) x := by
      refine derivWithin_congr ?_ ?_
      · intro y hy
        change |y - a| = a - y
        have hyx : y < x := hy
        rw [abs_of_nonpos (by linarith [hyx, hxa])]
        ring
      · rw [abs_of_nonpos (by linarith [hxa])]
        ring
    rw [hcongr]
    exact ((HasDerivAt.const_sub a (hasDerivAt_id x)).hasDerivWithinAt).derivWithin
      (uniqueDiffWithinAt_Iio x)
  · simp only [hxa, ↓reduceIte]
    have hxa' : a < x := lt_of_not_ge hxa
    have hsub : HasDerivAt (fun y : ℝ ↦ y - a) 1 x :=
      (hasDerivAt_id x).sub_const a
    have habs : HasDerivAt (fun y : ℝ ↦ |y - a|) 1 x := by
      have := (hasDerivAt_abs_pos (show 0 < x - a by linarith)).comp x hsub
      simpa [Function.comp_def] using this
    exact habs.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio x)

/-- Check of `ConvexOn.secondDerivMeasure`: for `f x = |x - a|` it is twice the unit mass at `a`. -/
theorem secondDerivMeasure_abs_sub (a : ℝ) (hf : ConvexOn ℝ Set.univ fun x : ℝ ↦ |x - a|) :
    hf.secondDerivMeasure = 2 • Measure.dirac a := by
  symm
  refine (secondDerivMeasure_Ico hf).2 (2 • Measure.dirac a) ?_
  intro x y hxy
  have hD := leftDeriv_abs_sub a
  have hxle : x ≤ a ∨ a < x := le_or_gt x a
  have hyle : y ≤ a ∨ a < y := le_or_gt y a
  rcases hyle with hy | hy
  · have hx : x ≤ a := hxy.trans hy
    rw [Measure.smul_apply, Measure.dirac_apply, hD y, hD x]
    simp only [hy, hx, ↓reduceIte]
    have hnot : a ∉ Set.Ico x y := by
      intro h; exact (not_lt_of_ge hy) h.2
    rw [Set.indicator_of_notMem hnot]
    simp
  · rcases hxle with hx | hx
    · rw [Measure.smul_apply, Measure.dirac_apply, hD y, hD x]
      simp only [not_le.mpr hy, hx, ↓reduceIte]
      have hmem : a ∈ Set.Ico x y := ⟨hx, hy⟩
      rw [Set.indicator_of_mem hmem]
      norm_num
    · rw [Measure.smul_apply, Measure.dirac_apply, hD y, hD x]
      simp only [not_le.mpr hy, not_le.mpr hx, ↓reduceIte]
      have hnot : a ∉ Set.Ico x y := by
        intro h; exact (not_lt_of_ge h.1) hx
      rw [Set.indicator_of_notMem hnot]
      simp

/-- Check of `ConvexOn.secondDerivMeasure`: for a convex function of class `C²` it has the density
`f''`. -/
theorem secondDerivMeasure_eq_withDensity {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hf2 : ContDiff ℝ 2 f) :
    hf.secondDerivMeasure = volume.withDensity fun x ↦ ENNReal.ofReal (deriv (deriv f) x) := by
  symm
  refine (secondDerivMeasure_Ico hf).2
    (volume.withDensity fun x ↦ ENNReal.ofReal (deriv (deriv f) x)) ?_
  intro x y hxy
  have hfd : Differentiable ℝ f := hf2.differentiable (by norm_num)
  have hgdiff : Differentiable ℝ (deriv f) := hf2.differentiable_deriv_two
  have hhcont : Continuous (deriv (deriv f)) := by
    have hd1 : ContDiff ℝ 1 (deriv f) := hf2.deriv'
    exact hd1.continuous_deriv_one
  have hmono : Monotone (deriv f) := by
    intro a b hab
    exact hf.monotoneOn_deriv (fun z _ ↦ hfd z) (by simp) (by simp) hab
  have hnonneg : ∀ z : ℝ, 0 ≤ deriv (deriv f) z := fun z ↦ hmono.deriv_nonneg
  have hint : IntegrableOn (fun z ↦ deriv (deriv f) z) (Set.Ico x y) volume :=
    (hhcont.integrableOn_Icc (μ := volume) (a := x) (b := y)).mono_set Set.Ico_subset_Icc_self
  have hIco :
      (volume.withDensity fun z ↦ ENNReal.ofReal (deriv (deriv f) z)) (Set.Ico x y) =
        ENNReal.ofReal (∫ z in Set.Ico x y, deriv (deriv f) z) := by
    rw [withDensity_apply _ measurableSet_Ico]
    exact (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnonneg)).symm
  have hIcoToIoc :
      (∫ z in Set.Ico x y, deriv (deriv f) z) =
        ∫ z in Set.Ioc x y, deriv (deriv f) z :=
    setIntegral_congr_set (MeasureTheory.Ico_ae_eq_Ioc (μ := volume) (a := x) (b := y))
  have hFTC : (∫ z in x..y, deriv (deriv f) z) = deriv f y - deriv f x := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ (hgdiff z).hasDerivAt) ?_
    exact hhcont.intervalIntegrable x y
  have hIntegral : (∫ z in Set.Ico x y, deriv (deriv f) z) = deriv f y - deriv f x := by
    rw [hIcoToIoc, ← intervalIntegral.integral_of_le hxy]
    exact hFTC
  rw [hIco, hIntegral, (hfd y).derivWithin (uniqueDiffWithinAt_Iio y),
    (hfd x).derivWithin (uniqueDiffWithinAt_Iio x)]

/-- The second-derivative measure of a sum of convex functions is the sum of their measures. -/
private lemma secondDerivMeasure_add {f g : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hg : ConvexOn ℝ Set.univ g) :
    (hf.add hg).secondDerivMeasure = hf.secondDerivMeasure + hg.secondDerivMeasure := by
  let fg : ℝ → ℝ := fun x ↦ f x + g x
  have hfg : ConvexOn ℝ Set.univ fg := hf.add hg
  have hD : ∀ x : ℝ,
      derivWithin fg (Set.Iio x) x =
        derivWithin f (Set.Iio x) x + derivWithin g (Set.Iio x) x := by
    intro x
    have hfD : DifferentiableWithinAt ℝ f (Set.Iio x) x :=
      (hf.hasDerivWithinAt_leftDeriv_of_mem_interior (by simp)).differentiableWithinAt
    have hgD : DifferentiableWithinAt ℝ g (Set.Iio x) x :=
      (hg.hasDerivWithinAt_leftDeriv_of_mem_interior (by simp)).differentiableWithinAt
    exact derivWithin_fun_add hfD hgD
  have hsum : ∀ x y : ℝ, x ≤ y →
      (hf.secondDerivMeasure + hg.secondDerivMeasure) (Set.Ico x y) =
        ENNReal.ofReal (derivWithin fg (Set.Iio y) y - derivWithin fg (Set.Iio x) x) := by
    intro x y hxy
    rw [Measure.add_apply, (secondDerivMeasure_Ico hf).1 x y,
      (secondDerivMeasure_Ico hg).1 x y]
    have hfx : 0 ≤ derivWithin f (Set.Iio y) y - derivWithin f (Set.Iio x) x :=
      sub_nonneg.mpr ((hf.monotone_leftDeriv_of_univ) hxy)
    have hgx : 0 ≤ derivWithin g (Set.Iio y) y - derivWithin g (Set.Iio x) x :=
      sub_nonneg.mpr ((hg.monotone_leftDeriv_of_univ) hxy)
    rw [← ENNReal.ofReal_add hfx hgx, hD y, hD x]
    congr 1
    ring
  have h := (secondDerivMeasure_Ico hfg).2
    (hf.secondDerivMeasure + hg.secondDerivMeasure) hsum
  exact h.symm

/-- The second-derivative measure depends only on the convex function, not on the proof of
convexity. -/
private lemma secondDerivMeasure_congr {f g : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hg : ConvexOn ℝ Set.univ g) (hfg : ∀ x, f x = g x) :
    hf.secondDerivMeasure = hg.secondDerivMeasure := by
  have hD : ∀ x : ℝ, derivWithin f (Set.Iio x) x = derivWithin g (Set.Iio x) x := by
    intro x
    exact derivWithin_congr (fun y _ ↦ hfg y) (hfg x)
  have hIco : ∀ x y : ℝ, x ≤ y → hf.secondDerivMeasure (Set.Ico x y) =
      hg.secondDerivMeasure (Set.Ico x y) := by
    intro x y hxy
    rw [(secondDerivMeasure_Ico hf).1 x y, (secondDerivMeasure_Ico hg).1 x y, hD y, hD x]
  refine Measure.ext_of_Ico' hf.secondDerivMeasure hg.secondDerivMeasure ?_ ?_
  · intro a b hab
    rw [(secondDerivMeasure_Ico hf).1 a b]
    exact ENNReal.ofReal_ne_top
  · intro a b hab
    exact hIco a b hab.le

/-- [kallenberg2021], before Theorem 29.5: for `f = g - k` with `g` and `k` convex, the signed
measure `μ_f = μ_g - μ_k` does not depend on the choice of `g` and `k`. This is written without
signed measures: if `g - k = g' - k'`, then `μ_g + μ_k' = μ_g' + μ_k`. -/
theorem secondDerivMeasure_add_eq_add_of_sub_eq_sub {g k g' k' : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hk : ConvexOn ℝ Set.univ k)
    (hg' : ConvexOn ℝ Set.univ g') (hk' : ConvexOn ℝ Set.univ k')
    (h : ∀ x, g x - k x = g' x - k' x) :
    hg.secondDerivMeasure + hk'.secondDerivMeasure =
      hg'.secondDerivMeasure + hk.secondDerivMeasure := by
  have h1 : (hg.add hk').secondDerivMeasure = hg.secondDerivMeasure + hk'.secondDerivMeasure :=
    secondDerivMeasure_add hg hk'
  have h2 : (hg'.add hk).secondDerivMeasure = hg'.secondDerivMeasure + hk.secondDerivMeasure :=
    secondDerivMeasure_add hg' hk
  have hleft : (g + k') = (g' + k) := by
    funext x
    have hx := h x
    simp only [Pi.add_apply]
    linarith
  have hcong : (hg.add hk').secondDerivMeasure = (hg'.add hk).secondDerivMeasure :=
    secondDerivMeasure_congr (hg.add hk') (hg'.add hk) (by
      intro x
      exact congrFun hleft x)
  rw [← h1, ← h2, hcong]

end Kallenberg.Internal.LocalTime
