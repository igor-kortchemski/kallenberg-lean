/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.Definitions
public import Kallenberg.Brownian.IncrementDefinitions
import Kallenberg.Internal.Brownian.Suprema
import Kallenberg.Internal.Brownian.Reflection
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Auxiliary results ([kallenberg2021], 14.16)

Results of Chapter 14 that proofs of Chapters 11 to 13 use.

* `map_sq_div_gaussianReal_prod`: for a standard Gaussian vector `(ξ, η)`, the ratio
  `η² / (ξ² + η²)` has the arcsine law, by polar coordinates.
* `map_prodMk_maxProcess_sub`, `map_prodMk_maxProcess_shift`: the joint laws of the maxima before
  and after a fixed time, relative to the value at that time.
* `sInf_le_iff_maxProcess_le`, `le_sSup_iff_exists_eq_zero`, `exists_eq_zero_iff_le_maxProcess`: the
  events `τ₂ ≤ t` and `t ≤ τ₃` in terms of these maxima, for a continuous path. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Brownian

/-! ### The arcsine law -/

section Law

/-- Two probability measures proportional to the same measure are equal. -/
private theorem eq_of_eq_smul {α : Type*} {mα : MeasurableSpace α} {μ ν ρ : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a b : ℝ≥0∞} (hμ : μ = a • ρ) (hν : ν = b • ρ) :
    μ = ν := by
  have h1 : a * ρ Set.univ = 1 := by
    rw [← measure_univ (μ := μ), hμ, Measure.smul_apply, smul_eq_mul]
  have h2 : b * ρ Set.univ = 1 := by
    rw [← measure_univ (μ := ν), hν, Measure.smul_apply, smul_eq_mul]
  rw [hμ, hν, ENNReal.eq_inv_of_mul_eq_one_left h1, ENNReal.eq_inv_of_mul_eq_one_left h2]

private theorem measurable_sin_sq : Measurable fun α : ℝ ↦ Real.sin α ^ 2 := by fun_prop

/-- The image by `sin²` of the Lebesgue measure on a set does not change under a measure preserving
map that preserves `sin²`. -/
private theorem map_sin_sq_restrict_preimage {e : ℝ → ℝ} (he : MeasurePreserving e volume volume)
    (hs : ∀ x, Real.sin (e x) ^ 2 = Real.sin x ^ 2) {s : Set ℝ} (hsm : MeasurableSet s) :
    (volume.restrict (e ⁻¹' s)).map (fun α ↦ Real.sin α ^ 2) =
      (volume.restrict s).map fun α ↦ Real.sin α ^ 2 := by
  rw [← (he.restrict_preimage hsm).map_eq, Measure.map_map measurable_sin_sq he.measurable]
  congr 1
  funext x
  exact (hs x).symm

private theorem restrict_Ioo_add {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (volume : Measure ℝ).restrict (Set.Ioo a c) =
      volume.restrict (Set.Ioo a b) + volume.restrict (Set.Ioo b c) := by
  rw [← Set.Ioc_union_Ioo_eq_Ioo hab.le hbc, Measure.restrict_union _ measurableSet_Ioo,
    Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := a) (b := b))]
  exact Set.disjoint_left.2 fun x h1 h2 ↦ absurd h1.2 (not_le.2 h2.1)

/-- The image by `sin²` of the Lebesgue measure on the quarter of turn `(0, π / 2)`. -/
private noncomputable def quarterLaw : Measure ℝ :=
  (volume.restrict (Set.Ioo 0 (Real.pi / 2))).map fun α ↦ Real.sin α ^ 2

private theorem map_sin_sq_half :
    (volume.restrict (Set.Ioo 0 Real.pi)).map (fun α ↦ Real.sin α ^ 2) = (2 : ℝ≥0∞) • quarterLaw := by
  have h := map_sin_sq_restrict_preimage (Measure.measurePreserving_sub_left volume Real.pi)
    (fun x ↦ by rw [Real.sin_pi_sub]) (measurableSet_Ioo (a := 0) (b := Real.pi / 2))
  have e : (fun x ↦ Real.pi - x) ⁻¹' Set.Ioo 0 (Real.pi / 2) = Set.Ioo (Real.pi / 2) Real.pi := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [e] at h
  rw [restrict_Ioo_add (half_pos Real.pi_pos) (half_lt_self Real.pi_pos),
    Measure.map_add _ _ measurable_sin_sq, h, two_smul, quarterLaw]

private theorem map_sin_sq_full :
    (volume.restrict (Set.Ioo 0 (2 * Real.pi))).map (fun α ↦ Real.sin α ^ 2) =
      (4 : ℝ≥0∞) • quarterLaw := by
  have h := map_sin_sq_restrict_preimage (measurePreserving_sub_right volume Real.pi)
    (fun x ↦ by rw [Real.sin_sub_pi, neg_sq]) (measurableSet_Ioo (a := 0) (b := Real.pi))
  have e : (fun x ↦ x - Real.pi) ⁻¹' Set.Ioo 0 Real.pi = Set.Ioo Real.pi (2 * Real.pi) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [e] at h
  rw [restrict_Ioo_add Real.pi_pos (by linarith [Real.pi_pos]),
    Measure.map_add _ _ measurable_sin_sq, h, map_sin_sq_half, ← add_smul]
  norm_num

private theorem map_sin_sq_symm :
    (volume.restrict (Set.Ioo (-Real.pi) Real.pi)).map (fun α ↦ Real.sin α ^ 2) =
      (4 : ℝ≥0∞) • quarterLaw := by
  have h := map_sin_sq_restrict_preimage (measurePreserving_add_right volume Real.pi)
    (fun x ↦ by rw [Real.sin_add_pi, neg_sq]) (measurableSet_Ioo (a := 0) (b := Real.pi))
  have e : (fun x ↦ x + Real.pi) ⁻¹' Set.Ioo 0 Real.pi = Set.Ioo (-Real.pi) 0 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [e] at h
  rw [restrict_Ioo_add (neg_lt_zero.2 Real.pi_pos) Real.pi_pos,
    Measure.map_add _ _ measurable_sin_sq, h, map_sin_sq_half, ← add_smul]
  norm_num

private theorem isProbabilityMeasure_map_cond {b : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure
      ((ProbabilityTheory.cond volume (Set.Ioo 0 b)).map fun α ↦ Real.sin α ^ 2) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume (Set.Ioo 0 b)) :=
    cond_isProbabilityMeasure_of_finite (by simpa using hb) (by simp)
  exact (Measure.isProbabilityMeasure_map_iff measurable_sin_sq.aemeasurable).2 this

/-- The arcsine law is a probability measure. -/
theorem isProbabilityMeasure_arcsineLaw : IsProbabilityMeasure arcsineLaw :=
  isProbabilityMeasure_map_cond (by positivity)

private theorem map_cond_eq_smul {b : ℝ} {c : ℝ≥0∞}
    (h : (volume.restrict (Set.Ioo 0 b)).map (fun α ↦ Real.sin α ^ 2) = c • quarterLaw) :
    (ProbabilityTheory.cond volume (Set.Ioo 0 b)).map (fun α ↦ Real.sin α ^ 2) =
      ((volume (Set.Ioo 0 b))⁻¹ * c) • quarterLaw := by
  rw [ProbabilityTheory.cond, Measure.map_smul _ measurable_sin_sq.aemeasurable, h, smul_smul]

private theorem arcsineLaw_eq_smul :
    arcsineLaw = ((volume (Set.Ioo 0 (2 * Real.pi)))⁻¹ * 4) • quarterLaw :=
  map_cond_eq_smul map_sin_sq_full

/-- [kallenberg2021], footnote before Theorem 14.16: the angle may also be taken uniform on `(0, π)`
or on `(0, π/2)`. -/
theorem arcsineLaw_eq_map_cond_Ioo :
    (ProbabilityTheory.cond volume (Set.Ioo 0 Real.pi)).map (fun α ↦ Real.sin α ^ 2) = arcsineLaw ∧
      (ProbabilityTheory.cond volume (Set.Ioo 0 (Real.pi / 2))).map (fun α ↦ Real.sin α ^ 2) =
        arcsineLaw := by
  have := isProbabilityMeasure_arcsineLaw
  have := isProbabilityMeasure_map_cond Real.pi_pos
  have := isProbabilityMeasure_map_cond (half_pos Real.pi_pos)
  exact ⟨eq_of_eq_smul (map_cond_eq_smul map_sin_sq_half) arcsineLaw_eq_smul,
    eq_of_eq_smul (map_cond_eq_smul (one_smul _ _).symm) arcsineLaw_eq_smul⟩

/-- [kallenberg2021], before Theorem 14.16: the arcsine law is symmetric about `1/2`. -/
theorem map_one_sub_arcsineLaw : arcsineLaw.map (fun x ↦ 1 - x) = arcsineLaw := by
  have hm : Measurable fun x : ℝ ↦ 1 - x := by fun_prop
  have hp := (Measure.measurePreserving_sub_left volume (Real.pi / 2)).restrict_preimage
    (measurableSet_Ioo (a := 0) (b := Real.pi / 2))
  have e : (fun x ↦ Real.pi / 2 - x) ⁻¹' Set.Ioo 0 (Real.pi / 2) = Set.Ioo 0 (Real.pi / 2) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [e] at hp
  have hq : quarterLaw.map (fun x ↦ 1 - x) = quarterLaw := by
    rw [quarterLaw, Measure.map_map hm measurable_sin_sq]
    conv_rhs => rw [← hp.map_eq, Measure.map_map measurable_sin_sq hp.measurable]
    congr 1
    funext x
    simp only [Function.comp_apply, Real.sin_pi_div_two_sub]
    linarith [Real.sin_sq_add_cos_sq x]
  rw [arcsineLaw_eq_smul, Measure.map_smul _ hm.aemeasurable, hq]

/-- [kallenberg2021], before Theorem 14.16: the arcsine law is a probability measure with
distribution function `(2/π) arcsin √t` on `[0, 1]`. In Lean the formula holds for every real `t`,
since `√t = 0` for `t < 0` and `arcsin √t = π/2` for `t > 1`. -/
theorem cdf_arcsineLaw :
    IsProbabilityMeasure arcsineLaw ∧
      ∀ t : ℝ, cdf arcsineLaw t = 2 / Real.pi * Real.arcsin (√t) := by
  have := isProbabilityMeasure_arcsineLaw
  refine ⟨this, fun t ↦ ?_⟩
  set a := Real.arcsin (√t) with ha
  have ha0 : 0 ≤ a := Real.arcsin_nonneg.2 (Real.sqrt_nonneg t)
  have ha1 : a ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hiff {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) : Real.sin x ^ 2 ≤ t ↔ x ≤ a := by
    have h0 : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
    rw [ha, Real.le_arcsin_iff_sin_le' ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩, Real.le_sqrt' h0]
  have hv : volume (Set.Ioo 0 (Real.pi / 2) ∩ (fun α ↦ Real.sin α ^ 2) ⁻¹' Set.Iic t) =
      ENNReal.ofReal a := by
    refine le_antisymm ?_ ?_
    · refine (measure_mono (t := Set.Icc 0 a) fun x hx ↦ ⟨hx.1.1.le, (hiff hx.1).1 hx.2⟩).trans ?_
      rw [Real.volume_Icc, sub_zero]
    · refine le_trans ?_ (measure_mono (s := Set.Ioo 0 a) fun x hx ↦ ?_)
      · rw [Real.volume_Ioo, sub_zero]
      · have hx' : x ∈ Set.Ioo 0 (Real.pi / 2) := ⟨hx.1, hx.2.trans_le ha1⟩
        exact ⟨hx', (hiff hx').2 hx.2.le⟩
  rw [cdf_eq_real, ← arcsineLaw_eq_map_cond_Ioo.2,
    map_measureReal_apply measurable_sin_sq measurableSet_Iic, measureReal_def,
    cond_apply measurableSet_Ioo, hv, Real.volume_Ioo, sub_zero, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal ha0, ENNReal.toReal_ofReal (half_pos Real.pi_pos).le, inv_div]

/-- The arcsine law is carried by `[0, 1]`: it gives no mass to `(-∞, t]` for `t < 0`. -/
private theorem arcsineLaw_Iic_of_neg {t : ℝ} (ht : t < 0) : arcsineLaw (Set.Iic t) = 0 := by
  have e : (fun α ↦ Real.sin α ^ 2) ⁻¹' Set.Iic t = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦ absurd (ht.trans_le (sq_nonneg (Real.sin x))) (not_lt.2 hx)
  rw [arcsineLaw, Measure.map_apply measurable_sin_sq measurableSet_Iic, e, measure_empty]

/-- The arcsine law is carried by `[0, 1]`: it gives full mass to `(-∞, t]` for `t ≥ 1`. -/
private theorem arcsineLaw_Iic_of_one_le {t : ℝ} (ht : 1 ≤ t) : arcsineLaw (Set.Iic t) = 1 := by
  have := isProbabilityMeasure_arcsineLaw
  have e : (fun α ↦ Real.sin α ^ 2) ⁻¹' Set.Iic t = (fun α ↦ Real.sin α ^ 2) ⁻¹' Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (Real.sin_sq_le_one x).trans ht
  rw [← measure_univ (μ := arcsineLaw), arcsineLaw, Measure.map_apply measurable_sin_sq measurableSet_Iic, e,
    ← Measure.map_apply measurable_sin_sq MeasurableSet.univ]

end Law

/-! ### The angle of a Gaussian vector -/

section Gauss

/-- For a standard Gaussian vector `(ξ, η)` in the plane, `η² / (ξ² + η²)` has the arcsine law. -/
theorem map_sq_div_gaussianReal_prod :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ p.2 ^ 2 / (p.1 ^ 2 + p.2 ^ 2)) =
      arcsineLaw := by
  have := isProbabilityMeasure_arcsineLaw
  have hf : Measurable fun p : ℝ × ℝ ↦ p.2 ^ 2 / (p.1 ^ 2 + p.2 ^ 2) := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff
    (μ := (gaussianReal 0 1).prod (gaussianReal 0 1)) hf.aemeasurable).2 inferInstance
  let g : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal r *
    ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ * Real.exp (-r ^ 2 / 2))
  have hg : Measurable g := by fun_prop
  refine eq_of_eq_smul (ρ := quarterLaw) (a := (∫⁻ r in Set.Ioi 0, g r) * 4) ?_ arcsineLaw_eq_smul
  rw [mul_smul, ← map_sin_sq_symm]
  refine Measure.ext fun A hA ↦ ?_
  have hd (r θ : ℝ) : gaussianPDF 0 1 (r * Real.cos θ) * gaussianPDF 0 1 (r * Real.sin θ) =
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ * Real.exp (-r ^ 2 / 2)) := by
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal,
      gaussianPDFReal]
    congr 1
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_mul_mul_comm, ← Real.exp_add]
    congr 2
    linear_combination (-r ^ 2 / 2) * Real.sin_sq_add_cos_sq θ
  have hS := measurable_sin_sq hA
  rw [Measure.map_apply hf hA, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    prod_withDensity (by fun_prop) (by fun_prop), withDensity_apply _ (hf hA),
    ← lintegral_indicator (hf hA), ← Measure.volume_eq_prod, ← lintegral_comp_polarCoord_symm,
    Measure.smul_apply, smul_eq_mul, Measure.map_apply measurable_sin_sq hA]
  have hcongr : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 •
      ((fun p : ℝ × ℝ ↦ p.2 ^ 2 / (p.1 ^ 2 + p.2 ^ 2)) ⁻¹' A).indicator
        (fun z ↦ gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) (polarCoord.symm p) =
      g p.1 * ((fun α ↦ Real.sin α ^ 2) ⁻¹' A).indicator 1 p.2 := by
    rintro ⟨r, θ⟩ hp
    have hr : r ≠ 0 := (show (0 : ℝ) < r from hp.1).ne'
    have hq : (r * Real.sin θ) ^ 2 / ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) =
        Real.sin θ ^ 2 := by
      have h1 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
      rw [h1]
      field_simp
    rw [polarCoord_symm_apply]
    by_cases h : Real.sin θ ^ 2 ∈ A
    · rw [Set.indicator_of_mem (by simpa only [Set.mem_preimage, hq] using h),
        Set.indicator_of_mem (by exact h), Pi.one_apply, mul_one, smul_eq_mul, hd]
    · rw [Set.indicator_of_notMem (by simpa only [Set.mem_preimage, hq] using h),
        Set.indicator_of_notMem (by exact h), smul_zero, mul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul hg.aemeasurable (measurable_one.indicator hS).aemeasurable,
    lintegral_indicator_one hS]

/-- For independent centered Gaussian variables `ξ`, `η` of variances `t` and `1 - t`, the
probability that `|η| ≤ |ξ|` is the value at `t` of the distribution function of the arcsine law. -/
theorem prod_map_abs_gaussianReal_apply {t : ℝ≥0} (ht : t ≤ 1) :
    (((gaussianReal 0 t).map fun x ↦ |x|).prod ((gaussianReal 0 (1 - t)).map fun x ↦ |x|))
      {p : ℝ × ℝ | p.2 ≤ p.1} = arcsineLaw (Set.Iic (t : ℝ)) := by
  have hγ (v : ℝ≥0) : (gaussianReal 0 v).map (fun x ↦ |x|) =
      (gaussianReal 0 1).map fun x ↦ |√v * x| := by
    have h : gaussianReal 0 v = (gaussianReal 0 1).map (√v * ·) := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      ext
      simp
    rw [h, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hD : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} := measurableSet_le measurable_snd measurable_fst
  rw [hγ, hγ, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_apply (by fun_prop) hD, ← map_sq_div_gaussianReal_prod,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 1
  ext ⟨x, y⟩
  have ht' : (t : ℝ) ≤ 1 := ht
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.map_apply, Set.mem_Iic]
  rw [← sq_le_sq, mul_pow, mul_pow, Real.sq_sqrt (NNReal.coe_nonneg _),
    Real.sq_sqrt (NNReal.coe_nonneg t), NNReal.coe_sub ht, NNReal.coe_one]
  rcases (add_nonneg (sq_nonneg x) (sq_nonneg y)).eq_or_lt with h | h
  · have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    simp [hx, hy]
  · rw [div_le_iff₀ h]
    constructor <;> intro h' <;> linarith

end Gauss

/-! ### Deterministic facts on continuous paths -/

section Paths

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}

/-- For a continuous path, the maximum over `[0, t]` is a supremum along a countable set of times.
-/
private theorem maxProcess_eq_supOn (hX : Continuous fun t ↦ X t ω) (t : ℝ≥0) :
    maxProcess X t ω = supOn 0 t fun s ↦ X s ω := by
  obtain ⟨⟨s, hst, hs⟩, hmax⟩ := isGreatest_maxProcess hX t
  rw [← hs]
  refine (supOn_eq_of_isMaxOn hX ⟨zero_le, by simpa using hst⟩ fun u hu ↦ ?_).symm
  exact (hmax ⟨u, by simpa using hu.2, rfl⟩).trans_eq hs.symm

/-- For a continuous path and `t ≤ 1`, the first time of the maximum over `[0, 1]` is at most `t`
iff the maximum after `t` is at most the maximum before `t`, both relative to the value at `t`. -/
theorem sInf_le_iff_maxProcess_le (hX : Continuous fun t ↦ X t ω) {t : ℝ≥0} (ht : t ≤ 1) :
    sInf {s : ℝ≥0 | s ≤ 1 ∧ X s ω = maxProcess X 1 ω} ≤ t ↔
      maxProcess (fun u ω ↦ X (t + u) ω - X t ω) (1 - t) ω ≤ maxProcess X t ω - X t ω := by
  have hZ : Continuous fun u ↦ X (t + u) ω - X t ω := by fun_prop
  obtain ⟨⟨r, hr1, hr⟩, hmax⟩ := isGreatest_maxProcess hX 1
  obtain ⟨⟨s, hst, hs⟩, hmaxt⟩ := isGreatest_maxProcess hX t
  obtain ⟨⟨u, hu, hu'⟩, hmaxZ⟩ := isGreatest_maxProcess
    (X := fun u ω ↦ X (t + u) ω - X t ω) hZ (1 - t)
  simp only [Set.mem_Iic] at hr1 hst hu
  simp only at hr hs hu'
  constructor
  · intro h
    have hcl : IsClosed {s : ℝ≥0 | s ≤ 1 ∧ X s ω = maxProcess X 1 ω} :=
      isClosed_Iic.inter (isClosed_eq hX continuous_const)
    have hmem := hcl.csInf_mem ⟨r, hr1, hr⟩ (OrderBot.bddBelow _)
    have h1 : maxProcess X 1 ω ≤ maxProcess X t ω := hmem.2.symm.trans_le (hmaxt ⟨_, h, rfl⟩)
    have h2 : X (t + u) ω ≤ maxProcess X 1 ω :=
      hmax ⟨t + u, Set.mem_Iic.2 ((add_le_add_right hu t).trans (add_tsub_cancel_of_le ht).le), rfl⟩
    linarith
  · intro h
    rcases le_total r t with hrt | hrt
    · exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨hr1, hr⟩) hrt
    · have h1 : X (t + (r - t)) ω - X t ω ≤ _ :=
        hmaxZ ⟨r - t, Set.mem_Iic.2 (tsub_le_tsub_right hr1 t), rfl⟩
      rw [add_tsub_cancel_of_le hrt] at h1
      have h2 : X s ω ≤ maxProcess X 1 ω := hmax ⟨s, Set.mem_Iic.2 (hst.trans ht), rfl⟩
      exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨hst.trans ht, by linarith⟩) hst

/-- For a continuous path from `0`, the last zero in `[0, 1]` is at least `t` iff there is a zero in
`[t, 1]`. -/
theorem le_sSup_iff_exists_eq_zero (hX : Continuous fun t ↦ X t ω) (h0 : X 0 ω = 0) (t : ℝ≥0) :
    t ≤ sSup {s : ℝ≥0 | s ≤ 1 ∧ X s ω = 0} ↔ ∃ s, t ≤ s ∧ s ≤ 1 ∧ X s ω = 0 := by
  have hb : BddAbove {s : ℝ≥0 | s ≤ 1 ∧ X s ω = 0} := ⟨1, fun s hs ↦ hs.1⟩
  have hcl : IsClosed {s : ℝ≥0 | s ≤ 1 ∧ X s ω = 0} :=
    isClosed_Iic.inter (isClosed_eq hX continuous_const)
  exact ⟨fun h ↦ ⟨_, h, hcl.csSup_mem ⟨0, zero_le, h0⟩ hb⟩, fun ⟨s, hts, hs⟩ ↦ hts.trans (le_csSup hb hs)⟩

/-- A continuous path that is positive at the time `t ≤ 1` has a zero in `[t, 1]` iff the maximal
decrease after `t` is at least its value at `t`. -/
theorem exists_eq_zero_iff_le_maxProcess (hX : Continuous fun t ↦ X t ω) {t : ℝ≥0} (ht : t ≤ 1)
    (hpos : 0 < X t ω) : (∃ s, t ≤ s ∧ s ≤ 1 ∧ X s ω = 0) ↔
      X t ω ≤ maxProcess (fun u ω ↦ -(X (t + u) ω - X t ω)) (1 - t) ω := by
  have hZ : Continuous fun u ↦ -(X (t + u) ω - X t ω) := by fun_prop
  obtain ⟨⟨u, hu, hu'⟩, hmaxZ⟩ := isGreatest_maxProcess
    (X := fun u ω ↦ -(X (t + u) ω - X t ω)) hZ (1 - t)
  simp only [Set.mem_Iic] at hu
  simp only at hu'
  constructor
  · rintro ⟨s, hts, hs1, hs⟩
    have h1 : -(X (t + (s - t)) ω - X t ω) ≤ _ :=
      hmaxZ ⟨s - t, Set.mem_Iic.2 (tsub_le_tsub_right hs1 t), rfl⟩
    rw [add_tsub_cancel_of_le hts, hs] at h1
    linarith
  · intro h
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' (le_self_add : t ≤ t + u) hX.continuousOn
      ⟨by linarith, hpos.le⟩
    exact ⟨s, hs.1, hs.2.trans ((add_le_add_right hu t).trans (add_tsub_cancel_of_le ht).le), hs0⟩

end Paths

/-! ### Joint laws of the maxima before and after a fixed time -/

section Joint

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], Proposition 14.13: the law of the maximum over `[0, t]` is that of `|ξ|`, for
`ξ` centered Gaussian of variance `t`. -/
theorem map_maxProcess_eq_map_abs_gaussianReal (hB : IsBrownianReal B P) (t : ℝ≥0) :
    P.map (maxProcess B t) = (gaussianReal 0 t).map fun x ↦ |x| := by
  obtain ⟨h1, h2⟩ := identDistrib_maxProcess hB t
  rw [(h1.trans h2).map_eq, ← (hB.hasLaw_eval t).map_eq,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hB.aemeasurable t)]
  rfl

/-- The maxima before and after the time `t`, relative to the value at `t`, are independent, and
their laws are those of the absolute values of centered Gaussian variables. -/
theorem map_prodMk_maxProcess_sub (hB : IsBrownianReal B P) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (t h : ℝ≥0) :
    AEMeasurable (fun ω ↦ (maxProcess B t ω - B t ω,
        maxProcess (fun u ω ↦ B (t + u) ω - B t ω) h ω)) P ∧
      P.map (fun ω ↦ (maxProcess B t ω - B t ω, maxProcess (fun u ω ↦ B (t + u) ω - B t ω) h ω)) =
        ((gaussianReal 0 t).map fun x ↦ |x|).prod ((gaussianReal 0 h).map fun x ↦ |x|) := by
  have hmem (n : ℕ) : 0 + min t (TopologicalSpace.denseSeq ℝ≥0 n) ∈ Set.Iic t := by simp
  let g : (Set.Iic t → ℝ) → ℝ := fun p ↦
    (⨆ n : ℕ, p ⟨0 + min t (TopologicalSpace.denseSeq ℝ≥0 n), hmem n⟩) - p ⟨t, le_rfl⟩
  have hg : Measurable g :=
    (Measurable.iSup fun n ↦ measurable_pi_apply (⟨_, hmem n⟩ : Set.Iic t)).sub
      (measurable_pi_apply (⟨t, le_rfl⟩ : Set.Iic t))
  have hind := ((hB.indepFun_shift t).comp (measurable_supOn 0 h) hg).symm
  have e1 : (fun ω ↦ maxProcess B t ω - B t ω) = g ∘ fun ω (s : Set.Iic t) ↦ B s ω := by
    funext ω
    rw [maxProcess_eq_supOn (hBc ω)]
    rfl
  have e2 : maxProcess (fun u ω ↦ B (t + u) ω - B t ω) h =
      supOn 0 h ∘ fun ω u ↦ B (t + u) ω - B t ω := by
    funext ω
    exact maxProcess_eq_supOn (X := fun u ω ↦ B (t + u) ω - B t ω)
      (((hBc ω).comp (by fun_prop)).sub continuous_const) h
  have hU := (identDistrib_maxProcess hB t).2.aemeasurable_fst
  have hV := (identDistrib_maxProcess (hB.shift t) h).1.aemeasurable_fst
  refine ⟨hU.prodMk hV, ?_⟩
  have hind' : IndepFun (fun ω ↦ maxProcess B t ω - B t ω)
      (maxProcess (fun u ω ↦ B (t + u) ω - B t ω) h) P := by
    rw [e1, e2]
    exact hind
  rw [(indepFun_iff_map_prod_eq_prod_map_map hU hV).1 hind',
    map_maxProcess_eq_map_abs_gaussianReal (hB.shift t), ← (identDistrib_maxProcess hB t).1.map_eq,
    map_maxProcess_eq_map_abs_gaussianReal hB]

/-- The maximal increase and the maximal decrease after the time `t` are each independent of the
value at `t`, and their laws are those of the absolute values of centered Gaussian variables. -/
theorem map_prodMk_maxProcess_shift (hB : IsBrownianReal B P) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (t h : ℝ≥0) :
    (AEMeasurable (fun ω ↦ (maxProcess (fun u ω ↦ B (t + u) ω - B t ω) h ω, B t ω)) P ∧
      P.map (fun ω ↦ (maxProcess (fun u ω ↦ B (t + u) ω - B t ω) h ω, B t ω)) =
        ((gaussianReal 0 h).map fun x ↦ |x|).prod (gaussianReal 0 t)) ∧
    AEMeasurable (fun ω ↦ (maxProcess (fun u ω ↦ -(B (t + u) ω - B t ω)) h ω, B t ω)) P ∧
      P.map (fun ω ↦ (maxProcess (fun u ω ↦ -(B (t + u) ω - B t ω)) h ω, B t ω)) =
        ((gaussianReal 0 h).map fun x ↦ |x|).prod (gaussianReal 0 t) := by
  have hc (ω : Ω) : Continuous fun u ↦ B (t + u) ω - B t ω :=
    ((hBc ω).comp (by fun_prop)).sub continuous_const
  have hn : Measurable fun (y : ℝ≥0 → ℝ) (u : ℝ≥0) ↦ -y u :=
    measurable_pi_iff.2 fun u ↦ (measurable_pi_apply u).neg
  have hev : Measurable fun p : Set.Iic t → ℝ ↦ p ⟨t, le_rfl⟩ := measurable_pi_apply _
  have hBn : IsBrownianReal (fun u ω ↦ -(B (t + u) ω - B t ω)) P := (hB.shift t).neg
  have hV := (identDistrib_maxProcess (hB.shift t) h).1.aemeasurable_fst
  have hV' := (identDistrib_maxProcess hBn h).1.aemeasurable_fst
  have e1 : maxProcess (fun u ω ↦ B (t + u) ω - B t ω) h =
      supOn 0 h ∘ fun ω u ↦ B (t + u) ω - B t ω := by
    funext ω
    exact maxProcess_eq_supOn (X := fun u ω ↦ B (t + u) ω - B t ω) (hc ω) h
  have e2 : maxProcess (fun u ω ↦ -(B (t + u) ω - B t ω)) h =
      (supOn 0 h ∘ fun (y : ℝ≥0 → ℝ) (u : ℝ≥0) ↦ -y u) ∘ fun ω u ↦ B (t + u) ω - B t ω := by
    funext ω
    exact maxProcess_eq_supOn (X := fun u ω ↦ -(B (t + u) ω - B t ω)) (hc ω).neg h
  have i1 : IndepFun (maxProcess (fun u ω ↦ B (t + u) ω - B t ω) h) (B t) P := by
    rw [e1]
    exact (hB.indepFun_shift t).comp (measurable_supOn 0 h) hev
  have i2 : IndepFun (maxProcess (fun u ω ↦ -(B (t + u) ω - B t ω)) h) (B t) P := by
    rw [e2]
    exact (hB.indepFun_shift t).comp ((measurable_supOn 0 h).comp hn) hev
  refine ⟨⟨hV.prodMk (hB.aemeasurable t), ?_⟩, hV'.prodMk (hB.aemeasurable t), ?_⟩
  · rw [(indepFun_iff_map_prod_eq_prod_map_map hV (hB.aemeasurable t)).1 i1,
      map_maxProcess_eq_map_abs_gaussianReal (hB.shift t), (hB.hasLaw_eval t).map_eq]
  · rw [(indepFun_iff_map_prod_eq_prod_map_map hV' (hB.aemeasurable t)).1 i2,
      map_maxProcess_eq_map_abs_gaussianReal hBn, (hB.hasLaw_eval t).map_eq]

end Joint

/-! ### 14.16: arcsine laws -/

section Arcsine

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

/-- A variable with values in `[0, 1]` has the arcsine law if its distribution function is that of
the arcsine law on `[0, 1)`. -/
private theorem hasLaw_arcsineLaw_of_Iic {X : Ω → ℝ≥0} (h1 : ∀ ω, X ω ≤ 1)
    (h : ∀ t : ℝ≥0, t < 1 → NullMeasurableSet {ω | X ω ≤ t} P ∧
      P {ω | X ω ≤ t} = arcsineLaw (Set.Iic (t : ℝ))) :
    HasLaw (fun ω ↦ (X ω : ℝ)) arcsineLaw P := by
  have key (t : ℝ) : NullMeasurableSet ((fun ω ↦ (X ω : ℝ)) ⁻¹' Set.Iic t) P ∧
      P ((fun ω ↦ (X ω : ℝ)) ⁻¹' Set.Iic t) = arcsineLaw (Set.Iic t) := by
    rcases lt_or_ge t 0 with ht | ht
    · have e : (fun ω ↦ (X ω : ℝ)) ⁻¹' Set.Iic t = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω ↦ absurd (ht.trans_le (X ω).2) (not_lt.2 hω)
      rw [e, arcsineLaw_Iic_of_neg ht]
      exact ⟨MeasurableSet.empty.nullMeasurableSet, measure_empty⟩
    rcases lt_or_ge t 1 with ht1 | ht1
    · lift t to ℝ≥0 using ht
      exact h t (by exact_mod_cast ht1)
    · have e : (fun ω ↦ (X ω : ℝ)) ⁻¹' Set.Iic t = Set.univ :=
        Set.eq_univ_of_forall fun ω ↦ (NNReal.coe_le_coe.2 (h1 ω)).trans ht1
      rw [e, arcsineLaw_Iic_of_one_le ht1]
      exact ⟨MeasurableSet.univ.nullMeasurableSet, measure_univ⟩
  have hm : AEMeasurable (fun ω ↦ (X ω : ℝ)) P := by
    refine NullMeasurable.aemeasurable ?_
    exact measurable_of_Iic (δ := NullMeasurableSpace Ω P) fun t ↦ (key t).1
  refine ⟨hm, ?_⟩
  have := isProbabilityMeasure_arcsineLaw
  have := (Measure.isProbabilityMeasure_map_iff hm).2 ‹IsProbabilityMeasure P›
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hm measurableSet_Iic, (key t).2]

/-- [kallenberg2021], Theorem 14.16 (Lévy), the time `τ₂`: the first time in `[0, 1]` at which `B`
takes its maximum `M 1` over `[0, 1]` has the arcsine law. Almost surely the set of such times is
nonempty. -/
theorem hasLaw_sInf_eq_maxProcess_arcsineLaw (hB : IsBrownianReal B P) :
    HasLaw (fun ω ↦ ((sInf {t : ℝ≥0 | t ≤ 1 ∧ B t ω = maxProcess B 1 ω} : ℝ≥0) : ℝ)) arcsineLaw P := by
  obtain ⟨Y, hYm, hYc, -, hYB⟩ := exists_continuous_modification hB
  have hY : IsBrownianReal Y P :=
    ⟨hB.toIsPreBrownianReal.congr fun s ↦ hYB.mono fun ω h ↦ (h s).symm, ae_of_all _ hYc⟩
  have hD : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} := measurableSet_le measurable_snd measurable_fst
  refine HasLaw.congr (X := fun ω ↦ ((sInf {t : ℝ≥0 | t ≤ 1 ∧ Y t ω = maxProcess Y 1 ω} : ℝ≥0) : ℝ))
    (hasLaw_arcsineLaw_of_Iic (fun ω ↦ ?_) fun t ht ↦ ?_)
    (hYB.mono fun ω h ↦ by simp only [maxProcess, h])
  · obtain ⟨⟨r, hr1, hr⟩, -⟩ := isGreatest_maxProcess (hYc ω) 1
    exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨hr1, hr⟩) hr1
  · obtain ⟨hm, hmap⟩ := map_prodMk_maxProcess_sub hY hYc t (1 - t)
    simp only [sInf_le_iff_maxProcess_le (hYc _) ht.le]
    refine ⟨hm.nullMeasurable hD, ?_⟩
    rw [← prod_map_abs_gaussianReal_apply ht.le, ← hmap, Measure.map_apply_of_aemeasurable hm hD]
    rfl

private theorem measure_union_of_null {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {s t : Set α}
    (h : μ s = 0) : μ (s ∪ t) = μ t :=
  le_antisymm ((measure_union_le s t).trans (by rw [h, zero_add])) (measure_mono Set.subset_union_right)

/-- For `0 < t ≤ 1`, the probability that a Brownian motion has a zero in `[t, 1]` is the value at
`1 - t` of the distribution function of the arcsine law. -/
theorem measure_exists_eq_zero (hB : IsBrownianReal B P) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    {t : ℝ≥0} (ht0 : t ≠ 0) (ht : t ≤ 1) :
    NullMeasurableSet {ω | ∃ s, t ≤ s ∧ s ≤ 1 ∧ B s ω = 0} P ∧
      P {ω | ∃ s, t ≤ s ∧ s ≤ 1 ∧ B s ω = 0} = arcsineLaw (Set.Iic ((1 - t : ℝ≥0) : ℝ)) := by
  obtain ⟨⟨hm1, hmap1⟩, hm2, hmap2⟩ := map_prodMk_maxProcess_shift hB hBc t (1 - t)
  set V : Ω → ℝ × ℝ := fun ω ↦ (maxProcess (fun u ω ↦ B (t + u) ω - B t ω) (1 - t) ω, B t ω)
  set V' : Ω → ℝ × ℝ := fun ω ↦ (maxProcess (fun u ω ↦ -(B (t + u) ω - B t ω)) (1 - t) ω, B t ω)
  let ρ : Measure (ℝ × ℝ) := ((gaussianReal 0 (1 - t)).map fun x ↦ |x|).prod (gaussianReal 0 t)
  let A₁ : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ p.1}
  let A₂ : Set (ℝ × ℝ) := {p | p.2 < 0 ∧ -p.2 ≤ p.1}
  let N : Set (ℝ × ℝ) := {p | p.2 = 0}
  have hA₁ : MeasurableSet A₁ := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst)
  have hA₂ : MeasurableSet A₂ := (measurableSet_lt measurable_snd measurable_const).inter
    (measurableSet_le measurable_snd.neg measurable_fst)
  have hN : MeasurableSet N := measurableSet_eq_fun measurable_snd measurable_const
  have hset : {ω | ∃ s, t ≤ s ∧ s ≤ 1 ∧ B s ω = 0} = V ⁻¹' N ∪ (V' ⁻¹' A₁ ∪ V ⁻¹' A₂) := by
    ext ω
    change (∃ s, t ≤ s ∧ s ≤ 1 ∧ B s ω = 0) ↔ B t ω = 0 ∨ (0 < B t ω ∧ B t ω ≤ (V' ω).1) ∨
      (B t ω < 0 ∧ -B t ω ≤ (V ω).1)
    rcases lt_trichotomy (B t ω) 0 with h | h | h
    · have h1 := exists_eq_zero_iff_le_maxProcess (X := fun s ω ↦ -B s ω) (hBc ω).neg ht (neg_pos.2 h)
      have e : (fun u ω ↦ -(-B (t + u) ω - -B t ω)) = fun u ω ↦ B (t + u) ω - B t ω := by
        funext u ω
        ring
      rw [e] at h1
      simp only [neg_eq_zero] at h1
      rw [h1]
      simp [h, h.ne, h.not_gt, V]
    · exact iff_of_true ⟨t, le_rfl, ht, h⟩ (Or.inl h)
    · rw [exists_eq_zero_iff_le_maxProcess (hBc ω) ht h]
      simp [h, h.ne', h.not_gt, V']
  have hN0 : ρ N = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) ht0
    have e : N = Set.univ ×ˢ {0} := by
      ext p
      simp [N]
    rw [e, Measure.prod_prod, measure_singleton, mul_zero]
  have hdisj : Disjoint A₁ A₂ := Set.disjoint_left.2 fun p h h' ↦ lt_asymm h.1 h'.1
  have hdisj' : Disjoint (V' ⁻¹' A₁) (V ⁻¹' A₂) := Set.disjoint_left.2 fun ω h h' ↦
    lt_asymm (show 0 < B t ω from h.1) h'.1
  have hS : ρ {p | |p.2| ≤ p.1} = ρ A₁ + ρ A₂ := by
    rw [← measure_union hdisj hA₂, ← measure_union_of_null (t := A₁ ∪ A₂) hN0,
      ← measure_union_of_null (t := {p | |p.2| ≤ p.1}) hN0]
    congr 1
    ext p
    simp only [Set.mem_union, Set.mem_ofPred_eq, N, A₁, A₂]
    rcases lt_trichotomy p.2 0 with h | h | h
    · simp [h, h.ne, h.not_gt, abs_of_neg h]
    · simp [h]
    · simp [h, h.ne', h.not_gt, abs_of_pos h]
  have hS' : ρ {p | |p.2| ≤ p.1} = arcsineLaw (Set.Iic ((1 - t : ℝ≥0) : ℝ)) := by
    have habs : Measurable fun x : ℝ ↦ |x| := by fun_prop
    rw [← prod_map_abs_gaussianReal_apply (tsub_le_self : 1 - t ≤ 1), tsub_tsub_cancel_of_le ht]
    have h1 := Measure.map_prod_map ((gaussianReal 0 (1 - t)).map fun x ↦ |x|) (gaussianReal 0 t)
      measurable_id habs
    rw [Measure.map_id] at h1
    rw [h1, Measure.map_apply (measurable_id.prodMap habs)
      (measurableSet_le measurable_snd measurable_fst)]
    rfl
  rw [hset]
  refine ⟨(hm1.nullMeasurable hN).union ((hm2.nullMeasurable hA₁).union (hm1.nullMeasurable hA₂)), ?_⟩
  have h0 : P (V ⁻¹' N) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hm1 hN, hmap1]
    exact hN0
  rw [measure_union_of_null h0, measure_union₀ (hm1.nullMeasurable hA₂) hdisj'.aedisjoint,
    ← Measure.map_apply_of_aemeasurable hm2 hA₁, ← Measure.map_apply_of_aemeasurable hm1 hA₂, hmap1, hmap2,
    ← hS', hS]

/-- [kallenberg2021], Theorem 14.16 (Lévy), the time `τ₃`: the last zero of `B` in `[0, 1]` has the
arcsine law. Almost surely the set of zeros contains `0`. -/
theorem hasLaw_sSup_eq_zero_arcsineLaw (hB : IsBrownianReal B P) :
    HasLaw (fun ω ↦ ((sSup {t : ℝ≥0 | t ≤ 1 ∧ B t ω = 0} : ℝ≥0) : ℝ)) arcsineLaw P := by
  obtain ⟨Y, hYm, hYc, hY0, hYB⟩ := exists_continuous_modification hB
  have hY : IsBrownianReal Y P :=
    ⟨hB.toIsPreBrownianReal.congr fun s ↦ hYB.mono fun ω h ↦ (h s).symm, ae_of_all _ hYc⟩
  have hle (ω : Ω) : sSup {t : ℝ≥0 | t ≤ 1 ∧ Y t ω = 0} ≤ 1 :=
    csSup_le ⟨0, zero_le, hY0 ω⟩ fun s hs ↦ hs.1
  have h1 : HasLaw (fun ω ↦ ((1 - sSup {t : ℝ≥0 | t ≤ 1 ∧ Y t ω = 0} : ℝ≥0) : ℝ)) arcsineLaw P := by
    refine hasLaw_arcsineLaw_of_Iic (fun ω ↦ tsub_le_self) fun t ht ↦ ?_
    have h2 := measure_exists_eq_zero hY hYc (tsub_pos_of_lt ht).ne' (tsub_le_self : 1 - t ≤ 1)
    rw [tsub_tsub_cancel_of_le ht.le] at h2
    have e : {ω | 1 - sSup {t : ℝ≥0 | t ≤ 1 ∧ Y t ω = 0} ≤ t} =
        {ω | ∃ s, 1 - t ≤ s ∧ s ≤ 1 ∧ Y s ω = 0} := by
      ext ω
      exact (tsub_le_iff_right.trans tsub_le_iff_left.symm).trans
        (le_sSup_iff_exists_eq_zero (hYc ω) (hY0 ω) (1 - t))
    rw [e]
    exact h2
  have h3 : HasLaw (fun x : ℝ ↦ 1 - x) arcsineLaw arcsineLaw :=
    ⟨(measurable_const.sub measurable_id).aemeasurable, map_one_sub_arcsineLaw⟩
  refine (h3.comp h1).congr (hYB.mono fun ω h ↦ ?_)
  simp only [Function.comp_apply, ← h]
  rw [NNReal.coe_sub (hle ω), NNReal.coe_one, sub_sub_cancel]

end Arcsine

end Kallenberg.Internal.Brownian
