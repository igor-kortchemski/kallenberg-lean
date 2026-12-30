/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.ErgodicTheory.ConservativeFeller
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Map

/-! # Auxiliary results: Scaling paths, lifetimes and mixtures

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.BrownianMarks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.LocalTime

/-! ### Scaling of paths and excursion lengths -/

/-- The scaling `S_1` is the identity on paths. -/
private lemma scale_one (u : CadlagPath ℝ) : u.brownianScale 1 = u := by
  ext t
  simp [CadlagPath.brownianScale]

/-- Two successive Brownian scalings with positive factors multiply the factors. -/
theorem scale_mul {r s : ℝ≥0} (hr : 0 < r) (hs : 0 < s) (u : CadlagPath ℝ) :
    (u.brownianScale r).brownianScale s = u.brownianScale (r * s) := by
  ext t
  simp only [CadlagPath.brownianScale]
  have hsq : Real.sqrt (s : ℝ) * Real.sqrt (r : ℝ) = Real.sqrt ((r * s : ℝ≥0) : ℝ) := by
    rw [mul_comm, ← Real.sqrt_mul (NNReal.coe_nonneg r), NNReal.coe_mul]
  have hdiv : t / s / r = t / (r * s) := by
    have hr0 : r ≠ 0 := hr.ne'
    have hs0 : s ≠ 0 := hs.ne'
    field_simp [hr0, hs0]
  rw [hdiv, ← mul_assoc, hsq]

/-- Multiplication of all elements of a set in `[0, ∞]` by a positive finite scalar commutes
with its infimum. -/
private lemma sInf_mul_coe {r : ℝ≥0} (hr : 0 < r) (S : Set ℝ≥0∞) :
    (r : ℝ≥0∞) * sInf S = sInf ((fun x : ℝ≥0∞ ↦ (r : ℝ≥0∞) * x) '' S) := by
  rw [sInf_image, sInf_eq_iInf]
  rw [iInf_subtype', iInf_subtype']
  rw [ENNReal.mul_iInf_of_ne (by exact_mod_cast hr.ne') ENNReal.coe_ne_top]

/-- The positive return times of a scaled path are the images by multiplication by `r` of the
positive return times of the original path. -/
private lemma timesAt_brownianScale {r : ℝ≥0} (hr : 0 < r) (u : CadlagPath ℝ) :
    {t : ℝ≥0 | 0 < t ∧ (u.brownianScale r).1 t = 0} =
      (fun s : ℝ≥0 ↦ r * s) '' {s : ℝ≥0 | 0 < s ∧ u.1 s = 0} := by
  ext t
  constructor
  · rintro ⟨ht0, ht⟩
    have hsqrt : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.2 (NNReal.coe_pos.2 hr)).ne'
    have hu : u.1 (t / r) = 0 := by
      have := ht
      simp only [CadlagPath.brownianScale] at this
      exact (mul_eq_zero.1 this).resolve_left hsqrt
    refine ⟨t / r, ⟨?_, hu⟩, ?_⟩
    · exact div_pos ht0 hr
    · exact mul_div_cancel₀ t hr.ne'
  · rintro ⟨s, ⟨hs0, hs⟩, rfl⟩
    refine ⟨mul_pos hr hs0, ?_⟩
    simp only [CadlagPath.brownianScale]
    have hdiv : r * s / r = s := by
      field_simp [hr.ne']
    rw [hdiv, hs, mul_zero]

/-- Scaling a path by a positive `r` multiplies its excursion length by `r`. -/
private lemma excursionLength_brownianScale_eq {r : ℝ≥0} (hr : 0 < r) (u : CadlagPath ℝ) :
    (u.brownianScale r).excursionLength 0 = r * u.excursionLength 0 := by
  rw [CadlagPath.excursionLength, CadlagPath.excursionLength, gapEnd, gapEnd]
  simp only [CadlagPath.timesAt, Set.mem_ofPred_eq]
  rw [timesAt_brownianScale hr u, Set.image_image]
  have hcoe : (fun x : ℝ≥0 ↦ ((r * x : ℝ≥0) : ℝ≥0∞)) =
      (fun y : ℝ≥0∞ ↦ (r : ℝ≥0∞) * y) ∘ (fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) := by
    funext x
    simp [ENNReal.coe_mul]
  rw [hcoe, Set.image_comp]
  exact (sInf_mul_coe hr _).symm

/-- A positive scaling preserves membership in the space of excursion paths from `0`. -/
private lemma mem_excursionPaths_brownianScale_iff {r : ℝ≥0} (hr : 0 < r) (u : CadlagPath ℝ) :
    u.brownianScale r ∈ excursionPaths 0 ↔ u ∈ excursionPaths 0 := by
  unfold excursionPaths
  simp only [Set.mem_ofPred_eq, excursionLength_brownianScale_eq hr u]
  have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr.ne'
  have hrtop : (r : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hsqrt : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.2 (NNReal.coe_pos.2 hr)).ne'
  constructor
  · rintro ⟨hpos, htail⟩
    refine ⟨(ENNReal.mul_pos_iff.1 hpos).2, ?_⟩
    intro t ht
    have hle : (r : ℝ≥0∞) * u.excursionLength 0 ≤ ((r * t : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_mul]
      gcongr
    have hzero := htail (r * t) hle
    have hdiv : r * t / r = t := by field_simp [hr.ne']
    simp only [CadlagPath.brownianScale, hdiv] at hzero
    exact (mul_eq_zero.1 hzero).resolve_left hsqrt
  · rintro ⟨hpos, htail⟩
    refine ⟨ENNReal.mul_pos_iff.2 ⟨ENNReal.coe_pos.2 hr, hpos⟩, ?_⟩
    intro t ht
    have ht_eq : (t : ℝ≥0∞) = (r : ℝ≥0∞) * ((t / r : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_mul]
      congr 1
      exact (mul_div_cancel₀ t hr.ne').symm
    have hLe : u.excursionLength 0 ≤ ((t / r : ℝ≥0) : ℝ≥0∞) := by
      rw [ht_eq] at ht
      exact (ENNReal.mul_le_mul_iff_right hr0 hrtop).1 ht
    simp only [CadlagPath.brownianScale]
    rw [htail (t / r) hLe, mul_zero]

/-- [kallenberg2021], Theorem 29.15: scaling a path by a positive `r` preserves the excursion
paths from `0`, multiplies their lengths by `r`, and is inverted by scaling by `r⁻¹`. -/
theorem excursionLength_brownianScale {r : ℝ≥0} (hr : 0 < r) (u : CadlagPath ℝ) :
    (u.brownianScale r ∈ excursionPaths 0 ↔ u ∈ excursionPaths 0) ∧
      (u.brownianScale r).excursionLength 0 = r * u.excursionLength 0 ∧ (u.brownianScale r).brownianScale r⁻¹ = u := by
  refine ⟨mem_excursionPaths_brownianScale_iff hr u, excursionLength_brownianScale_eq hr u, ?_⟩
  rw [scale_mul hr (inv_pos.2 hr) u]
  have hmul : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  rw [hmul, scale_one]

/-! ### Measurability of scaling and reflection -/

/-- The uncurried Brownian scaling is jointly measurable in the scale and the path. -/
theorem measurable_scale :
    Measurable (Function.uncurry CadlagPath.brownianScale : ℝ≥0 × CadlagPath ℝ → CadlagPath ℝ) := by
  have heval : Measurable fun q : ℝ≥0 × CadlagPath ℝ ↦ q.2.1 q.1 :=
    (measurable_eval_and_shift_cadlagPath (S := ℝ)).1
  have hcoords : Measurable fun p : ℝ≥0 × CadlagPath ℝ ↦ (p.2.brownianScale p.1).1 := by
    rw [measurable_pi_iff]
    intro t
    change Measurable fun p : ℝ≥0 × CadlagPath ℝ ↦ Real.sqrt (p.1 : ℝ) * p.2.1 (t / p.1)
    have hdiv : Measurable fun p : ℝ≥0 × CadlagPath ℝ ↦ t / p.1 := by fun_prop
    have harg : Measurable fun p : ℝ≥0 × CadlagPath ℝ ↦ (t / p.1, p.2) :=
      hdiv.prodMk measurable_snd
    have heval_at : Measurable fun p : ℝ≥0 × CadlagPath ℝ ↦ p.2.1 (t / p.1) :=
      heval.comp harg
    have hsqrt : Measurable fun p : ℝ≥0 × CadlagPath ℝ ↦ Real.sqrt (p.1 : ℝ) := by fun_prop
    exact hsqrt.mul heval_at
  exact hcoords.subtype_mk

/-- Reflection of real paths is measurable. -/
theorem measurable_reflect : Measurable (CadlagPath.reflect : CadlagPath ℝ → CadlagPath ℝ) := by
  have heval : Measurable fun q : ℝ≥0 × CadlagPath ℝ ↦ q.2.1 q.1 :=
    (measurable_eval_and_shift_cadlagPath (S := ℝ)).1
  have hcoords : Measurable fun u : CadlagPath ℝ ↦ (u.reflect).1 := by
    rw [measurable_pi_iff]
    intro t
    change Measurable fun u : CadlagPath ℝ ↦ -u.1 t
    exact ((heval.comp (measurable_const.prodMk measurable_id))).neg
  exact hcoords.subtype_mk

/-- [kallenberg2021], Theorem 29.15, measurability implicit in formula (7): for an s-finite law
`ρ` on paths, the family `r ↦ ρ ∘ S_r⁻¹` is measurable in the space of measures. -/
theorem measurable_map_brownianScale (ρ : Measure (CadlagPath ℝ)) [SFinite ρ] :
    Measurable fun r : ℝ≥0 ↦ ρ.map (CadlagPath.brownianScale r) := by
  have hscale_r : ∀ r : ℝ≥0, Measurable (CadlagPath.brownianScale r : CadlagPath ℝ → CadlagPath ℝ) :=
    fun r => measurable_scale.comp (measurable_const.prodMk measurable_id)
  apply Measure.measurable_of_measurable_coe
  intro A hA
  let B : Set (ℝ≥0 × CadlagPath ℝ) :=
    (Function.uncurry CadlagPath.brownianScale : ℝ≥0 × CadlagPath ℝ → CadlagPath ℝ) ⁻¹' A
  have hB : MeasurableSet B := measurable_scale hA
  let f : ℝ≥0 × CadlagPath ℝ → ℝ≥0∞ := B.indicator fun _ ↦ 1
  have hf : Measurable f := measurable_const.indicator hB
  have hF : Measurable fun r : ℝ≥0 ↦ ∫⁻ u, f (r, u) ∂ρ :=
    hf.lintegral_prod_right'
  have hgoal : (fun r : ℝ≥0 ↦ ρ.map (CadlagPath.brownianScale r) A) =
      fun r : ℝ≥0 ↦ ρ (CadlagPath.brownianScale r ⁻¹' A) := by
    funext r
    exact Measure.map_apply (hscale_r r) hA
  have hfun : (fun r : ℝ≥0 ↦ ρ (CadlagPath.brownianScale r ⁻¹' A)) =
      fun r : ℝ≥0 ↦ ∫⁻ u, f (r, u) ∂ρ := by
    funext r
    rw [← lintegral_indicator_one (hscale_r r hA)]
    apply lintegral_congr
    intro u
    by_cases hu : u ∈ CadlagPath.brownianScale r ⁻¹' A
    · simp [f, B, Set.indicator, hu]
      exact hu
    · simp [f, B, Set.indicator, hu]
      exact hu
  rw [hgoal, hfun]
  exact hF

/-! ### The Brownian scale mixture as a pushforward of a product -/

/-- [kallenberg2021], Theorem 29.15, formula (7): the Brownian scale mixture of an s-finite law
`ρ` is the image of the product of `ρ` with the length density by the uncurried scaling map. -/
theorem mixture_map (ρ : Measure (CadlagPath ℝ)) [SFinite ρ] :
    brownianScaleMixture ρ =
      (((lebesgueNNReal.withDensity fun r : ℝ≥0 ↦
          ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * (r : ℝ) ^ (-(3 / 2) : ℝ))).prod ρ).map
        (Function.uncurry CadlagPath.brownianScale)) := by
  let d : ℝ≥0 → ℝ≥0∞ := fun r => ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * (r : ℝ) ^ (-(3 / 2) : ℝ))
  let m : Measure ℝ≥0 := lebesgueNNReal.withDensity d
  have hscale_r : ∀ r : ℝ≥0, Measurable (CadlagPath.brownianScale r : CadlagPath ℝ → CadlagPath ℝ) :=
    fun r => measurable_scale.comp (measurable_const.prodMk measurable_id)
  have hfam : Measurable fun r : ℝ≥0 ↦ ρ.map (CadlagPath.brownianScale r) :=
    measurable_map_brownianScale ρ
  apply Measure.ext
  intro A hA
  calc
    brownianScaleMixture ρ A
        = ∫⁻ r, ρ (CadlagPath.brownianScale r ⁻¹' A) ∂m := by
          dsimp [m]
          rw [brownianScaleMixture, Measure.bind_apply hA hfam.aemeasurable]
          apply lintegral_congr
          intro r
          exact Measure.map_apply (hscale_r r) hA
    _ = (m.prod ρ)
          ((Function.uncurry CadlagPath.brownianScale : ℝ≥0 × CadlagPath ℝ → CadlagPath ℝ) ⁻¹' A) := by
          rw [Measure.prod_apply (μ := m) (ν := ρ) (measurable_scale hA)]
          apply lintegral_congr
          intro r
          rfl
    _ = ((m.prod ρ).map
          (Function.uncurry CadlagPath.brownianScale : ℝ≥0 × CadlagPath ℝ → CadlagPath ℝ)) A := by
          exact (Measure.map_apply measurable_scale hA).symm

/-- [kallenberg2021], Theorem 29.15, formula (7): the value of the Brownian scale mixture of an
s-finite law `ρ` on a measurable set `A` is the integral of the scaled masses against the length
density, with the constant `(2 π)^{-1/2}`. -/
theorem brownianScaleMixture_apply (ρ : Measure (CadlagPath ℝ)) [SFinite ρ] {A : Set (CadlagPath ℝ)} (hA : MeasurableSet A) :
    brownianScaleMixture ρ A =
      ENNReal.ofReal (√(2 * Real.pi))⁻¹ * ∫⁻ r, ρ (CadlagPath.brownianScale r ⁻¹' A) * ENNReal.ofReal ((r : ℝ) ^ (-(3 / 2) : ℝ)) ∂lebesgueNNReal := by
  let d : ℝ≥0 → ℝ≥0∞ := fun r => ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * (r : ℝ) ^ (-(3 / 2) : ℝ))
  have hd : Measurable d := by fun_prop
  have hscale_r : ∀ r : ℝ≥0, Measurable (CadlagPath.brownianScale r : CadlagPath ℝ → CadlagPath ℝ) :=
    fun r => measurable_scale.comp (measurable_const.prodMk measurable_id)
  have hfam : Measurable fun r : ℝ≥0 ↦ ρ.map (CadlagPath.brownianScale r) :=
    measurable_map_brownianScale ρ
  have hpre : Measurable fun r : ℝ≥0 ↦ ρ (CadlagPath.brownianScale r ⁻¹' A) := by
    have h1 : Measurable fun r : ℝ≥0 ↦ (ρ.map (CadlagPath.brownianScale r)) A :=
      (Measure.measurable_coe hA).comp hfam
    have hpre_eq : (fun r : ℝ≥0 ↦ ρ (CadlagPath.brownianScale r ⁻¹' A)) =
        fun r : ℝ≥0 ↦ (ρ.map (CadlagPath.brownianScale r)) A := by
      funext r
      exact (Measure.map_apply (hscale_r r) hA).symm
    rw [hpre_eq]
    exact h1
  have hC : 0 ≤ (√(2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  calc
    brownianScaleMixture ρ A
        = ∫⁻ r, ρ (CadlagPath.brownianScale r ⁻¹' A) ∂(lebesgueNNReal.withDensity d) := by
          rw [brownianScaleMixture, Measure.bind_apply hA hfam.aemeasurable]
          apply lintegral_congr
          intro r
          exact Measure.map_apply (hscale_r r) hA
    _ = ∫⁻ r, d r * ρ (CadlagPath.brownianScale r ⁻¹' A) ∂lebesgueNNReal := by
          exact lintegral_withDensity_eq_lintegral_mul lebesgueNNReal hd hpre
    _ = ∫⁻ r, ENNReal.ofReal (√(2 * Real.pi))⁻¹ *
          (ρ (CadlagPath.brownianScale r ⁻¹' A) * ENNReal.ofReal ((r : ℝ) ^ (-(3 / 2) : ℝ))) ∂lebesgueNNReal := by
          apply lintegral_congr
          intro r
          dsimp [d]
          rw [ENNReal.ofReal_mul hC, mul_assoc, mul_comm (ENNReal.ofReal ((r : ℝ) ^ (-(3 / 2) : ℝ)))]
    _ = ENNReal.ofReal (√(2 * Real.pi))⁻¹ *
          ∫⁻ r, ρ (CadlagPath.brownianScale r ⁻¹' A) * ENNReal.ofReal ((r : ℝ) ^ (-(3 / 2) : ℝ)) ∂lebesgueNNReal := by
          rw [lintegral_const_mul]
          exact hpre.mul (by fun_prop)

end Kallenberg.Internal.LocalTime
