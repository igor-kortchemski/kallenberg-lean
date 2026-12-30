/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.BridgeDefinitions
public import Kallenberg.RandomWalk.Definitions
import Kallenberg.Internal.RandomWalk.Occupation
import Kallenberg.Internal.RandomWalk.Walks
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.CharacteristicFunction

/-! # Auxiliary results ([kallenberg2021], 12.4 to 12.7)

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.RecurrenceCriteria`.

Let `μ` be the step law of the walk `X`. By 12.5, for a finite measure `ν` with `0 ≤ re ν̂`, the
integral of `re (1 / (1 - r μ̂))` for `ν` is `∑ r ^ n E re ν̂ (X n)`. Two measures `ν` are used.

* The self-convolution of Lebesgue measure on the ball of radius `ε / 2`. It is carried by the ball
  of radius `ε`, with a bounded density, and its transform is nonnegative, and positive near `0`.
* The gaussian measure. Its density is bounded below on each ball, and its transform is gaussian.
  The walk is recurrent iff `∑ E exp (- |X n| ^ 2 / 2)` is infinite, by 12.1 and the growth estimate
  12.3.

The gaussian measure also gives 12.6, by comparison of `∫ μ̂ ^ (2 n)` with `∫ |μ̂| ^ (2 n)`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

-- These results keep all the binders of the main statements, also those that a proof does not use.
set_option linter.unusedSectionVars false

namespace Kallenberg.Internal.RandomWalk

/-! ### Pointwise estimates -/

section Pointwise

private lemma one_sub_le_re {z : ℂ} (hz : ‖z‖ ≤ 1) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    1 - r ≤ (1 - r * z).re := by
  have h1 := (abs_le.1 ((Complex.abs_re_le_norm z).trans hz)).2
  have h2 : (1 - (r : ℂ) * z).re = 1 - r * z.re := by simp
  rw [h2]
  nlinarith [hr.1]

private lemma re_one_div_nonneg {w : ℂ} (hw : 0 ≤ w.re) : 0 ≤ (1 / w).re := by
  rw [one_div, Complex.inv_re]
  exact div_nonneg hw (Complex.normSq_nonneg w)

private lemma re_one_div_le {w : ℂ} (hw : 0 < w.re) : (1 / w).re ≤ 1 / w.re := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply]
  have h : 0 < w.re * w.re + w.im * w.im := by nlinarith [mul_self_nonneg w.im, mul_pos hw hw]
  rw [div_le_div_iff₀ h hw]
  nlinarith [mul_self_nonneg w.im]

private lemma re_one_div_one_sub_mul_mem_Icc {z : ℂ} (hz : ‖z‖ ≤ 1) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (1 / (1 - r * z)).re ∈ Set.Icc 0 (1 / (1 - r)) := by
  have h1 := one_sub_le_re hz hr
  have h2 : 0 < 1 - r := sub_pos.2 hr.2
  exact ⟨re_one_div_nonneg (h2.le.trans h1),
    (re_one_div_le (h2.trans_le h1)).trans (one_div_le_one_div_of_le h2 h1)⟩

/-- The comparison of the integrands of 12.4 and 12.7 (ii). -/
private lemma ofReal_re_one_div_le {z : ℂ} (hz : ‖z‖ ≤ 1) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (1 / (1 - r * z)).re ≤ 2 * (ENNReal.ofReal (1 - z.re))⁻¹ := by
  have hx := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  rcases hx.2.eq_or_lt with h | h
  · simp [h]
  have h0 : 0 < 1 - z.re := sub_pos.2 h
  have h1 : 0 < (1 - (r : ℂ) * z).re := (sub_pos.2 hr.2).trans_le (one_sub_le_re hz hr)
  have h2 : (1 - (r : ℂ) * z).re = 1 - r * z.re := by simp
  rw [← ENNReal.ofReal_inv_of_pos h0, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ((re_one_div_le h1).trans ?_)
  rw [h2] at h1 ⊢
  rw [← div_eq_mul_inv, div_le_div_iff₀ h1 h0]
  nlinarith [hr.1, hr.2, mul_nonneg hr.1.le (neg_le_iff_add_nonneg.1 hx.1),
    mul_nonneg (sub_pos.2 hr.2).le h0.le]

/-- Check of `extendedReInv`: at `1 - z`, with `|z| ≤ 1`, it is the limit of the real part of
`1 / (1 - r z)` as `r` increases to `1`, also for `z = 1`. -/
theorem tendsto_ofReal_re_one_div_one_sub_mul {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Tendsto (fun r : ℝ ↦ ENNReal.ofReal (1 / (1 - r * z)).re) (𝓝[<] 1) (𝓝 (extendedReInv (1 - z))) := by
  by_cases h : z = 1
  · subst h
    rw [extendedReInv, ite_eq_left (sub_self 1), ENNReal.tendsto_ofReal_nhds_top]
    have h1 : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 1) (𝓝 (1 - 1)) :=
          tendsto_const_nhds.sub tendsto_id
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr using sub_pos.2 hr
    refine (tendsto_inv_nhdsGT_zero.comp h1).congr fun r ↦ ?_
    have : (1 / (1 - (r : ℂ) * 1)) = (((1 - r)⁻¹ : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
    rfl
  · have h0 : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    rw [extendedReInv, ite_eq_right h0]
    refine ENNReal.tendsto_ofReal ?_
    have hc : ContinuousAt (fun r : ℝ ↦ (1 / (1 - (r : ℂ) * z)).re) 1 := by
      refine Complex.continuous_re.continuousAt.comp (f := fun r : ℝ ↦ 1 / (1 - (r : ℂ) * z)) ?_
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using h0)
    have h2 := hc.tendsto
    simp only [Complex.ofReal_one, one_mul] at h2
    exact h2.mono_left nhdsWithin_le_nhds

/-- For a real number `z ≤ 1`, the extended value of `1 / (1 - z)`. -/
private lemma extendedReInv_one_sub_of_im_eq_zero {z : ℂ} (hz : ‖z‖ ≤ 1) (him : z.im = 0) :
    extendedReInv (1 - z) = (ENNReal.ofReal (1 - z.re))⁻¹ := by
  have hx := (abs_le.1 ((Complex.abs_re_le_norm z).trans hz)).2
  have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
  by_cases h : z = 1
  · subst h; simp [extendedReInv]
  · have h1 : z.re < 1 := lt_of_le_of_ne hx fun h' ↦ h (by rw [hz', h']; simp)
    rw [extendedReInv, ite_eq_right (sub_ne_zero.2 (Ne.symm h)), ← ENNReal.ofReal_inv_of_pos (sub_pos.2 h1)]
    congr 1
    have : 1 / (1 - z) = (((1 - z.re)⁻¹ : ℝ) : ℂ) := by rw [hz']; push_cast; simp
    rw [this, Complex.ofReal_re]

end Pointwise

/-! ### Characteristic functions -/

section CharFun

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_charFun (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (charFun μ) ν :=
  Integrable.of_bound measurable_charFun.aestronglyMeasurable _ (ae_of_all _ norm_charFun_le)

/-- [kallenberg2021], Lemma 12.5, for finite measures. -/
private lemma integral_charFun_comm_of_isFiniteMeasure (μ ν : Measure E) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : ∫ t, charFun μ t ∂ν = ∫ t, charFun ν t ∂μ := by
  simp_rw [charFun_apply]
  rw [integral_integral_swap]
  · simp_rw [real_inner_comm]
  · refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun p ↦ ?_)
    exact (Complex.norm_exp_ofReal_mul_I _).le

/-- [kallenberg2021], Lemma 12.5: `∫ μ̂ dν = ∫ ν̂ dμ` for two probability measures. Both integrands
are integrable. -/
theorem integral_charFun_comm (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Integrable (charFun μ) ν ∧ Integrable (charFun ν) μ ∧ ∫ t, charFun μ t ∂ν = ∫ t, charFun ν t ∂μ :=
  ⟨integrable_charFun μ ν, integrable_charFun ν μ, integral_charFun_comm_of_isFiniteMeasure μ ν⟩

private lemma charFun_map_neg (μ : Measure E) (t : E) :
    charFun (μ.map fun x ↦ -x) t = (starRingEnd ℂ) (charFun μ t) := by
  have h := charFun_map_smul (μ := μ) (-1) t
  simp only [neg_smul, one_smul] at h
  rw [h, charFun_neg]

private lemma charFun_im_eq_zero_of_map_neg {μ : Measure E} (h : μ.map (fun x ↦ -x) = μ) (t : E) :
    (charFun μ t).im = 0 := by
  have h1 := charFun_map_neg μ t
  rw [h] at h1
  exact Complex.conj_eq_iff_im.1 h1.symm

/-- Check for the integrand of [kallenberg2021], formula (1): for `0 < r < 1`, the real part of
`1 / (1 - r μ̂)` is nonnegative and at most `1 / (1 - r)`. So its integral over a ball is finite for
each `r`, and `ENNReal.ofReal` loses nothing. -/
theorem re_one_div_one_sub_mul_charFun_mem_Icc (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (t : E) :
    (1 / (1 - r * charFun μ t)).re ∈ Set.Icc 0 (1 / (1 - r)) :=
  re_one_div_one_sub_mul_mem_Icc (norm_charFun_le_one t) hr

private lemma measurable_re_one_div (μ : Measure E) [IsProbabilityMeasure μ] (r : ℝ) :
    Measurable fun t ↦ (1 / (1 - r * charFun μ t)).re :=
  Complex.measurable_re.comp
    (measurable_const.div (measurable_const.sub (measurable_const.mul measurable_charFun)))

/-- Check for [kallenberg2021], formula (1): the integral in `[0, ∞]` is the ordinary integral. -/
theorem lintegral_re_one_div_eq_ofReal_integral (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (ε : ℝ) :
    ∫⁻ t in Metric.ball (0 : E) ε, ENNReal.ofReal (1 / (1 - r * charFun μ t)).re =
      ENNReal.ofReal (∫ t in Metric.ball (0 : E) ε, (1 / (1 - r * charFun μ t)).re) := by
  have hm (t : E) := re_one_div_one_sub_mul_charFun_mem_Icc μ hr t
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E) ε)) := ⟨by simpa using measure_ball_lt_top⟩
  refine (ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun t ↦ (hm t).1)).symm
  refine Integrable.of_bound (measurable_re_one_div μ r).aestronglyMeasurable (1 / (1 - r))
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (hm t).1]
  exact (hm t).2

private lemma ae_exp_eq_one {μ : Measure E} [IsProbabilityMeasure μ] {t : E} (h : charFun μ t = 1) :
    ∀ᵐ x ∂μ, Complex.exp (inner ℝ x t * Complex.I) = 1 := by
  have hn (x : E) : ‖Complex.exp (inner ℝ x t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hi : Integrable (fun x : E ↦ Complex.exp (inner ℝ x t * Complex.I)) μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun x ↦ (hn x).le)
  have h1 : ∫ x, (1 - (Complex.exp (inner ℝ x t * Complex.I)).re) ∂μ = 0 := by
    have h2 : ∫ x, (Complex.exp (inner ℝ x t * Complex.I)).re ∂μ = 1 := by
      have := integral_re hi
      rw [← charFun_apply, h] at this
      simpa using this
    refine (integral_sub (integrable_const (1 : ℝ)) hi.re).trans ?_
    change _ - ∫ x, (Complex.exp (inner ℝ x t * Complex.I)).re ∂μ = 0
    rw [h2]
    simp
  have h0 (x : E) : 0 ≤ 1 - (Complex.exp (inner ℝ x t * Complex.I)).re :=
    sub_nonneg.2 ((Complex.re_le_norm _).trans (hn x).le)
  have h3 := (integral_eq_zero_iff_of_nonneg h0 ((integrable_const _).sub hi.re)).1 h1
  filter_upwards [h3] with x hx
  have hre : (Complex.exp (inner ℝ x t * Complex.I)).re = 1 := by
    have : 1 - (Complex.exp (inner ℝ x t * Complex.I)).re = 0 := hx
    linarith
  have hsq := Complex.sq_norm (Complex.exp (inner ℝ x t * Complex.I))
  rw [hn, Complex.normSq_apply, hre] at hsq
  exact Complex.ext hre (by simpa using hsq)

/-- The set where the characteristic function is `1` has Lebesgue measure `0`, except for the walk
that stays at `0`, where it is the whole space. So the value of the integrands of 12.7 on this set
only matters for that walk. -/
theorem volume_charFun_eq_one_eq_zero_iff (μ : Measure E) [IsProbabilityMeasure μ] :
    volume {t : E | charFun μ t = 1} = 0 ↔ μ ≠ Measure.dirac 0 := by
  constructor
  · rintro h rfl
    have h1 : {t : E | charFun (Measure.dirac (0 : E)) t = 1} = Set.univ := by ext t; simp
    rw [h1] at h
    exact (isOpen_univ.measure_pos volume Set.univ_nonempty).ne' h
  · intro hμ
    by_contra h0
    refine hμ (Measure.ext_of_charFun ?_)
    let G : AddSubgroup E := AddSubgroup.ofSub {t : E | charFun μ t = 1} ⟨0, by simp⟩ (by
      intro s hs t ht
      change charFun μ (s + -t) = 1
      rw [charFun_apply, integral_congr_ae (g := fun _ ↦ (1 : ℂ))]
      · simp
      filter_upwards [ae_exp_eq_one hs, ae_exp_eq_one ht] with x h1 h2
      rw [inner_add_right, inner_neg_right, Complex.ofReal_add, Complex.ofReal_neg, add_mul, neg_mul,
        Complex.exp_add, Complex.exp_neg, h1, h2]
      simp)
    have hG (t : E) : t ∈ G ↔ charFun μ t = 1 := Iff.rfl
    have hnhds := Measure.sub_mem_nhds_zero_of_addHaar_pos volume {t : E | charFun μ t = 1}
      (measurableSet_eq_fun measurable_charFun measurable_const) (pos_iff_ne_zero.2 h0)
    have hG0 : (G : Set E) ∈ 𝓝 (0 : E) := by
      refine mem_of_superset hnhds ?_
      rintro _ ⟨s, hs, t, ht, rfl⟩
      exact G.sub_mem hs ht
    ext t
    rw [charFun_dirac, inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, ← hG]
    have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • t) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const t
      simpa using this
    obtain ⟨n, hn⟩ := (ht.eventually hG0).exists
    have h2 := G.nsmul_mem (show ((n : ℝ) + 1)⁻¹ • t ∈ G from hn) (n + 1)
    rwa [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_add, Nat.cast_one,
      mul_inv_cancel₀ (by positivity), one_smul] at h2

/-- Check of the conventions in 12.7: for the walk that stays at `0`, which is recurrent, both
integrals are infinite. So part (i) applies to it and part (ii) does not. -/
theorem lintegral_charFun_dirac_zero_eq_top {ε : ℝ} (hε : 0 < ε) :
    (∫⁻ t in Metric.ball (0 : E) ε, extendedReInv (1 - charFun (Measure.dirac (0 : E)) t)) = ∞ ∧
      (∫⁻ t in Metric.ball (0 : E) ε,
        (ENNReal.ofReal (1 - (charFun (Measure.dirac (0 : E)) t).re))⁻¹) = ∞ := by
  have h := (Metric.measure_ball_pos volume (0 : E) hε).ne'
  constructor <;> simp [extendedReInv, ENNReal.top_mul h]

end CharFun

/-! ### Two test measures -/

section TestMeasures

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A test measure carried by the ball of radius `ε`, with a bounded density and a nonnegative
transform. -/
private lemma exists_measure_ball {ε : ℝ} (hε : 0 < ε) :
    ∃ (ν : Measure E) (C : ℝ≥0∞) (c δ : ℝ), IsFiniteMeasure ν ∧ C ≠ ∞ ∧ 0 < c ∧ 0 < δ ∧
      (∀ x, 0 ≤ (charFun ν x).re) ∧ (∀ x, ‖x‖ < δ → c ≤ (charFun ν x).re) ∧
      ∀ f : E → ℝ≥0∞, Measurable f → ∫⁻ t, f t ∂ν ≤ C * ∫⁻ t in Metric.ball 0 ε, f t := by
  have hB : MeasurableSet (Metric.ball (0 : E) (ε / 2)) := Metric.isOpen_ball.measurableSet
  have hB' : MeasurableSet (Metric.ball (0 : E) ε) := Metric.isOpen_ball.measurableSet
  let u : Measure E := volume.restrict (Metric.ball 0 (ε / 2))
  have hu : IsFiniteMeasure u := ⟨by simpa [u] using measure_ball_lt_top⟩
  have hneg : u.map (fun x ↦ -x) = u := by
    have h := (Measure.measurePreserving_neg (volume : Measure E)).restrict_preimage hB
    have h' : Neg.neg ⁻¹' Metric.ball (0 : E) (ε / 2) = Metric.ball 0 (ε / 2) := by ext x; simp
    rw [h'] at h
    exact h.map_eq
  have him := charFun_im_eq_zero_of_map_neg hneg
  have hre (x : E) : (charFun (u ∗ u) x).re = (charFun u x).re ^ 2 := by
    rw [charFun_conv, Complex.mul_re, him]; ring
  have h0 : 0 < (charFun (u ∗ u) 0).re := by
    rw [hre, charFun_zero, Complex.ofReal_re]
    refine pow_pos (ENNReal.toReal_pos ?_ (measure_ne_top _ _)) 2
    simpa [u] using (Metric.measure_ball_pos volume (0 : E) (half_pos hε)).ne'
  have hc : Continuous fun x ↦ (charFun (u ∗ u) x).re := Complex.continuous_re.comp continuous_charFun
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1
    ((hc.tendsto 0).eventually (lt_mem_nhds (half_lt_self h0)))
  refine ⟨u ∗ u, volume (Metric.ball (0 : E) (ε / 2)), (charFun (u ∗ u) 0).re / 2, δ, inferInstance,
    measure_ball_lt_top.ne, half_pos h0, hδ, fun x ↦ by rw [hre]; positivity,
    fun x hx ↦ (hδ' (by simpa using hx)).le, fun f hf ↦ ?_⟩
  rw [Measure.lintegral_conv hf]
  have key (x : E) (hx : x ∈ Metric.ball (0 : E) (ε / 2)) :
      ∫⁻ y, f (x + y) ∂u ≤ ∫⁻ t in Metric.ball 0 ε, f t := by
    rw [← lintegral_indicator hB', ← lintegral_add_left_eq_self (μ := volume) _ x,
      ← lintegral_indicator hB]
    refine lintegral_mono fun y ↦ ?_
    by_cases hy : y ∈ Metric.ball (0 : E) (ε / 2)
    · have hxy : x + y ∈ Metric.ball (0 : E) ε := by
        rw [mem_ball_zero_iff] at hx hy ⊢
        linarith [norm_add_le x y]
      simp [Set.indicator_of_mem hy, Set.indicator_of_mem hxy]
    · simp [Set.indicator_of_notMem hy]
  calc ∫⁻ x, ∫⁻ y, f (x + y) ∂u ∂u ≤ ∫⁻ _, (∫⁻ t in Metric.ball 0 ε, f t) ∂u :=
        setLIntegral_mono measurable_const key
    _ = _ := by rw [lintegral_const, mul_comm]; simp [u]

/-- The gaussian test measure. -/
private lemma exists_measure_gaussian :
    ∃ (γ : Measure E) (K : ℝ), IsFiniteMeasure γ ∧ 0 < K ∧
      (∀ x, charFun γ x = ((K * Real.exp (-(‖x‖ ^ 2 / 2)) : ℝ) : ℂ)) ∧
      ∀ R : ℝ, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : E → ℝ≥0∞, Measurable f →
        ∫⁻ t in Metric.ball 0 R, f t ≤ C * ∫⁻ t, f t ∂γ := by
  have hm : Measurable fun v : E ↦ ENNReal.ofReal (Real.exp (-(‖v‖ ^ 2 / 2))) := by fun_prop
  let γ : Measure E := volume.withDensity fun v ↦ ENNReal.ofReal (Real.exp (-(‖v‖ ^ 2 / 2)))
  have hi : Integrable (fun v : E ↦ Real.exp (-(‖v‖ ^ 2 / 2))) := by
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (b := 1 / 2) (by norm_num)
    have h' : (fun v : E ↦ Real.exp (-(‖v‖ ^ 2 / 2))) = fun v : E ↦ Real.exp (-(1 / 2) * ‖v‖ ^ 2) := by
      funext v; congr 1; ring
    rw [h']
    refine Integrable.of_integral_ne_zero ?_
    rw [h]
    positivity
  have hγ : IsFiniteMeasure γ := isFiniteMeasure_withDensity_ofReal hi.2
  refine ⟨γ, (Real.pi / (1 / 2)) ^ (Module.finrank ℝ E / 2 : ℝ), hγ, by positivity, fun x ↦ ?_, fun R ↦ ?_⟩
  · have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) (b := ((1 / 2 : ℝ) : ℂ)) (by simp)
      Complex.I x
    rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ by simp)]
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (by positivity)]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun v ↦ ?_)) (h.trans ?_)
    · simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, Complex.ofReal_exp]
      rw [← Complex.exp_add, real_inner_comm]
      congr 1
      push_cast
      ring
    · rw [Complex.ofReal_exp]
      congr 2
      · push_cast; ring
      · push_cast; ring
      · push_cast; rw [Complex.I_sq]; ring
  · refine ⟨ENNReal.ofReal (Real.exp (R ^ 2 / 2)), ENNReal.ofReal_ne_top, fun f hf ↦ ?_⟩
    rw [lintegral_withDensity_eq_lintegral_mul _ hm hf, ← lintegral_const_mul _ (hm.mul hf),
      ← lintegral_indicator Metric.isOpen_ball.measurableSet]
    refine lintegral_mono fun v ↦ ?_
    by_cases hv : v ∈ Metric.ball (0 : E) R
    swap
    · simp [Set.indicator_of_notMem hv]
    rw [Set.indicator_of_mem hv]
    rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine le_mul_of_one_le_left zero_le ?_
    rw [ENNReal.one_le_ofReal, Real.one_le_exp_iff]
    have h1 : ‖v‖ < R := mem_ball_zero_iff.1 hv
    nlinarith [norm_nonneg v]

end TestMeasures

/-! ### The transform of a random walk -/

section Walk

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E}

private lemma aemeasurable_walk (hX : IsRandomWalk X P) (n : ℕ) : AEMeasurable (X n) P := by
  refine (Finset.aemeasurable_fun_sum (Finset.range n)
    fun k _ ↦ (hX.identDistrib_step k).aemeasurable_fst).congr ?_
  filter_upwards [ae_eq_sum_steps hX] with ω h using (h n).symm

private lemma isProbabilityMeasure_of_hasLaw {μ : Measure E} {Y : Ω → E} (hμ : HasLaw Y μ P) :
    IsProbabilityMeasure μ := by
  rw [← hμ.map_eq]
  exact (Measure.isProbabilityMeasure_map_iff hμ.aemeasurable).2 inferInstance

/-- The transform of the law of `X n` is `μ̂ ^ n`. -/
private lemma charFun_map_walk {μ : Measure E} (hX : IsRandomWalk X P) (hμ : HasLaw (X 1) μ P) (n : ℕ)
    (t : E) : charFun (P.map (X n)) t = charFun μ t ^ n := by
  have h1 : X n =ᵐ[P] fun ω ↦ ∑ k ∈ Finset.range n, (X (k + 1) ω - X k ω) := by
    filter_upwards [ae_eq_sum_steps hX] with ω h using h n
  have h2 (k : ℕ) : P.map (fun ω ↦ X (k + 1) ω - X k ω) = μ := by
    rw [(hX.identDistrib_step k).map_eq, ← hμ.map_eq]
    refine Measure.map_congr ?_
    filter_upwards [hX.zero_ae] with ω h
    rw [h, sub_zero]
  rw [Measure.map_congr h1, (iIndepFun_iff_finset.mp hX.iIndepFun_step
    (Finset.range n)).charFun_map_fun_finsetSum_eq_prod
      fun k _ ↦ (hX.identDistrib_step k).aemeasurable_fst, Finset.prod_apply]
  simp_rw [h2]
  simp

/-- 12.5 for the law of `X n` and a finite measure `ν`. -/
private lemma re_integral_charFun_pow {μ : Measure E} (hX : IsRandomWalk X P) (hμ : HasLaw (X 1) μ P)
    (ν : Measure E) [IsFiniteMeasure ν] (n : ℕ) :
    (∫ t, charFun μ t ^ n ∂ν).re = ∫ x, (charFun ν x).re ∂(P.map (X n)) := by
  have : IsProbabilityMeasure (P.map (X n)) :=
    (Measure.isProbabilityMeasure_map_iff (aemeasurable_walk hX n)).2 inferInstance
  have h1 : ∫ t, charFun μ t ^ n ∂ν = ∫ x, charFun ν x ∂(P.map (X n)) := by
    rw [← integral_charFun_comm_of_isFiniteMeasure]
    exact integral_congr_ae (ae_of_all _ fun t ↦ (charFun_map_walk hX hμ n t).symm)
  rw [h1]
  exact (integral_re (integrable_charFun ν (P.map (X n)))).symm

private lemma lintegral_ofReal_charFun_walk {μ : Measure E} (hX : IsRandomWalk X P)
    (hμ : HasLaw (X 1) μ P) (ν : Measure E) [IsFiniteMeasure ν] (hν : ∀ x, 0 ≤ (charFun ν x).re) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (charFun ν (X n ω)).re ∂P = ENNReal.ofReal (∫ t, charFun μ t ^ n ∂ν).re := by
  have hm := aemeasurable_walk hX n
  have : IsProbabilityMeasure (P.map (X n)) :=
    (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  have hme : Measurable fun x ↦ ENNReal.ofReal (charFun ν x).re :=
    (Complex.measurable_re.comp measurable_charFun).ennreal_ofReal
  rw [re_integral_charFun_pow hX hμ, ← lintegral_map' hme.aemeasurable hm]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_charFun ν (P.map (X n))).re (ae_of_all _ hν)).symm

/-- The integral of `re (1 / (1 - r μ̂))` for a finite measure `ν` with `0 ≤ re ν̂`. -/
private lemma lintegral_re_one_div_eq_tsum {μ : Measure E} (hX : IsRandomWalk X P)
    (hμ : HasLaw (X 1) μ P) (ν : Measure E) [IsFiniteMeasure ν] (hν : ∀ x, 0 ≤ (charFun ν x).re)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∫⁻ t, ENNReal.ofReal (1 / (1 - r * charFun μ t)).re ∂ν =
      ∑' n, ENNReal.ofReal (r ^ n) * ∫⁻ ω, ENNReal.ofReal (charFun ν (X n ω)).re ∂P := by
  have hμp := isProbabilityMeasure_of_hasLaw hμ
  simp_rw [lintegral_ofReal_charFun_walk hX hμ ν hν, ← ENNReal.ofReal_mul (pow_nonneg hr.1.le _)]
  let F : ℕ → E → ℂ := fun n t ↦ (r * charFun μ t) ^ n
  have hle (t : E) : ‖(r : ℂ) * charFun μ t‖ ≤ r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact mul_le_of_le_one_right hr.1.le (norm_charFun_le_one t)
  have hFn (n : ℕ) (t : E) : ‖F n t‖ ≤ r ^ n := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hle t) n
  have hFi (n : ℕ) : Integrable (F n) ν :=
    Integrable.of_bound ((measurable_const.mul measurable_charFun).pow_const n).aestronglyMeasurable
      (r ^ n) (ae_of_all _ (hFn n))
  have hs : Summable fun n ↦ ∫ t, ‖F n t‖ ∂ν := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one hr.1.le hr.2).mul_left (ν.real Set.univ))
    calc ∫ t, ‖F n t‖ ∂ν ≤ ∫ _, r ^ n ∂ν := integral_mono (hFi n).norm (integrable_const _) (hFn n)
      _ = ν.real Set.univ * r ^ n := by simp
  have h := hasSum_integral_of_summable_integral_norm hFi hs
  have hg (t : E) : ∑' n, F n t = 1 / (1 - r * charFun μ t) := by
    rw [one_div]
    exact tsum_geometric_of_norm_lt_one ((hle t).trans_lt hr.2)
  simp_rw [hg] at h
  have h' := Complex.hasSum_re h
  have he (n : ℕ) : (∫ t, F n t ∂ν).re = r ^ n * (∫ t, charFun μ t ^ n ∂ν).re := by
    simp_rw [F, mul_pow]
    rw [integral_const_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  simp_rw [he] at h'
  have hi : Integrable (fun t ↦ 1 / (1 - r * charFun μ t)) ν := by
    refine Integrable.of_bound (measurable_const.div (measurable_const.sub
      (measurable_const.mul measurable_charFun))).aestronglyMeasurable (1 / (1 - r)) (ae_of_all _ fun t ↦ ?_)
    rw [norm_div, norm_one]
    refine one_div_le_one_div_of_le (sub_pos.2 hr.2) ?_
    exact (one_sub_le_re (norm_charFun_le_one t) hr).trans (Complex.re_le_norm _)
  rw [← ENNReal.ofReal_tsum_of_nonneg _ h'.summable, h'.tsum_eq]
  · refine (ofReal_integral_eq_lintegral_ofReal hi.re (ae_of_all _ fun t ↦
      (re_one_div_one_sub_mul_charFun_mem_Icc μ hr t).1)).symm.trans ?_
    congr 1
    exact integral_re hi
  · intro n
    rw [re_integral_charFun_pow hX hμ]
    exact mul_nonneg (pow_nonneg hr.1.le n) (integral_nonneg hν)

private lemma tsum_le_of_forall_geometric {b : ℕ → ℝ≥0∞} (hb : ∀ n, b n ≠ ∞) {B : ℝ≥0∞}
    (h : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∑' n, ENNReal.ofReal (r ^ n) * b n ≤ B) : ∑' n, b n ≤ B := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  have ht : Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.range N, ENNReal.ofReal (r ^ n) * b n) (𝓝[<] 1)
      (𝓝 (∑ n ∈ Finset.range N, b n)) := by
    refine tendsto_finsetSum _ fun n _ ↦ ?_
    have h1 : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ n)) (𝓝[<] 1) (𝓝 1) := by
      have h2 : Tendsto (fun r : ℝ ↦ r ^ n) (𝓝 1) (𝓝 (1 ^ n)) := (continuous_pow n).tendsto 1
      rw [one_pow] at h2
      simpa using ENNReal.tendsto_ofReal (h2.mono_left nhdsWithin_le_nhds)
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr (hb n))
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  exact (ENNReal.sum_le_tsum _).trans (h r hr)

/-! ### The gaussian criterion -/

private lemma tsum_measure_preimage (hX : IsRandomWalk X P) {B : Set E} (hB : MeasurableSet B) :
    ∑' n, P (X n ⁻¹' B) = occupationIntensity X P B := by
  have hm := aemeasurable_walk hX
  rw [(lintegral_occupationIntensity hm).2, Measure.sum_apply _ hB]
  exact tsum_congr fun n ↦ (Measure.map_apply_of_aemeasurable (hm n) hB).symm

private lemma tsum_measure_ball_eq_top (hX : IsRandomWalk X P) (h : IsRecurrentWalk X P) {δ : ℝ}
    (hδ : 0 < δ) : ∑' n, P (X n ⁻¹' Metric.ball 0 δ) = ∞ := by
  have hB : MeasurableSet (Metric.ball (0 : E) δ) := Metric.isOpen_ball.measurableSet
  have h1 := (lintegral_occupationIntensity (aemeasurable_walk hX)).1 ((Metric.ball 0 δ).indicator 1)
    (measurable_one.indicator hB)
  simp_rw [lintegral_indicator_one hB] at h1
  rw [tsum_measure_preimage hX hB, h1,
    lintegral_congr_ae (isRecurrentWalk_iff_ae_occupationMeasure_ball_eq_top.1 h δ hδ)]
  simp

/-- A recurrent walk has an infinite expected sum of `f (X n)`, if `f` is bounded below near `0`. -/
private lemma tsum_lintegral_eq_top_of_isRecurrentWalk (hX : IsRandomWalk X P) (h : IsRecurrentWalk X P)
    {f : E → ℝ} {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hf : ∀ x, ‖x‖ < δ → c ≤ f x) :
    ∑' n, ∫⁻ ω, ENNReal.ofReal (f (X n ω)) ∂P = ∞ := by
  have hB : MeasurableSet (Metric.ball (0 : E) δ) := Metric.isOpen_ball.measurableSet
  have h1 (n : ℕ) : ENNReal.ofReal c * P (X n ⁻¹' Metric.ball 0 δ) ≤
      ∫⁻ ω, ENNReal.ofReal (f (X n ω)) ∂P := by
    rw [← lintegral_indicator_const₀ ((aemeasurable_walk hX n).nullMeasurableSet_preimage hB)]
    refine lintegral_mono fun ω ↦ ?_
    by_cases hω : ω ∈ X n ⁻¹' Metric.ball 0 δ
    · rw [Set.indicator_of_mem hω]
      exact ENNReal.ofReal_le_ofReal (hf _ (mem_ball_zero_iff.1 hω))
    · simp [Set.indicator_of_notMem hω]
  refine top_le_iff.1 (le_trans ?_ (ENNReal.tsum_le_tsum h1))
  rw [ENNReal.tsum_mul_left, tsum_measure_ball_eq_top hX h hδ,
    ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']

private lemma exp_neg_sq_le_tsum (x : E) :
    ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2 / 2))) ≤
      ∑' k : ℕ, ENNReal.ofReal (Real.exp 2 * Real.exp (-1 * ((k + 1 : ℕ) : ℝ))) *
        (Metric.closedBall (0 : E) (((k + 1 : ℕ) : ℝ) * 1)).indicator 1 x := by
  refine le_trans ?_ (ENNReal.le_tsum ⌊‖x‖⌋₊)
  have h1 := Nat.floor_le (norm_nonneg x)
  have h2 := (Nat.lt_floor_add_one ‖x‖).le
  have hx : x ∈ Metric.closedBall (0 : E) (((⌊‖x‖⌋₊ + 1 : ℕ) : ℝ) * 1) := by
    rw [mem_closedBall_zero_iff]
    push_cast
    linarith
  rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  push_cast
  nlinarith [sq_nonneg (‖x‖ - 1)]

/-- By 12.1 and 12.3, the walk is recurrent iff the expected sum of `exp (- |X n| ^ 2 / 2)` is
infinite. The factor `K` is there for the use with the gaussian test measure. -/
private lemma isRecurrentWalk_iff_tsum_gaussian (hX : IsRandomWalk X P) {K : ℝ} (hK : 0 < K) :
    IsRecurrentWalk X P ↔
      ∑' n, ∫⁻ ω, ENNReal.ofReal (K * Real.exp (-(‖X n ω‖ ^ 2 / 2))) ∂P = ∞ := by
  constructor
  · intro h
    refine tsum_lintegral_eq_top_of_isRecurrentWalk (f := fun x ↦ K * Real.exp (-(‖x‖ ^ 2 / 2)))
      (c := K * Real.exp (-1)) hX h (by positivity) one_pos fun x hx ↦ ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK.le
    nlinarith [norm_nonneg x]
  · intro h
    by_contra hrec
    refine absurd h (ne_of_lt ?_)
    have hB (R : ℝ) : MeasurableSet (Metric.closedBall (0 : E) R) := Metric.isClosed_closedBall.measurableSet
    have hd := isTransientWalk_iff_not_isRecurrentWalk_and_iff_isBoundedlyFinite hX
    have hfin : ∑' n, P {ω | ‖X n ω‖ ≤ 1} < ∞ := by
      have h1 := (hd.2.1 (hd.1.2 hrec)).measure_lt_top_of_isBounded
        (Metric.isBounded_closedBall (x := (0 : E)) (r := 1))
      rw [← tsum_measure_preimage hX (hB 1)] at h1
      refine lt_of_eq_of_lt (tsum_congr fun n ↦ congrArg P ?_) h1
      ext ω; simp
    let a : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (Real.exp 2 * Real.exp (-1 * ((k + 1 : ℕ) : ℝ)))
    have hterm (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (Real.exp (-(‖X n ω‖ ^ 2 / 2))) ∂P ≤
        ∑' k : ℕ, a k * P {ω | ‖X n ω‖ ≤ ((k + 1 : ℕ) : ℝ) * 1} := by
      refine (lintegral_mono fun ω ↦ exp_neg_sq_le_tsum (X n ω)).trans ?_
      have hm (k : ℕ) : AEMeasurable (fun ω ↦
          (Metric.closedBall (0 : E) (((k + 1 : ℕ) : ℝ) * 1)).indicator (1 : E → ℝ≥0∞) (X n ω)) P :=
        (measurable_one.indicator (hB _)).comp_aemeasurable (aemeasurable_walk hX n)
      rw [lintegral_tsum fun k ↦ (hm k).const_mul _]
      refine ENNReal.tsum_le_tsum fun k ↦ ?_
      rw [lintegral_const_mul'' _ (hm k)]
      refine mul_le_mul_right (le_of_eq ?_) _
      rw [← lintegral_map' (measurable_one.indicator (hB _)).aemeasurable (aemeasurable_walk hX n),
        lintegral_indicator_one (hB _), Measure.map_apply_of_aemeasurable (aemeasurable_walk hX n) (hB _)]
      refine congrArg P ?_
      ext ω; simp
    have hsum : Summable fun k : ℕ ↦
        ((k + 1 : ℕ) : ℝ) ^ Module.finrank ℝ E * Real.exp (-1 * ((k + 1 : ℕ) : ℝ)) :=
      (summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ) ^ Module.finrank ℝ E * Real.exp (-1 * k)) 1).2
        (Real.summable_pow_mul_exp_neg_nat_mul _ one_pos)
    calc ∑' n, ∫⁻ ω, ENNReal.ofReal (K * Real.exp (-(‖X n ω‖ ^ 2 / 2))) ∂P
        = ENNReal.ofReal K * ∑' n, ∫⁻ ω, ENNReal.ofReal (Real.exp (-(‖X n ω‖ ^ 2 / 2))) ∂P := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun n ↦ ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          simp_rw [ENNReal.ofReal_mul hK.le]
      _ ≤ ENNReal.ofReal K * ∑' n, ∑' k : ℕ, a k * P {ω | ‖X n ω‖ ≤ ((k + 1 : ℕ) : ℝ) * 1} := by
          gcongr with n
          exact hterm n
      _ = ENNReal.ofReal K * ∑' k : ℕ, a k * ∑' n, P {ω | ‖X n ω‖ ≤ ((k + 1 : ℕ) : ℝ) * 1} := by
          rw [ENNReal.tsum_comm]
          simp_rw [ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal K * ∑' k : ℕ, a k * (5 ^ Module.finrank ℝ E *
            ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ Module.finrank ℝ E) * ∑' n, P {ω | ‖X n ω‖ ≤ 1}) := by
          gcongr with k
          exact tsum_measure_norm_le_mul_le hX (by push_cast; linarith [k.cast_nonneg (α := ℝ)]) one_pos
      _ = ENNReal.ofReal K * ((∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ Module.finrank ℝ E *
            Real.exp (-1 * ((k + 1 : ℕ) : ℝ)))) *
            (ENNReal.ofReal (Real.exp 2) * 5 ^ Module.finrank ℝ E * ∑' n, P {ω | ‖X n ω‖ ≤ 1})) := by
          rw [← ENNReal.tsum_mul_right]
          congr 1
          refine tsum_congr fun k ↦ ?_
          simp only [a]
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (by positivity)]
          ring
      _ < ∞ := by
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hsum.tsum_ofReal_lt_top ?_)
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.pow_lt_top (by simp))) hfin

/-! ### 12.4, 12.6 and 12.7 -/

/-- [kallenberg2021], Theorem 12.4: for any fixed `ε > 0`, a random walk with step law `μ` is
recurrent iff the integrals over the ball `B_ε` of the real part of `1 / (1 - r μ̂)`, for
`0 < r < 1`, are unbounded. -/
theorem isRecurrentWalk_iff_iSup_lintegral_eq_top {μ : Measure E} (hX : IsRandomWalk X P)
    (hμ : HasLaw (X 1) μ P) {ε : ℝ} (hε : 0 < ε) :
    IsRecurrentWalk X P ↔
      (⨆ r ∈ Set.Ioo (0 : ℝ) 1,
        ∫⁻ t in Metric.ball (0 : E) ε, ENNReal.ofReal (1 / (1 - r * charFun μ t)).re) = ∞ := by
  have hμp := isProbabilityMeasure_of_hasLaw hμ
  constructor
  · intro h
    obtain ⟨ν, C, c, δ, hν, hC, hc, hδ, hν0, hνc, hνC⟩ := exists_measure_ball E hε
    have h1 := tsum_lintegral_eq_top_of_isRecurrentWalk hX h hc hδ hνc
    by_contra hM
    refine ENNReal.mul_ne_top hC hM (top_le_iff.1 (h1.symm.le.trans ?_))
    refine tsum_le_of_forall_geometric (fun n ↦ ?_) fun r hr ↦ ?_
    · rw [lintegral_ofReal_charFun_walk hX hμ ν hν0]
      exact ENNReal.ofReal_ne_top
    · rw [← lintegral_re_one_div_eq_tsum hX hμ ν hν0 hr]
      refine (hνC _ (measurable_re_one_div μ r).ennreal_ofReal).trans ?_
      gcongr
      exact le_iSup₂ (f := fun (r : ℝ) (_ : r ∈ Set.Ioo (0 : ℝ) 1) ↦
        ∫⁻ t in Metric.ball (0 : E) ε, ENNReal.ofReal (1 / (1 - r * charFun μ t)).re) r hr
  · intro h
    obtain ⟨γ, K, hγ, hK, hγK, hγC⟩ := exists_measure_gaussian E
    obtain ⟨C, hC, hC'⟩ := hγC ε
    have hre (x : E) : (charFun γ x).re = K * Real.exp (-(‖x‖ ^ 2 / 2)) := by
      rw [hγK, Complex.ofReal_re]
    rw [isRecurrentWalk_iff_tsum_gaussian hX hK]
    by_contra hS
    refine ENNReal.mul_ne_top hC hS (top_le_iff.1 (h.symm.le.trans (iSup₂_le fun r hr ↦ ?_)))
    refine (hC' _ (measurable_re_one_div μ r).ennreal_ofReal).trans ?_
    rw [lintegral_re_one_div_eq_tsum hX hμ γ (fun x ↦ by rw [hre]; positivity) hr]
    simp_rw [hre]
    gcongr with n
    refine mul_le_of_le_one_left zero_le ?_
    rw [ENNReal.ofReal_le_one]
    exact pow_le_one₀ hr.1.le hr.2.le

/-- [kallenberg2021], Corollary 12.7 (i): if, for some `ε > 0`, the integral over `B_ε` of the real
part of `1 / (1 - μ̂)` is infinite, then the walk is recurrent. The integrand is `∞` where `μ̂ = 1`.
-/
theorem isRecurrentWalk_of_lintegral_extendedReInv_eq_top {μ : Measure E} (hX : IsRandomWalk X P)
    (hμ : HasLaw (X 1) μ P) {ε : ℝ} (hε : 0 < ε)
    (h : (∫⁻ t in Metric.ball (0 : E) ε, extendedReInv (1 - charFun μ t)) = ∞) : IsRecurrentWalk X P := by
  have hμp := isProbabilityMeasure_of_hasLaw hμ
  rw [isRecurrentWalk_iff_iSup_lintegral_eq_top hX hμ hε]
  refine top_le_iff.1 (h.symm.le.trans ?_)
  have h1 (t : E) := (tendsto_ofReal_re_one_div_one_sub_mul (norm_charFun_le_one (μ := μ) t)).liminf_eq
  simp_rw [← h1]
  refine (lintegral_liminf_le fun r ↦ (measurable_re_one_div μ r).ennreal_ofReal).trans ?_
  refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  exact le_iSup₂ (f := fun (r : ℝ) (_ : r ∈ Set.Ioo (0 : ℝ) 1) ↦
    ∫⁻ t in Metric.ball (0 : E) ε, ENNReal.ofReal (1 / (1 - r * charFun μ t)).re) r hr

/-- [kallenberg2021], Corollary 12.7 (ii): if, for some `ε > 0`, the integral over `B_ε` of
`1 / (1 - re μ̂)` is finite, then the walk is transient. The integrand is `∞` where `μ̂ = 1`. -/
theorem isTransientWalk_of_lintegral_inv_lt_top {μ : Measure E} (hX : IsRandomWalk X P)
    (hμ : HasLaw (X 1) μ P) {ε : ℝ} (hε : 0 < ε)
    (h : (∫⁻ t in Metric.ball (0 : E) ε, (ENNReal.ofReal (1 - (charFun μ t).re))⁻¹) < ∞) :
    IsTransientWalk X P := by
  have hμp := isProbabilityMeasure_of_hasLaw hμ
  rw [(isTransientWalk_iff_not_isRecurrentWalk_and_iff_isBoundedlyFinite hX).1,
    isRecurrentWalk_iff_iSup_lintegral_eq_top hX hμ hε]
  refine ne_of_lt (lt_of_le_of_lt (iSup₂_le fun r hr ↦ ?_) (ENNReal.mul_lt_top (ENNReal.ofNat_lt_top (n := 2)) h))
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  exact lintegral_mono fun t ↦ ofReal_re_one_div_le (norm_charFun_le_one t) hr

/-- [kallenberg2021], after Theorem 12.4: if the step law `μ` is symmetric, then `μ̂` is real, and
the walk is recurrent iff the integral of `1 / (1 - μ̂)` over the ball `B_ε` is infinite. The
integrand is `∞` where `μ̂ = 1`. -/
theorem charFun_im_eq_zero_and_isRecurrentWalk_iff_of_symmetric {μ : Measure E} (hX : IsRandomWalk X P)
    (hμ : HasLaw (X 1) μ P) (hsymm : IdentDistrib (X 1) (fun ω ↦ -X 1 ω) P P) {ε : ℝ} (hε : 0 < ε) :
    (∀ t, (charFun μ t).im = 0) ∧
      (IsRecurrentWalk X P ↔
        (∫⁻ t in Metric.ball (0 : E) ε, (ENNReal.ofReal (1 - (charFun μ t).re))⁻¹) = ∞) := by
  have hμp := isProbabilityMeasure_of_hasLaw hμ
  have hneg : μ.map (fun x ↦ -x) = μ := by
    conv_lhs => rw [← hμ.map_eq]
    rw [AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hμ.aemeasurable]
    exact hsymm.map_eq.symm.trans hμ.map_eq
  have him := charFun_im_eq_zero_of_map_neg hneg
  refine ⟨him, fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    exact (isTransientWalk_iff_not_isRecurrentWalk_and_iff_isBoundedlyFinite hX).1.1
      (isTransientWalk_of_lintegral_inv_lt_top hX hμ hε (lt_top_iff_ne_top.2 hne)) h
  · refine isRecurrentWalk_of_lintegral_extendedReInv_eq_top hX hμ hε ?_
    rw [← h]
    exact lintegral_congr fun t ↦ extendedReInv_one_sub_of_im_eq_zero (norm_charFun_le_one t) (him t)

/-- [kallenberg2021], Corollary 12.6: if a random walk `X` is recurrent and `X'` is an independent
copy of `X`, then the symmetrization `X - X'` is recurrent. -/
theorem isRecurrentWalk_sub_of_isRecurrentWalk {X' : ℕ → Ω → E} (hX : IsRandomWalk X P)
    (hcopy : IdentDistrib (fun ω n ↦ X' n ω) (fun ω n ↦ X n ω) P P)
    (hindep : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ X' n ω) P) (hrec : IsRecurrentWalk X P) :
    IsRecurrentWalk (fun n ω ↦ X n ω - X' n ω) P := by
  let Y : ℕ → Ω → E := fun n ω ↦ X n ω - X' n ω
  have hY : IsRandomWalk Y P := isRandomWalk_sub_of_indepFun hX hcopy hindep
  let μ : Measure E := P.map (X 1)
  let ρ : Measure E := P.map (Y 1)
  have hXm := aemeasurable_walk hX 1
  have hc1 : IdentDistrib (X' 1) (X 1) P P := hcopy.comp (measurable_pi_apply 1)
  have hμ : HasLaw (X 1) μ P := ⟨hXm, rfl⟩
  have hρ : HasLaw (Y 1) ρ P := ⟨aemeasurable_walk hY 1, rfl⟩
  have hμp := isProbabilityMeasure_of_hasLaw hμ
  have hchar (t : E) : charFun ρ t = ((‖charFun μ t‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : IndepFun (X 1) (fun ω ↦ -X' 1 ω) P :=
      (hindep.comp (measurable_pi_apply 1) (measurable_pi_apply 1)).comp measurable_id measurable_neg
    have h2 : P.map (fun ω ↦ -X' 1 ω) = μ.map fun x ↦ -x := by
      rw [show μ = P.map (X' 1) from hc1.map_eq.symm,
        AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hc1.aemeasurable_fst]
      rfl
    have hm : AEMeasurable (fun ω ↦ -X' 1 ω) P := hc1.aemeasurable_fst.neg
    have h3 := congrFun (h1.charFun_map_fun_add_eq_mul hXm hm) t
    rw [Pi.mul_apply, h2, charFun_map_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h3
    rw [← h3]
    simp only [ρ, Y, sub_eq_add_neg]
  obtain ⟨γ, K, hγ, hK, hγK, -⟩ := exists_measure_gaussian E
  have hre (x : E) : (charFun γ x).re = K * Real.exp (-(‖x‖ ^ 2 / 2)) := by
    rw [hγK, Complex.ofReal_re]
  have hre0 (x : E) : 0 ≤ (charFun γ x).re := by rw [hre]; positivity
  rw [isRecurrentWalk_iff_tsum_gaussian hX hK] at hrec
  change IsRecurrentWalk Y P
  rw [isRecurrentWalk_iff_tsum_gaussian hY hK]
  simp_rw [← hre] at hrec ⊢
  -- the terms for `X` at `2 n` and `2 n + 1` are at most the term for `X - X'` at `n`
  have hYn (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (charFun γ (Y n ω)).re ∂P = ∫⁻ t, ‖charFun μ t‖ₑ ^ (2 * n) ∂γ := by
    rw [lintegral_ofReal_charFun_walk hY hρ γ hre0]
    have h1 : ∫ t, charFun ρ t ^ n ∂γ = ((∫ t, ‖charFun μ t‖ ^ (2 * n) ∂γ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp only [hchar, pow_mul]
      push_cast
      rfl
    rw [h1, Complex.ofReal_re, ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun t ↦ by positivity)]
    · refine lintegral_congr fun t ↦ ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    · refine Integrable.of_bound (measurable_charFun.norm.pow_const _).aestronglyMeasurable 1
        (ae_of_all _ fun t ↦ ?_)
      rw [norm_pow, norm_norm]
      exact pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one t)
  have hXn (n k : ℕ) (hk : 2 * n ≤ k) : ∫⁻ ω, ENNReal.ofReal (charFun γ (X k ω)).re ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (charFun γ (Y n ω)).re ∂P := by
    rw [hYn, lintegral_ofReal_charFun_walk hX hμ γ hre0]
    calc ENNReal.ofReal (∫ t, charFun μ t ^ k ∂γ).re ≤ ‖∫ t, charFun μ t ^ k ∂γ‖ₑ := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)
      _ ≤ ∫⁻ t, ‖charFun μ t ^ k‖ₑ ∂γ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ t, ‖charFun μ t‖ₑ ^ (2 * n) ∂γ := by
          refine lintegral_mono fun t ↦ ?_
          rw [enorm_pow]
          refine pow_le_pow_right_of_le_one' ?_ hk
          rw [← ofReal_norm, ENNReal.ofReal_le_one]
          exact norm_charFun_le_one t
  by_contra hS
  refine ENNReal.add_ne_top.2 ⟨hS, hS⟩ (top_le_iff.1 (hrec.symm.le.trans ?_))
  rw [← tsum_even_add_odd ENNReal.summable ENNReal.summable]
  exact add_le_add (ENNReal.tsum_le_tsum fun n ↦ hXn n _ le_rfl)
    (ENNReal.tsum_le_tsum fun n ↦ hXn n _ (Nat.le_succ _))

end Walk

end Kallenberg.Internal.RandomWalk
