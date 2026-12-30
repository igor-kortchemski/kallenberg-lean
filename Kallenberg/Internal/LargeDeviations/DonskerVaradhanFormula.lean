/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LargeDeviations.LargeDeviationExponentialMoments
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Auxiliary results: The variational formula of Donsker and Varadhan

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.EmpiricalDistributions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InformationTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LargeDeviations

section Helpers

variable {S : Type*} [MeasurableSpace S]

/-- The logarithm of the Radon–Nikodym derivative `dν/dμ`, clamped to `[-n, n]` on
`{dν/dμ > 0}`, and set to `-n` where `dν/dμ = 0`. -/
private noncomputable def clampedLlr (μ ν : Measure S) (n : ℕ) (x : S) : ℝ :=
  if ν.rnDeriv μ x = 0 then -(n : ℝ) else max (-(n : ℝ)) (min (llr ν μ x) (n : ℝ))

private lemma measurable_clampedLlr (μ ν : Measure S) (n : ℕ) : Measurable (clampedLlr μ ν n) := by
  unfold clampedLlr
  have hp : Measurable (fun x => ν.rnDeriv μ x) := Measure.measurable_rnDeriv ν μ
  have hL : Measurable (llr ν μ) := measurable_llr ν μ
  exact Measurable.ite (hp (measurableSet_singleton 0)) measurable_const
    (measurable_const.max (hL.min measurable_const))

private lemma abs_clampedLlr_le (μ ν : Measure S) (n : ℕ) (x : S) :
    |clampedLlr μ ν n x| ≤ (n : ℝ) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  unfold clampedLlr
  split_ifs with hp0
  · rw [abs_neg, abs_of_nonneg hn]
  · rw [abs_le]
    refine ⟨le_max_left _ _, ?_⟩
    exact max_le (by linarith) (min_le_right _ _)

private lemma posPart_clampedLlr (μ ν : Measure S) (n : ℕ) (x : S) :
    (clampedLlr μ ν n x)⁺ = ((llr ν μ x)⁺) ⊓ (n : ℝ) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  unfold clampedLlr
  by_cases hp0 : ν.rnDeriv μ x = 0
  · rw [ite_eq_left hp0]
    simp [llr_def, hp0, hn]
  · rw [ite_eq_right hp0]
    by_cases hL : llr ν μ x ≤ 0
    · have hmin : min (llr ν μ x) (n : ℝ) ≤ 0 := le_trans (min_le_left _ _) hL
      have hmax : max (-(n : ℝ)) (min (llr ν μ x) (n : ℝ)) ≤ 0 :=
        max_le (by linarith) hmin
      have hneg : (llr ν μ x)⁺ = 0 := by
        rw [posPart_eq_zero]
        exact hL
      rw [posPart_eq_zero.mpr hmax, hneg, min_eq_left hn]
    · have hLpos : 0 < llr ν μ x := lt_of_not_ge hL
      have hmin_nonneg : 0 ≤ min (llr ν μ x) (n : ℝ) :=
        le_min hLpos.le hn
      have hmax : max (-(n : ℝ)) (min (llr ν μ x) (n : ℝ)) = min (llr ν μ x) (n : ℝ) :=
        max_eq_right (le_trans (by linarith) hmin_nonneg)
      have hpos : (llr ν μ x)⁺ = llr ν μ x := (posPart_eq_self).mpr hLpos.le
      rw [hmax, posPart_eq_self.mpr hmin_nonneg, hpos]

private lemma negPart_clampedLlr_le {μ ν : Measure S} [SigmaFinite ν] [SigmaFinite μ]
    (h_ac : ν ≪ μ) (n : ℕ) :
    (fun x => (clampedLlr μ ν n x)⁻) ≤ᵐ[ν] fun x => (llr ν μ x)⁻ := by
  filter_upwards [Measure.rnDeriv_pos h_ac] with x hp_pos
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hp_ne : ν.rnDeriv μ x ≠ 0 := hp_pos.ne'
  unfold clampedLlr
  rw [ite_eq_right hp_ne]
  by_cases hL : llr ν μ x ≤ 0
  · have hmin : min (llr ν μ x) (n : ℝ) = llr ν μ x := min_eq_left (le_trans hL hn)
    rw [hmin]
    have hgb : llr ν μ x ≤ max (-(n : ℝ)) (llr ν μ x) := le_max_right _ _
    have hneg : (llr ν μ x)⁻ = -llr ν μ x := negPart_eq_neg.mpr hL
    rw [hneg]
    change max (-max (-(n : ℝ)) (llr ν μ x)) 0 ≤ -llr ν μ x
    apply max_le
    · exact neg_le_neg hgb
    · exact neg_nonneg.mpr hL
  · have hLpos : 0 < llr ν μ x := lt_of_not_ge hL
    have hmin_nonneg : 0 ≤ min (llr ν μ x) (n : ℝ) := le_min hLpos.le hn
    have hmax : max (-(n : ℝ)) (min (llr ν μ x) (n : ℝ)) = min (llr ν μ x) (n : ℝ) :=
      max_eq_right (le_trans (by linarith) hmin_nonneg)
    have hneg0 : (max (-(n : ℝ)) (min (llr ν μ x) (n : ℝ)))⁻ = 0 := by
      rw [hmax, negPart_eq_zero]
      exact hmin_nonneg
    have hnegL0 : (llr ν μ x)⁻ = 0 := (negPart_eq_zero).mpr hLpos.le
    rw [hneg0, hnegL0]

/-- For probability measures `μ` and `ν` and a bounded measurable function `f`, the variational
expression `ν f - log μ(exp f)` is at most the relative entropy `klDiv ν μ`. -/
theorem integral_sub_cumulantFunctional_le_klDiv (μ ν : Measure S) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : S → ℝ} (hf : Measurable f) (hC : ∃ C, ∀ s, |f s| ≤ C) :
    ((∫ s, f s ∂ν : ℝ) : EReal) - cumulantFunctional μ f ≤ ((klDiv ν μ : ℝ≥0∞) : EReal) := by
  obtain ⟨C, hC⟩ := hC
  have hexp_int_μ : Integrable (fun s => Real.exp (f s)) μ := integrable_exp_of_abs_le hf hC
  have hf_int_ν : Integrable f ν := .of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  have hf_real : ((∫ s, f s ∂ν : ℝ) : EReal) - cumulantFunctional μ f =
      (((∫ s, f s ∂ν : ℝ) - Real.log (∫ s, Real.exp (f s) ∂μ) : ℝ) : EReal) := by
    rw [cumulantFunctional_eq_log_integral_exp μ hf ⟨C, hC⟩, EReal.coe_sub]
  rw [hf_real]
  by_cases h_top : klDiv ν μ = ∞
  · rw [h_top, EReal.coe_ennreal_top]
    exact le_top
  · have hne : klDiv ν μ ≠ ∞ := h_top
    rw [← EReal.coe_ennreal_toReal hne]
    have h_ac : ν ≪ μ := (klDiv_ne_top_iff.mp hne).1
    have h_int : Integrable (llr ν μ) ν := (klDiv_ne_top_iff.mp hne).2
    have : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted hexp_int_μ
    have h_ac_tilt : ν ≪ μ.tilted f := h_ac.trans (absolutelyContinuous_tilted hexp_int_μ)
    have h_kl_tilt : (klDiv ν (μ.tilted f)).toReal = ∫ x, llr ν (μ.tilted f) x ∂ν :=
      toReal_klDiv_of_measure_eq h_ac_tilt (by simp)
    have h_nonneg : 0 ≤ ∫ x, llr ν (μ.tilted f) x ∂ν := by
      rw [← h_kl_tilt]
      exact ENNReal.toReal_nonneg
    have h_tilt := integral_llr_tilted_right (μ := ν) (ν := μ) (f := f) h_ac hf_int_ν hexp_int_μ h_int
    have h_real_le : (∫ s, f s ∂ν : ℝ) - Real.log (∫ s, Real.exp (f s) ∂μ) ≤ (klDiv ν μ).toReal := by
      rw [toReal_klDiv_of_measure_eq h_ac (by simp)]
      linarith
    exact EReal.coe_le_coe h_real_le

private lemma exp_clampedLlr_le (μ ν : Measure S) (n : ℕ) {x : S}
    (hp_lt_top : ν.rnDeriv μ x < ∞) :
    Real.exp (clampedLlr μ ν n x) ≤ (ν.rnDeriv μ x).toReal + Real.exp (-(n : ℝ)) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  unfold clampedLlr
  by_cases hp0 : ν.rnDeriv μ x = 0
  · rw [ite_eq_left hp0]
    simp [hp0]
  · rw [ite_eq_right hp0]
    set L := llr ν μ x with hL
    set r := (ν.rnDeriv μ x).toReal with hr
    have hr_pos : 0 < r := ENNReal.toReal_pos hp0 hp_lt_top.ne
    have h_exp_L : Real.exp L = r := by
      rw [hL, llr_def]
      exact Real.exp_log hr_pos
    set c := min L (n : ℝ) with hc
    by_cases hc_le : c ≤ -(n : ℝ)
    · have hmax : max (-(n : ℝ)) c = -(n : ℝ) := max_eq_left hc_le
      rw [hmax]
      exact le_add_of_nonneg_left ENNReal.toReal_nonneg
    · have hc_ge : -(n : ℝ) ≤ c := le_of_lt (lt_of_not_ge hc_le)
      have hmax : max (-(n : ℝ)) c = c := max_eq_right hc_ge
      rw [hmax]
      have hc_le_L : c ≤ L := min_le_left _ _
      have h_exp_le : Real.exp c ≤ Real.exp L := Real.exp_le_exp.mpr hc_le_L
      rw [h_exp_L] at h_exp_le
      exact le_trans h_exp_le (le_add_of_nonneg_right (Real.exp_pos _).le)

private lemma integrable_exp_clampedLlr (μ ν : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    Integrable (fun x => Real.exp (clampedLlr μ ν n x)) μ :=
  integrable_exp_of_abs_le (measurable_clampedLlr μ ν n) (abs_clampedLlr_le μ ν n)

private lemma integral_exp_clampedLlr_le (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h_ac : ν ≪ μ) (n : ℕ) :
    ∫ x, Real.exp (clampedLlr μ ν n x) ∂μ ≤ 1 + Real.exp (-(n : ℝ)) := by
  have h_int_exp : Integrable (fun x => Real.exp (clampedLlr μ ν n x)) μ :=
    integrable_exp_clampedLlr μ ν n
  have h_int_p : Integrable (fun x => (ν.rnDeriv μ x).toReal) μ :=
    Measure.integrable_toReal_rnDeriv (μ := ν) (ν := μ)
  have h_int_rhs : Integrable (fun x => (ν.rnDeriv μ x).toReal + Real.exp (-(n : ℝ))) μ :=
    h_int_p.add (integrable_const _)
  have h_le : ∀ᵐ x ∂μ, Real.exp (clampedLlr μ ν n x) ≤
      (ν.rnDeriv μ x).toReal + Real.exp (-(n : ℝ)) :=
    (Measure.rnDeriv_lt_top ν μ).mono fun x hx => exp_clampedLlr_le μ ν n hx
  calc
    ∫ x, Real.exp (clampedLlr μ ν n x) ∂μ
        ≤ ∫ x, ((ν.rnDeriv μ x).toReal + Real.exp (-(n : ℝ))) ∂μ :=
          integral_mono_ae h_int_exp h_int_rhs h_le
    _ = ∫ x, (ν.rnDeriv μ x).toReal ∂μ + Real.exp (-(n : ℝ)) := by
          rw [integral_add h_int_p (integrable_const _)]
          simp
    _ = 1 + Real.exp (-(n : ℝ)) := by
          rw [Measure.integral_toReal_rnDeriv h_ac]
          simp

private lemma toReal_rnDeriv_mul_negPart_llr_le_one (μ ν : Measure S) (x : S) :
    (ν.rnDeriv μ x).toReal * (llr ν μ x)⁻ ≤ 1 := by
  set r := (ν.rnDeriv μ x).toReal with hr
  have hr_nonneg : 0 ≤ r := ENNReal.toReal_nonneg
  have hL : llr ν μ x = Real.log r := rfl
  by_cases hr0 : r = 0
  · rw [hL, hr0, Real.log_zero]
    simp
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
    by_cases hr1 : 1 ≤ r
    · have hlog_nonneg : 0 ≤ Real.log r := Real.log_nonneg hr1
      have hneg : (Real.log r)⁻ = 0 := (negPart_eq_zero).mpr hlog_nonneg
      rw [hL, hneg]
      simp
    · have hr_lt_one : r < 1 := lt_of_not_ge hr1
      have hlog_neg : Real.log r ≤ 0 := Real.log_nonpos hr_pos.le hr_lt_one.le
      have hneg : (Real.log r)⁻ = -Real.log r := negPart_eq_neg.mpr hlog_neg
      rw [hL, hneg]
      have hlog_eq : -Real.log r = Real.log r⁻¹ := by rw [Real.log_inv]
      have hbound : Real.log r⁻¹ ≤ r⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr_pos)
      calc
        r * -Real.log r = r * Real.log r⁻¹ := by rw [hlog_eq]
        _ ≤ r * (r⁻¹ - 1) := mul_le_mul_of_nonneg_left hbound hr_nonneg
        _ = 1 - r := by rw [mul_sub, mul_inv_cancel₀ hr0, mul_one]
        _ ≤ 1 := by linarith

private lemma integrable_mul_toReal_rnDeriv_negPart_llr (μ ν : Measure S) [IsFiniteMeasure μ] :
    Integrable (fun x => (ν.rnDeriv μ x).toReal * (llr ν μ x)⁻) μ := by
  have hmeas : AEStronglyMeasurable (fun x => (ν.rnDeriv μ x).toReal * (llr ν μ x)⁻) μ := by
    have hp : Measurable (fun x => (ν.rnDeriv μ x).toReal) :=
      (Measure.measurable_rnDeriv ν μ).ennreal_toReal
    have hL : Measurable (fun x => (llr ν μ x)⁻) :=
      (measurable_llr ν μ).neg.max measurable_const
    exact (hp.mul hL).aestronglyMeasurable
  refine Integrable.of_bound hmeas 1 ?_
  filter_upwards with x
  have h_le := toReal_rnDeriv_mul_negPart_llr_le_one μ ν x
  have h_nonneg : 0 ≤ (ν.rnDeriv μ x).toReal * (llr ν μ x)⁻ :=
    mul_nonneg ENNReal.toReal_nonneg (negPart_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg h_nonneg]
  exact h_le

private lemma negPart_llr_integral_le_one (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h_ac : ν ≪ μ) :
    Integrable (fun x => (llr ν μ x)⁻) ν ∧ ∫ x, (llr ν μ x)⁻ ∂ν ≤ 1 := by
  have h_pf_int : Integrable (fun x => (ν.rnDeriv μ x).toReal * (llr ν μ x)⁻) μ :=
    integrable_mul_toReal_rnDeriv_negPart_llr μ ν
  have h_equiv := integrable_toReal_rnDeriv_mul_iff (μ := ν) (ν := μ) h_ac
    (f := fun x => (llr ν μ x)⁻)
  have h_neg_int : Integrable (fun x => (llr ν μ x)⁻) ν := h_equiv.mp h_pf_int
  refine ⟨h_neg_int, ?_⟩
  rw [← integral_toReal_rnDeriv_mul (μ := ν) (ν := μ) h_ac (f := fun x => (llr ν μ x)⁻)]
  calc
    ∫ x, (ν.rnDeriv μ x).toReal * (llr ν μ x)⁻ ∂μ
        ≤ ∫ x, (1 : ℝ) ∂μ :=
          integral_mono_ae h_pf_int (integrable_const 1)
            (Eventually.of_forall fun x => toReal_rnDeriv_mul_negPart_llr_le_one μ ν x)
    _ = 1 := by simp

private lemma eventually_clampedLlr_eq (μ ν : Measure S) (x : S)
    (hpos : ν.rnDeriv μ x ≠ 0) :
    ∀ᶠ n in atTop, clampedLlr μ ν n x = llr ν μ x := by
  obtain ⟨N, hN⟩ := exists_nat_ge |llr ν μ x|
  refine eventually_atTop.mpr ⟨max N 1, fun n hn => ?_⟩
  have hNn : (N : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_trans (le_max_left N 1) hn)
  have hLn : |llr ν μ x| ≤ (n : ℝ) := hN.trans hNn
  obtain ⟨hlo, hhi⟩ := abs_le.mp hLn
  unfold clampedLlr
  rw [ite_eq_right hpos, min_eq_left hhi, max_eq_right hlo]

private lemma abs_clampedLlr_le_abs_llr (μ ν : Measure S) (x : S)
    (hpos : 0 < ν.rnDeriv μ x) (n : ℕ) :
    |clampedLlr μ ν n x| ≤ |llr ν μ x| := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  unfold clampedLlr
  rw [ite_eq_right hpos.ne']
  set L := llr ν μ x
  rw [abs_le]
  constructor
  · by_cases h : (n : ℝ) ≤ |L|
    · have : -|L| ≤ -(n : ℝ) := neg_le_neg h
      exact le_trans this (le_max_left _ _)
    · have hL_le_n : |L| ≤ (n : ℝ) := le_of_lt (lt_of_not_ge h)
      have hL_le_n' : L ≤ (n : ℝ) := (le_abs_self L).trans hL_le_n
      have hmin : min L (n : ℝ) = L := min_eq_left hL_le_n'
      rw [hmin]
      exact le_trans (neg_abs_le L) (le_max_right _ _)
  · apply max_le
    · exact le_trans (by linarith) (abs_nonneg L)
    · exact le_trans (min_le_left _ _) (le_abs_self L)

private lemma tendsto_log_one_add_exp_neg_nat :
    Tendsto (fun n : ℕ => Real.log (1 + Real.exp (-(n : ℝ)))) atTop (𝓝 0) := by
  have h_exp : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero ?_ ?_ h_exp
  · intro n
    exact Real.log_nonneg (by linarith [Real.exp_pos (-(n : ℝ))])
  · intro n
    have hpos : 0 < 1 + Real.exp (-(n : ℝ)) := by linarith [Real.exp_pos (-(n : ℝ))]
    have := Real.log_le_sub_one_of_pos hpos
    linarith

private lemma integrable_clampedLlr (μ ν : Measure S) [IsProbabilityMeasure ν] (n : ℕ) :
    Integrable (clampedLlr μ ν n) ν := by
  refine Integrable.of_bound (measurable_clampedLlr μ ν n).aestronglyMeasurable (n : ℝ) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact abs_clampedLlr_le μ ν n x

end Helpers

section MainTheorem

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]

omit [TopologicalSpace S] [BorelSpace S] in
/-- [kallenberg2021], Lemma 24.16 (ii) (Donsker, Varadhan): for probability measures on any
measurable space, the relative entropy `H(ν | μ)` is the supremum of `ν f - log μ(exp f)` over the
bounded measurable functions `f`. -/
theorem iSup_measurable_eq_klDiv (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ⨆ (f : S → ℝ) (_ : Measurable f) (_ : ∃ C, ∀ s, |f s| ≤ C),
        ((∫ s, f s ∂ν : ℝ) : EReal) - cumulantFunctional μ f =
      ((klDiv ν μ : ℝ≥0∞) : EReal) := by
  apply le_antisymm
  · refine iSup_le fun f => ?_
    refine iSup_le fun hf => ?_
    refine iSup_le fun hC => ?_
    exact integral_sub_cumulantFunctional_le_klDiv μ ν hf hC
  · by_cases h_ac : ν ≪ μ
    · by_cases h_int : Integrable (llr ν μ) ν
      · have hne : klDiv ν μ ≠ ∞ := klDiv_ne_top h_ac h_int
        rw [← EReal.coe_ennreal_toReal hne]
        rw [toReal_klDiv_of_measure_eq h_ac (by simp)]
        have h_tendsto_int : Tendsto (fun n : ℕ => ∫ x, clampedLlr μ ν n x ∂ν) atTop
            (𝓝 (∫ x, llr ν μ x ∂ν)) := by
          refine tendsto_integral_of_dominated_convergence (fun x => ‖llr ν μ x‖)
            (fun n => (measurable_clampedLlr μ ν n).aestronglyMeasurable)
            h_int.norm ?_ ?_
          · intro n
            filter_upwards [Measure.rnDeriv_pos h_ac] with x hp
            rw [Real.norm_eq_abs]
            exact abs_clampedLlr_le_abs_llr μ ν x hp n
          · filter_upwards [Measure.rnDeriv_pos h_ac] with x hp
            exact tendsto_nhds_of_eventually_eq (eventually_clampedLlr_eq μ ν x hp.ne')
        let c : ℕ → ℝ := fun n => (∫ x, clampedLlr μ ν n x ∂ν) -
            Real.log (1 + Real.exp (-(n : ℝ)))
        have h_c_tendsto : Tendsto c atTop (𝓝 (∫ x, llr ν μ x ∂ν)) := by
          have hsub := h_tendsto_int.sub tendsto_log_one_add_exp_neg_nat
          simpa [c] using hsub
        have h_c_ereal : Tendsto (fun n : ℕ => ((c n : ℝ) : EReal)) atTop
            (𝓝 ((∫ x, llr ν μ x ∂ν : ℝ) : EReal)) :=
          (continuous_coe_real_ereal.tendsto _).comp h_c_tendsto
        refine le_of_tendsto' h_c_ereal fun n => ?_
        have h_b_le_sup : ((∫ x, clampedLlr μ ν n x ∂ν : ℝ) : EReal) -
            cumulantFunctional μ (clampedLlr μ ν n) ≤
            ⨆ (f : S → ℝ) (_ : Measurable f) (_ : ∃ C, ∀ s, |f s| ≤ C),
              ((∫ s, f s ∂ν : ℝ) : EReal) - cumulantFunctional μ f :=
          le_iSup_of_le (clampedLlr μ ν n)
            (le_iSup_of_le (measurable_clampedLlr μ ν n)
              (le_iSup_of_le ⟨(n : ℝ), abs_clampedLlr_le μ ν n⟩ le_rfl))
        have h_c_le_b : c n ≤ (∫ x, clampedLlr μ ν n x ∂ν : ℝ) -
            Real.log (∫ x, Real.exp (clampedLlr μ ν n x) ∂μ) := by
          have hpos_int : 0 < ∫ x, Real.exp (clampedLlr μ ν n x) ∂μ :=
            integral_exp_pos (integrable_exp_clampedLlr μ ν n)
          have hbound := integral_exp_clampedLlr_le μ ν h_ac n
          have hlog_le : Real.log (∫ x, Real.exp (clampedLlr μ ν n x) ∂μ) ≤
              Real.log (1 + Real.exp (-(n : ℝ))) :=
            Real.log_le_log hpos_int hbound
          simp only [c]
          linarith
        have h_eq : ((∫ x, clampedLlr μ ν n x ∂ν : ℝ) : EReal) -
            cumulantFunctional μ (clampedLlr μ ν n) =
            (((∫ x, clampedLlr μ ν n x ∂ν : ℝ) -
              Real.log (∫ x, Real.exp (clampedLlr μ ν n x) ∂μ) : ℝ) : EReal) := by
          rw [cumulantFunctional_eq_log_integral_exp μ (measurable_clampedLlr μ ν n)
            ⟨(n : ℝ), abs_clampedLlr_le μ ν n⟩, EReal.coe_sub]
        calc
          ((c n : ℝ) : EReal) ≤ (((∫ x, clampedLlr μ ν n x ∂ν : ℝ) -
              Real.log (∫ x, Real.exp (clampedLlr μ ν n x) ∂μ) : ℝ) : EReal) :=
            EReal.coe_le_coe h_c_le_b
          _ = ((∫ x, clampedLlr μ ν n x ∂ν : ℝ) : EReal) -
              cumulantFunctional μ (clampedLlr μ ν n) := h_eq.symm
          _ ≤ _ := h_b_le_sup
      · rw [klDiv_of_not_integrable h_int, EReal.coe_ennreal_top, top_le_iff]
        rw [EReal.eq_top_iff_forall_lt]
        intro y
        obtain ⟨h_neg_int, h_neg_le_one⟩ := negPart_llr_integral_le_one μ ν h_ac
        have h_pos_not_int : ¬ Integrable (fun x => (llr ν μ x)⁺) ν := by
          intro hpos
          apply h_int
          have h_eq : llr ν μ = fun x => (llr ν μ x)⁺ - (llr ν μ x)⁻ := by
            funext x
            exact (posPart_sub_negPart _).symm
          rw [h_eq]
          exact hpos.sub h_neg_int
        let G : ℕ → S → ℝ≥0∞ := fun n x => ENNReal.ofReal ((clampedLlr μ ν n x)⁺)
        let F : S → ℝ≥0∞ := fun x => ENNReal.ofReal ((llr ν μ x)⁺)
        have hG_meas : ∀ n, AEMeasurable (G n) ν := by
          intro n
          have hmeas : Measurable (fun x => (clampedLlr μ ν n x)⁺) :=
            (measurable_clampedLlr μ ν n).max measurable_const
          exact hmeas.ennreal_ofReal.aemeasurable
        have hG_mono : ∀ᵐ x ∂ν, Monotone fun n => G n x := by
          filter_upwards with x n m hnm
          simp only [G]
          apply ENNReal.ofReal_le_ofReal
          rw [posPart_clampedLlr, posPart_clampedLlr]
          exact inf_le_inf_left _ (Nat.cast_le.mpr hnm)
        have hG_tendsto : ∀ᵐ x ∂ν, Tendsto (fun n => G n x) atTop (𝓝 (F x)) := by
          filter_upwards with x
          obtain ⟨N, hN⟩ := exists_nat_ge ((llr ν μ x)⁺)
          refine tendsto_nhds_of_eventually_eq ?_
          filter_upwards [eventually_ge_atTop N] with n hn
          simp only [G, F]
          rw [posPart_clampedLlr]
          congr 1
          exact min_eq_left (hN.trans (Nat.cast_le.mpr hn))
        have h_lin_tendsto : Tendsto (fun n => ∫⁻ x, G n x ∂ν) atTop (𝓝 (∫⁻ x, F x ∂ν)) :=
          lintegral_tendsto_of_tendsto_of_monotone hG_meas hG_mono hG_tendsto
        have h_F_top : ∫⁻ x, F x ∂ν = ⊤ := by
          have hF_meas : AEStronglyMeasurable (fun x => (llr ν μ x)⁺) ν :=
            ((measurable_llr ν μ).max measurable_const).aestronglyMeasurable
          have hF_nonneg : 0 ≤ᵐ[ν] fun x => (llr ν μ x)⁺ :=
            Eventually.of_forall fun x => posPart_nonneg _
          have h_not_ne : ¬ (∫⁻ x, F x ∂ν ≠ ∞) := fun h =>
            h_pos_not_int ((lintegral_ofReal_ne_top_iff_integrable hF_meas hF_nonneg).mp h)
          by_contra hnot
          exact h_not_ne hnot
        have h_lin_tendsto_top : Tendsto (fun n => ∫⁻ x, G n x ∂ν) atTop (𝓝 ⊤) := by
          rwa [h_F_top] at h_lin_tendsto
        let R : ℝ := max y 0 + 2
        have hR_pos : 0 ≤ R := by
          have : (0 : ℝ) ≤ max y 0 := le_max_right y 0
          dsimp [R]
          linarith
        have h_event : ∀ᶠ n in atTop, ENNReal.ofReal R < ∫⁻ x, G n x ∂ν :=
          (tendsto_order.mp h_lin_tendsto_top).1 (ENNReal.ofReal R) ENNReal.ofReal_lt_top
        rcases eventually_atTop.mp h_event with ⟨N, hN⟩
        let n := N
        have h_lt_lin : ENNReal.ofReal R < ∫⁻ x, G n x ∂ν := hN n le_rfl
        have h_int_pos : Integrable (fun x => (clampedLlr μ ν n x)⁺) ν :=
          (integrable_clampedLlr μ ν n).pos_part
        have h_G_fin : ∫⁻ x, G n x ∂ν ≠ ∞ := by
          have h : (∫⁻ x, ENNReal.ofReal ((clampedLlr μ ν n x)⁺) ∂ν ≠ ∞) ↔
              Integrable (fun x => (clampedLlr μ ν n x)⁺) ν :=
            lintegral_ofReal_ne_top_iff_integrable (μ := ν)
              (f := fun x => (clampedLlr μ ν n x)⁺)
              (((measurable_clampedLlr μ ν n).max measurable_const).aestronglyMeasurable)
              (Eventually.of_forall fun x => posPart_nonneg _)
          exact h.mpr h_int_pos
        have h_gt_R : R < ∫ x, (clampedLlr μ ν n x)⁺ ∂ν := by
          have hlt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top h_G_fin).mpr h_lt_lin
          rw [ENNReal.toReal_ofReal hR_pos] at hlt
          rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => posPart_nonneg _)
            (((measurable_clampedLlr μ ν n).max measurable_const).aestronglyMeasurable)] at hlt
          exact hlt
        have h_neg_le : ∫ x, (clampedLlr μ ν n x)⁻ ∂ν ≤ 1 := by
          have h_int_neg : Integrable (fun x => (clampedLlr μ ν n x)⁻) ν :=
            (integrable_clampedLlr μ ν n).neg_part
          exact (integral_mono_ae h_int_neg h_neg_int (negPart_clampedLlr_le h_ac n)).trans h_neg_le_one
        have h_split : ∫ x, clampedLlr μ ν n x ∂ν =
            ∫ x, (clampedLlr μ ν n x)⁺ ∂ν - ∫ x, (clampedLlr μ ν n x)⁻ ∂ν := by
          have h_int_neg' : Integrable (fun x => (clampedLlr μ ν n x)⁻) ν :=
            (integrable_clampedLlr μ ν n).neg_part
          rw [← integral_sub h_int_pos h_int_neg']
          exact integral_congr_ae (Eventually.of_forall fun x =>
            (posPart_sub_negPart (clampedLlr μ ν n x)).symm)
        have h_log_le_one : Real.log (∫ x, Real.exp (clampedLlr μ ν n x) ∂μ) ≤ 1 := by
          have hpos_int : 0 < ∫ x, Real.exp (clampedLlr μ ν n x) ∂μ :=
            integral_exp_pos (integrable_exp_clampedLlr μ ν n)
          have hbound := integral_exp_clampedLlr_le μ ν h_ac n
          have hexp_le : Real.exp (-(n : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))
          have h_int_le_two : ∫ x, Real.exp (clampedLlr μ ν n x) ∂μ ≤ 2 := by linarith
          have := Real.log_le_sub_one_of_pos hpos_int
          linarith
        have h_gt_R' : max y 0 + 2 < ∫ x, (clampedLlr μ ν n x)⁺ ∂ν := by
          simpa [R] using h_gt_R
        have h_b_gt : y < (∫ x, clampedLlr μ ν n x ∂ν : ℝ) -
            Real.log (∫ x, Real.exp (clampedLlr μ ν n x) ∂μ) := by
          have hmaxy : y ≤ max y 0 := le_max_left y 0
          linarith
        have h_obj_gt : (y : EReal) < ((∫ x, clampedLlr μ ν n x ∂ν : ℝ) : EReal) -
            cumulantFunctional μ (clampedLlr μ ν n) := by
          rw [cumulantFunctional_eq_log_integral_exp μ (measurable_clampedLlr μ ν n)
            ⟨(n : ℝ), abs_clampedLlr_le μ ν n⟩, ← EReal.coe_sub]
          exact EReal.coe_lt_coe h_b_gt
        have h_obj_le_sup : ((∫ x, clampedLlr μ ν n x ∂ν : ℝ) : EReal) -
            cumulantFunctional μ (clampedLlr μ ν n) ≤
            ⨆ (f : S → ℝ) (_ : Measurable f) (_ : ∃ C, ∀ s, |f s| ≤ C),
              ((∫ s, f s ∂ν : ℝ) : EReal) - cumulantFunctional μ f :=
          le_iSup_of_le (clampedLlr μ ν n)
            (le_iSup_of_le (measurable_clampedLlr μ ν n)
              (le_iSup_of_le ⟨(n : ℝ), abs_clampedLlr_le μ ν n⟩ le_rfl))
        exact h_obj_gt.trans_le h_obj_le_sup
    · rw [klDiv_of_not_ac h_ac, EReal.coe_ennreal_top, top_le_iff]
      rw [EReal.eq_top_iff_forall_lt]
      intro y
      have h_exists : ∃ s : Set S, μ s = 0 ∧ ν s ≠ 0 := by
        by_contra h
        apply h_ac
        intro s hs
        by_contra hν
        exact h ⟨s, hs, hν⟩
      obtain ⟨s, hμs, hνs⟩ := h_exists
      obtain ⟨A, hsA, hA_meas, hμA⟩ := exists_measurable_superset_of_null hμs
      have hνA_ne : ν A ≠ 0 := fun h0 => hνs (measure_mono_null hsA h0)
      let g : ℕ → S → ℝ := fun n => A.indicator fun _ => (n : ℝ)
      have hg_meas : ∀ n, Measurable (g n) := fun n => measurable_const.indicator hA_meas
      have hg_bound : ∀ n, ∃ C, ∀ x, |g n x| ≤ C := by
        intro n
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        refine ⟨(n : ℝ), fun x => ?_⟩
        by_cases hx : x ∈ A
        · simp [g, Set.indicator_of_mem hx, abs_of_nonneg hn]
        · simp [g, Set.indicator_of_notMem hx]
      have h_ae_notA : ∀ᵐ x ∂μ, x ∉ A := by
        rw [ae_iff]
        simpa using hμA
      have h_cumul_zero : ∀ n, cumulantFunctional μ (g n) = 0 := by
        intro n
        rw [cumulantFunctional]
        have h_exp_ae : (fun x => ENNReal.ofReal (Real.exp (g n x))) =ᵐ[μ] fun _ => (1 : ℝ≥0∞) := by
          filter_upwards [h_ae_notA] with x hx
          simp [g, Set.indicator_of_notMem hx]
        rw [lintegral_congr_ae h_exp_ae]
        simp
      have h_int_g : ∀ n, ∫ x, g n x ∂ν = (n : ℝ) * ν.real A := by
        intro n
        rw [show g n = A.indicator (fun _ => (n : ℝ)) from rfl,
          integral_indicator_const (n : ℝ) hA_meas]
        simp [smul_eq_mul, mul_comm]
      have h_real_pos : 0 < ν.real A := by
        rw [measureReal_def]
        exact ENNReal.toReal_pos hνA_ne (measure_ne_top ν A)
      obtain ⟨n, hn⟩ := exists_nat_gt (y / ν.real A)
      have h_gt : y < (n : ℝ) * ν.real A := (div_lt_iff₀ h_real_pos).mp hn
      have h_obj_gt : (y : EReal) < ((∫ x, g n x ∂ν : ℝ) : EReal) - cumulantFunctional μ (g n) := by
        rw [h_int_g n, h_cumul_zero n]
        simpa using EReal.coe_lt_coe h_gt
      have h_obj_le_sup : ((∫ x, g n x ∂ν : ℝ) : EReal) - cumulantFunctional μ (g n) ≤
          ⨆ (f : S → ℝ) (_ : Measurable f) (_ : ∃ C, ∀ s, |f s| ≤ C),
            ((∫ s, f s ∂ν : ℝ) : EReal) - cumulantFunctional μ f :=
        le_iSup_of_le (g n) (le_iSup_of_le (hg_meas n) (le_iSup_of_le (hg_bound n) le_rfl))
      exact h_obj_gt.trans_le h_obj_le_sup

end MainTheorem

end Kallenberg.Internal.LargeDeviations
