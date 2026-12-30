/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.RandomWalk.RenewalDefinitions

/-! # Auxiliary results ([kallenberg2021], 12.24 (i))

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.RenewalTheorem`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Renewal

/-! ### Measurability and local boundedness of `f ∗ μ̄` -/

/-- The integrand `(t, s) ↦ 1_{0 ≤ s ≤ t} f(t - s)` on `ℝ≥0 × ℝ`. -/
private noncomputable def halfLineConvIntegrand (f : ℝ≥0 → ℝ) (t : ℝ≥0) (s : ℝ) : ℝ :=
  if s ∈ Set.Icc (0 : ℝ) (t : ℝ) then f (t - s.toNNReal) else 0

/-- The half-line convolution is the integral of the indicator integrand. -/
private lemma halfLineConv_eq_integral (f : ℝ≥0 → ℝ) (ρ : Measure ℝ) (t : ℝ≥0) :
    halfLineConv f ρ t = ∫ s : ℝ, halfLineConvIntegrand f t s ∂ρ := by
  rw [halfLineConv, ← integral_indicator measurableSet_Icc]
  exact integral_congr_ae (Eventually.of_forall fun s => by
    simp [halfLineConvIntegrand, Set.indicator])

/-- Shifting the convolution integrand by `y ≥ 0` produces the half-line convolution of the same
integrand over the shifted tail. -/
private lemma halfLineConv_shift_integral {ρ : Measure ℝ} (hρ : ρ (Set.Iio 0) = 0)
    (f : ℝ≥0 → ℝ) (t : ℝ≥0) {y : ℝ} (hy : 0 ≤ y) :
    ∫ z : ℝ, halfLineConvIntegrand f t (y + z) ∂ρ =
      halfLineConvIntegrand (halfLineConv f ρ) t y := by
  by_cases hyt : y ≤ (t : ℝ)
  · have hymem : y ∈ Set.Icc (0 : ℝ) (t : ℝ) := ⟨hy, hyt⟩
    rw [halfLineConvIntegrand, ite_eq_left hymem, halfLineConv, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [ae_nonneg_of_measure_Iio_eq_zero hρ] with z hz
    set u : ℝ≥0 := t - y.toNNReal with hu_def
    have hy_nn : (y.toNNReal : ℝ) = y := Real.coe_toNNReal y hy
    have hz_nn : (z.toNNReal : ℝ) = z := Real.coe_toNNReal z hz
    have hy_le_nn : y.toNNReal ≤ t := by
      rw [← NNReal.coe_le_coe]
      simpa [hy_nn] using hyt
    have hu_coe : (u : ℝ) = (t : ℝ) - y := by
      rw [hu_def, NNReal.coe_sub hy_le_nn, hy_nn]
    have hnn : (y + z).toNNReal = y.toNNReal + z.toNNReal := by
      apply NNReal.coe_inj.mp
      rw [NNReal.coe_add, Real.coe_toNNReal (y + z) (add_nonneg hy hz), hy_nn, hz_nn]
    by_cases hyz : y + z ≤ (t : ℝ)
    · have hmem : y + z ∈ Set.Icc (0 : ℝ) (t : ℝ) := ⟨add_nonneg hy hz, hyz⟩
      have hzmem : z ∈ Set.Icc (0 : ℝ) ((u : ℝ)) := by
        refine ⟨hz, ?_⟩
        rw [hu_coe]
        linarith
      rw [halfLineConvIntegrand, ite_eq_left hmem, Set.indicator_of_mem hzmem]
      have h_eq_nn : t - (y + z).toNNReal = u - z.toNNReal := by
        apply NNReal.coe_inj.mp
        have h1 : (y + z).toNNReal ≤ t := by
          rw [← NNReal.coe_le_coe]
          rwa [Real.coe_toNNReal (y + z) (add_nonneg hy hz)]
        have h2 : z.toNNReal ≤ u := by
          rw [← NNReal.coe_le_coe]
          rw [hz_nn, hu_coe]
          linarith
        rw [NNReal.coe_sub h1, NNReal.coe_sub h2, hu_coe,
          Real.coe_toNNReal (y + z) (add_nonneg hy hz), hz_nn]
        ring
      rw [h_eq_nn]
    · have hmem : ¬ (y + z ∈ Set.Icc (0 : ℝ) (t : ℝ)) := by
        intro h; exact hyz h.2
      have hzmem : ¬ (z ∈ Set.Icc (0 : ℝ) ((u : ℝ))) := by
        intro h
        apply hyz
        have hz_le : z ≤ (u : ℝ) := h.2
        have hzu : z ≤ (t : ℝ) - y := by simpa [hu_coe] using hz_le
        linarith
      rw [halfLineConvIntegrand, ite_eq_right hmem, Set.indicator_of_notMem hzmem]
  · have hmem : ¬ (y ∈ Set.Icc (0 : ℝ) (t : ℝ)) := by
      intro h; exact hyt h.2
    rw [halfLineConvIntegrand, ite_eq_right hmem]
    have hzero : (fun z : ℝ => halfLineConvIntegrand f t (y + z)) =ᵐ[ρ] fun _ => 0 := by
      filter_upwards [ae_nonneg_of_measure_Iio_eq_zero hρ] with z hz
      have hmem' : ¬ (y + z ∈ Set.Icc (0 : ℝ) (t : ℝ)) := by
        intro h
        exact hyt (le_trans (le_add_of_nonneg_right hz) h.2)
      simp [halfLineConvIntegrand, hmem']
    rw [integral_congr_ae hzero, integral_zero]

/-- Convolution of half-line convolutions for probability measures supported on `[0, ∞)`. -/
private lemma halfLineConv_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0)
    {f : ℝ≥0 → ℝ} (hf : Measurable f) (hfb : IsLocallyBoundedFun f) (t : ℝ≥0) :
    halfLineConv f (ν ∗ μ) t = halfLineConv (halfLineConv f ν) μ t := by
  rcases hfb t with ⟨C, hC⟩
  have hCnonneg : 0 ≤ C := le_trans (abs_nonneg _) (hC 0 (by exact zero_le))
  have hKmeas : Measurable (halfLineConvIntegrand f t) := by
    unfold halfLineConvIntegrand
    refine Measurable.ite measurableSet_Icc ?_ measurable_const
    exact hf.comp (measurable_const.sub (continuous_real_toNNReal.measurable))
  have hKbound : ∀ s : ℝ, ‖halfLineConvIntegrand f t s‖ ≤ C := by
    intro s
    by_cases hs : s ∈ Set.Icc (0 : ℝ) (t : ℝ)
    · rw [halfLineConvIntegrand, ite_eq_left hs, Real.norm_eq_abs]
      exact hC (t - s.toNNReal) (by exact tsub_le_self (a := t) (b := s.toNNReal))
    · rw [halfLineConvIntegrand, ite_eq_right hs]
      simpa using hCnonneg
  have hKint_νμ : Integrable (halfLineConvIntegrand f t) (ν ∗ μ) :=
    Integrable.of_bound hKmeas.aestronglyMeasurable C (ae_of_all _ hKbound)
  have hKint_μν : Integrable (halfLineConvIntegrand f t) (μ ∗ ν) := by
    rw [Measure.conv_comm μ ν]
    exact hKint_νμ
  rw [halfLineConv_eq_integral f (ν ∗ μ) t, Measure.conv_comm ν μ, integral_conv hKint_μν,
    halfLineConv_eq_integral (halfLineConv f ν) μ t]
  apply integral_congr_ae
  filter_upwards [ae_nonneg_of_measure_Iio_eq_zero hμ] with y hy
  exact halfLineConv_shift_integral hν f t hy

/-- At order `0`, `f ∗ δ₀ = f`. -/
private lemma halfLineConv_convPower_zero (f : ℝ≥0 → ℝ) (μ : Measure ℝ) (t : ℝ≥0) :
    halfLineConv f (μ.convPower 0) t = f t := by
  rw [Measure.convPower, halfLineConv_eq_integral f (Measure.dirac (0 : ℝ)) t, integral_dirac]
  have hmem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (t : ℝ) := ⟨le_refl 0, t.coe_nonneg⟩
  simp [halfLineConvIntegrand, hmem]

/-- The convolution powers satisfy the recursive renewal equation. -/
private lemma halfLineConv_convPower_succ (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) {f : ℝ≥0 → ℝ} (hf : Measurable f) (hfb : IsLocallyBoundedFun f) (n : ℕ)
    (t : ℝ≥0) :
    halfLineConv f (μ.convPower (n + 1)) t =
      halfLineConv (halfLineConv f (μ.convPower n)) μ t := by
  let hprob : IsProbabilityMeasure (μ.convPower n) := isProbabilityMeasure_convPower μ n
  change halfLineConv f ((μ.convPower n) ∗ μ) t = _
  exact halfLineConv_conv hμ (convPower_Iio_eq_zero hμ n) hf hfb t

/-- The integrand of the half-line convolution is measurable when `f` is measurable. -/
private lemma measurable_halfLineConvIntegrand {f : ℝ≥0 → ℝ} (hf : Measurable f) (t : ℝ≥0) :
    Measurable (halfLineConvIntegrand f t) := by
  unfold halfLineConvIntegrand
  refine Measurable.ite measurableSet_Icc ?_ measurable_const
  exact hf.comp (measurable_const.sub (continuous_real_toNNReal.measurable))

/-- Half-line convolution is measurable when `f` is measurable. -/
private lemma measurable_halfLineConv (ρ : Measure ℝ) [SFinite ρ] {f : ℝ≥0 → ℝ} (hf : Measurable f) :
    Measurable (halfLineConv f ρ) := by
  have hset : MeasurableSet {p : ℝ≥0 × ℝ | p.2 ∈ Set.Icc (0 : ℝ) (p.1 : ℝ)} := by
    simp only [Set.mem_Icc]
    exact (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_subtype_coe.comp measurable_fst))
  have hmeas : Measurable (Function.uncurry (halfLineConvIntegrand f)) := by
    have hcomp : Measurable fun p : ℝ≥0 × ℝ => f (p.1 - p.2.toNNReal) := by
      exact hf.comp (measurable_fst.sub (continuous_real_toNNReal.measurable.comp measurable_snd))
    exact Measurable.ite hset hcomp measurable_const
  have hsm : StronglyMeasurable (Function.uncurry (halfLineConvIntegrand f)) := hmeas.stronglyMeasurable
  have hint : StronglyMeasurable fun t : ℝ≥0 => ∫ s : ℝ, halfLineConvIntegrand f t s ∂ρ :=
    hsm.integral_prod_right
  rw [show halfLineConv f ρ = fun t => ∫ s, halfLineConvIntegrand f t s ∂ρ from
    funext (halfLineConv_eq_integral f ρ)]
  exact hint.measurable

/-- Bound for a half-line convolution by a bound on `f` and the mass of `[0, u]`. -/
private lemma abs_halfLineConv_le (f : ℝ≥0 → ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {t : ℝ≥0} {C : ℝ} (hC : ∀ u ≤ t, |f u| ≤ C) {u : ℝ≥0} (hu : u ≤ t) :
    |halfLineConv f ρ u| ≤ C * ρ.real (Set.Icc (0 : ℝ) (u : ℝ)) := by
  have hfin : ρ (Set.Icc (0 : ℝ) (u : ℝ)) < ⊤ := measure_lt_top ρ _
  rw [halfLineConv]
  have hle : ∀ s ∈ Set.Icc (0 : ℝ) (u : ℝ), ‖f (u - s.toNNReal)‖ ≤ C := by
    intro s hs
    rw [Real.norm_eq_abs]
    exact hC (u - s.toNNReal) (le_trans tsub_le_self hu)
  exact norm_setIntegral_le_of_norm_le_const hfin hle

/-- The half-line convolution against the renewal measure is the sum of the convolutions against
the convolution powers. -/
private lemma halfLineConv_renewalMeasure_eq_tsum (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hne : μ ≠ Measure.dirac 0)
    {f : ℝ≥0 → ℝ} (hf : Measurable f) (hfb : IsLocallyBoundedFun f) (t : ℝ≥0) :
    halfLineConv f μ.renewalMeasure t = ∑' n, halfLineConv f (μ.convPower n) t := by
  rcases hfb t with ⟨C, hC⟩
  have hCnonneg : 0 ≤ C := le_trans (abs_nonneg _) (hC 0 (by exact zero_le))
  have hKmeas : Measurable (halfLineConvIntegrand f t) := measurable_halfLineConvIntegrand hf t
  have hKbound : ∀ s : ℝ, ‖halfLineConvIntegrand f t s‖ ≤ C := by
    intro s
    by_cases hs : s ∈ Set.Icc (0 : ℝ) (t : ℝ)
    · rw [halfLineConvIntegrand, ite_eq_left hs, Real.norm_eq_abs]
      exact hC (t - s.toNNReal) tsub_le_self
    · rw [halfLineConvIntegrand, ite_eq_right hs]
      simpa using hCnonneg
  have hKintOn : IntegrableOn (halfLineConvIntegrand f t) (Set.Icc (0 : ℝ) (t : ℝ)) μ.renewalMeasure := by
    let hfin : IsFiniteMeasure (μ.renewalMeasure.restrict (Set.Icc (0 : ℝ) (t : ℝ))) :=
      ⟨by simpa [Measure.restrict_apply_univ] using renewalMeasure_Icc_lt_top hμ hne t⟩
    exact Integrable.of_bound hKmeas.aestronglyMeasurable C (ae_of_all _ hKbound)
  have hsupp : Function.support (halfLineConvIntegrand f t) ⊆ Set.Icc (0 : ℝ) (t : ℝ) := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    exact hx (by simp [halfLineConvIntegrand, hnot])
  have hKint : Integrable (halfLineConvIntegrand f t) μ.renewalMeasure :=
    (integrableOn_iff_integrable_of_support_subset hsupp).mp hKintOn
  change Integrable (halfLineConvIntegrand f t) (Measure.sum fun n => μ.convPower n) at hKint
  rw [halfLineConv_eq_integral f μ.renewalMeasure t]
  change ∫ s : ℝ, halfLineConvIntegrand f t s ∂(Measure.sum fun n => μ.convPower n) = _
  rw [integral_sum_measure hKint]
  exact tsum_congr fun n => (halfLineConv_eq_integral f (μ.convPower n) t).symm

/-- Swapping the integral and the series for the solution of the renewal equation. -/
private lemma halfLineConv_halfLineConv_renewalMeasure_eq_tsum (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hne : μ ≠ Measure.dirac 0)
    {f : ℝ≥0 → ℝ} (hf : Measurable f) (hfb : IsLocallyBoundedFun f) (t : ℝ≥0) :
    halfLineConv (halfLineConv f μ.renewalMeasure) μ t =
      ∑' n, halfLineConv (halfLineConv f (μ.convPower n)) μ t := by
  rcases hfb t with ⟨C, hC⟩
  have hCnonneg : 0 ≤ C := le_trans (abs_nonneg _) (hC 0 (by exact zero_le))
  let F : ℝ≥0 → ℝ := halfLineConv f μ.renewalMeasure
  let Fn : ℕ → ℝ≥0 → ℝ := fun n => halfLineConv f (μ.convPower n)
  let G : ℕ → ℝ → ℝ := fun n s => halfLineConvIntegrand (Fn n) t s
  have hFn_meas : ∀ n, Measurable (Fn n) := by
    intro n
    let hprob : IsProbabilityMeasure (μ.convPower n) := isProbabilityMeasure_convPower μ n
    exact measurable_halfLineConv (μ.convPower n) hf
  have hG_meas : ∀ n, Measurable (G n) := fun n =>
    measurable_halfLineConvIntegrand (hFn_meas n) t
  have hG_bound : ∀ n (s : ℝ),
      ‖G n s‖ ≤ C * (μ.convPower n).real (Set.Icc (0 : ℝ) (t : ℝ)) := by
    intro n s
    let hprob : IsProbabilityMeasure (μ.convPower n) := isProbabilityMeasure_convPower μ n
    by_cases hs : s ∈ Set.Icc (0 : ℝ) (t : ℝ)
    · dsimp only [G]
      rw [halfLineConvIntegrand, ite_eq_left hs, Real.norm_eq_abs]
      calc
        |Fn n (t - s.toNNReal)|
            ≤ C * (μ.convPower n).real (Set.Icc (0 : ℝ) ((t - s.toNNReal : ℝ≥0) : ℝ)) := by
              apply abs_halfLineConv_le f (μ.convPower n) hC (by exact tsub_le_self (a := t) (b := s.toNNReal))
        _ ≤ C * (μ.convPower n).real (Set.Icc (0 : ℝ) (t : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ hCnonneg
              exact measureReal_mono (Set.Icc_subset_Icc_right (by exact tsub_le_self (a := t) (b := s.toNNReal)))
    · dsimp only [G]
      rw [halfLineConvIntegrand, ite_eq_right hs]
      simpa using mul_nonneg hCnonneg
        (measureReal_nonneg (μ := μ.convPower n) (s := Set.Icc (0 : ℝ) (t : ℝ)))
  have hG_int : ∀ n, Integrable (G n) μ := fun n =>
    Integrable.of_bound (hG_meas n).aestronglyMeasurable _ (ae_of_all _ (hG_bound n))
  have hsum_nn : ∑' n, (μ.convPower n) (Set.Icc (0 : ℝ) (t : ℝ)) ≠ ⊤ := by
    rw [← Measure.sum_apply (fun n => μ.convPower n) measurableSet_Icc]
    exact (renewalMeasure_Icc_lt_top hμ hne t).ne
  have hsummable_real : Summable (fun n => (μ.convPower n).real (Set.Icc (0 : ℝ) (t : ℝ))) := by
    have h1 : Summable (fun n => ((μ.convPower n) (Set.Icc (0 : ℝ) (t : ℝ))).toReal) :=
      ENNReal.summable_toReal hsum_nn
    simpa [Measure.real_def] using h1
  have hsummable_bound : Summable (fun n => C * (μ.convPower n).real (Set.Icc (0 : ℝ) (t : ℝ))) :=
    hsummable_real.mul_left C
  have hnorm_le : ∀ n, ∫ s : ℝ, ‖G n s‖ ∂μ ≤
      C * (μ.convPower n).real (Set.Icc (0 : ℝ) (t : ℝ)) := by
    intro n
    calc
      ∫ s : ℝ, ‖G n s‖ ∂μ ≤ ∫ s : ℝ, C * (μ.convPower n).real (Set.Icc (0 : ℝ) (t : ℝ)) ∂μ :=
        integral_mono_ae (hG_int n).norm (integrable_const _) (ae_of_all _ (hG_bound n))
      _ = C * (μ.convPower n).real (Set.Icc (0 : ℝ) (t : ℝ)) := by
        rw [integral_const]
        simp [Measure.real_def, measure_univ, smul_eq_mul]
  have hsum_norm : Summable (fun n => ∫ s : ℝ, ‖G n s‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg (fun s => norm_nonneg (G n s))) hnorm_le hsummable_bound
  have hswap : ∑' n, ∫ s : ℝ, G n s ∂μ = ∫ s : ℝ, ∑' n, G n s ∂μ :=
    integral_tsum_of_summable_integral_norm hG_int hsum_norm
  calc
    halfLineConv F μ t = ∫ s : ℝ, halfLineConvIntegrand F t s ∂μ := halfLineConv_eq_integral F μ t
    _ = ∫ s : ℝ, ∑' n, G n s ∂μ := by
          apply integral_congr_ae
          filter_upwards with s
          by_cases hs : s ∈ Set.Icc (0 : ℝ) (t : ℝ)
          · rw [halfLineConvIntegrand, ite_eq_left hs]
            have htsum : ∑' n, G n s = ∑' n, Fn n (t - s.toNNReal) := by
              congr 1 with n
              dsimp only [G]
              rw [halfLineConvIntegrand, ite_eq_left hs]
            rw [htsum]
            exact halfLineConv_renewalMeasure_eq_tsum μ hμ hne hf hfb (t - s.toNNReal)
          · rw [halfLineConvIntegrand, ite_eq_right hs]
            have hzero : ∀ n, G n s = 0 := by
              intro n
              dsimp only [G]
              rw [halfLineConvIntegrand, ite_eq_right hs]
            simp [hzero]
    _ = ∑' n, ∫ s : ℝ, G n s ∂μ := hswap.symm
    _ = ∑' n, halfLineConv (halfLineConv f (μ.convPower n)) μ t := by
          apply tsum_congr
          intro n
          exact (halfLineConv_eq_integral (Fn n) μ t).symm

/-- The solution `f ∗ μ̄` satisfies the renewal equation. -/
private lemma renewalEquation_halfLineConv_renewalMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hne : μ ≠ Measure.dirac 0)
    {f : ℝ≥0 → ℝ} (hf : Measurable f) (hfb : IsLocallyBoundedFun f) (t : ℝ≥0) :
    halfLineConv f μ.renewalMeasure t =
      f t + halfLineConv (halfLineConv f μ.renewalMeasure) μ t := by
  rcases hfb t with ⟨C, hC⟩
  have hCnonneg : 0 ≤ C := le_trans (abs_nonneg _) (hC 0 (by exact zero_le))
  let F : ℝ≥0 → ℝ := halfLineConv f μ.renewalMeasure
  let Fn : ℕ → ℝ≥0 → ℝ := fun n => halfLineConv f (μ.convPower n)
  have hpoint : F t = ∑' n, Fn n t :=
    halfLineConv_renewalMeasure_eq_tsum μ hμ hne hf hfb t
  have hFn_bound : ∀ n, |Fn n t| ≤ C * (μ.convPower n).real (Set.Icc (0 : ℝ) (t : ℝ)) := by
    intro n
    let hprob : IsProbabilityMeasure (μ.convPower n) := isProbabilityMeasure_convPower μ n
    exact abs_halfLineConv_le f (μ.convPower n) hC (le_refl t)
  have hsum_nn : ∑' n, (μ.convPower n) (Set.Icc (0 : ℝ) (t : ℝ)) ≠ ⊤ := by
    rw [← Measure.sum_apply (fun n => μ.convPower n) measurableSet_Icc]
    exact (renewalMeasure_Icc_lt_top hμ hne t).ne
  have hsummable_real : Summable (fun n => (μ.convPower n).real (Set.Icc (0 : ℝ) (t : ℝ))) := by
    have h1 : Summable (fun n => ((μ.convPower n) (Set.Icc (0 : ℝ) (t : ℝ))).toReal) :=
      ENNReal.summable_toReal hsum_nn
    simpa [Measure.real_def] using h1
  have hsummable_Fn : Summable (fun n => Fn n t) :=
    Summable.of_norm_bounded (hsummable_real.mul_left C) (fun n => by
      rw [Real.norm_eq_abs]
      exact hFn_bound n)
  have hsummable_tail : Summable (fun n => Fn (n + 1) t) :=
    hsummable_Fn.comp_injective Nat.succ_injective
  calc
    F t = ∑' n, Fn n t := hpoint
    _ = Fn 0 t + ∑' n, Fn (n + 1) t := tsum_eq_zero_add' hsummable_tail
    _ = f t + ∑' n, halfLineConv (Fn n) μ t := by
          dsimp only [Fn]
          rw [halfLineConv_convPower_zero f μ t]
          congr 1
          apply tsum_congr
          intro n
          exact halfLineConv_convPower_succ μ hμ hf hfb n t
    _ = f t + halfLineConv F μ t := by
          rw [halfLineConv_halfLineConv_renewalMeasure_eq_tsum μ hμ hne hf hfb t]

/-- `f ∗ μ̄` is locally bounded when `f` is locally bounded. -/
private lemma locallyBounded_halfLineConv_renewalMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hne : μ ≠ Measure.dirac 0) (f : ℝ≥0 → ℝ)
    (hfb : IsLocallyBoundedFun f) : IsLocallyBoundedFun (halfLineConv f μ.renewalMeasure) := by
  intro t
  rcases hfb t with ⟨C, hC⟩
  have hCnonneg : 0 ≤ C := le_trans (abs_nonneg _) (hC 0 (by exact zero_le))
  refine ⟨C * (μ.renewalMeasure (Set.Icc (0 : ℝ) (t : ℝ))).toReal, ?_⟩
  intro u hu
  have hfin_u : μ.renewalMeasure (Set.Icc (0 : ℝ) (u : ℝ)) < ⊤ := renewalMeasure_Icc_lt_top hμ hne u
  have hfin_t : μ.renewalMeasure (Set.Icc (0 : ℝ) (t : ℝ)) < ⊤ := renewalMeasure_Icc_lt_top hμ hne t
  have hbound : |halfLineConv f μ.renewalMeasure u| ≤
      C * (μ.renewalMeasure (Set.Icc (0 : ℝ) (u : ℝ))).toReal := by
    rw [halfLineConv]
    have hle : ∀ s ∈ Set.Icc (0 : ℝ) (u : ℝ), ‖f (u - s.toNNReal)‖ ≤ C := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1
      have hsu : s ≤ (u : ℝ) := hs.2
      have hsub_le : u - s.toNNReal ≤ u := by
        apply tsub_le_self
      rw [Real.norm_eq_abs] -- maybe simp [Real.norm_eq_abs]
      exact hC (u - s.toNNReal) (le_trans hsub_le hu)
    exact norm_setIntegral_le_of_norm_le_const hfin_u hle
  have hmono : (μ.renewalMeasure (Set.Icc (0 : ℝ) (u : ℝ))).toReal ≤
      (μ.renewalMeasure (Set.Icc (0 : ℝ) (t : ℝ))).toReal := by
    apply ENNReal.toReal_mono hfin_t.ne
    exact measure_mono (Set.Icc_subset_Icc_right hu)
  refine le_trans hbound ?_
  exact mul_le_mul_of_nonneg_left hmono hCnonneg

/-- A measurable locally bounded function is integrable against `μ` after the half-line change of
variables. -/
private lemma integrableOn_halfLineConv_of_measurable_locallyBounded {G : ℝ≥0 → ℝ}
    (hGm : Measurable G) (hGb : IsLocallyBoundedFun G) (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ ↦ G (t - s.toNNReal)) (Set.Icc (0 : ℝ) (t : ℝ)) μ := by
  rcases hGb t with ⟨C, hC⟩
  have hmeas : Measurable fun s : ℝ => G (t - s.toNNReal) :=
    hGm.comp (measurable_const.sub (continuous_real_toNNReal.measurable))
  have hfin : IsFiniteMeasure (μ.restrict (Set.Icc (0 : ℝ) (t : ℝ))) := inferInstance
  exact Integrable.of_bound hmeas.aestronglyMeasurable C (ae_of_all _ fun s => by
    rw [Real.norm_eq_abs]
    exact hC (t - s.toNNReal) tsub_le_self)

/-- A locally bounded solution of the homogeneous renewal equation vanishes. -/
private lemma uniqueness_contraction (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hne : μ ≠ Measure.dirac 0)
    (D : ℝ≥0 → ℝ) (hDb : IsLocallyBoundedFun D) (hDeq : ∀ t, D t = halfLineConv D μ t)
    (T : ℝ≥0) : ∀ t ≤ T, D t = 0 := by
  let q : ℝ := ∫ x : ℝ, Real.exp (-x) ∂μ
  have hint_exp : Integrable (fun x : ℝ => Real.exp (-x)) μ := by
    refine Integrable.of_bound
      (by fun_prop : Measurable fun x : ℝ => Real.exp (-x)).aestronglyMeasurable 1 ?_
    filter_upwards [ae_nonneg_of_measure_Iio_eq_zero hμ] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hof := ofReal_integral_eq_lintegral_ofReal hint_exp (Eventually.of_forall fun x => (Real.exp_pos _).le)
  have hq_lt_one : q < 1 := by
    have hlin := lintegral_exp_neg_lt_one hμ hne
    rw [show ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-x)) ∂μ = ENNReal.ofReal q from hof.symm] at hlin
    exact ENNReal.ofReal_lt_one.mp hlin
  let S : Set ℝ := {x : ℝ | ∃ u : ℝ≥0, u ≤ T ∧ x = Real.exp (-(u : ℝ)) * |D u|}
  have hSne : S.Nonempty := ⟨Real.exp (-(0 : ℝ)) * |D 0|, 0, (by exact zero_le), rfl⟩
  rcases hDb T with ⟨C, hC⟩
  have hCnonneg : 0 ≤ C := le_trans (abs_nonneg _) (hC 0 (by exact zero_le))
  have hSbdd : BddAbove S := by
    refine ⟨C, ?_⟩
    rintro x ⟨u, hu, rfl⟩
    have hexp_le : Real.exp (-(u : ℝ)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by have := u.coe_nonneg; linarith)
    calc
      Real.exp (-(u : ℝ)) * |D u| ≤ 1 * C :=
        mul_le_mul hexp_le (hC u hu) (abs_nonneg _) (by norm_num)
      _ = C := one_mul C
  let M : ℝ := sSup S
  have hmem0 : Real.exp (-(0 : ℝ)) * |D 0| ∈ S := ⟨0, (by exact zero_le), rfl⟩
  have hM_nonneg : 0 ≤ M := le_trans (by positivity) (le_csSup hSbdd hmem0)
  have hM_upper : ∀ {u : ℝ≥0}, u ≤ T → Real.exp (-(u : ℝ)) * |D u| ≤ M := fun hu =>
    le_csSup hSbdd ⟨_, hu, rfl⟩
  have hstep : ∀ t : ℝ≥0, t ≤ T → Real.exp (-(t : ℝ)) * |D t| ≤ M * q := by
    intro t ht
    have h_abs_int : |D t| ≤ ∫ s in Set.Icc (0 : ℝ) (t : ℝ), |D (t - s.toNNReal)| ∂μ := by
      rw [hDeq t, halfLineConv]
      exact abs_integral_le_integral_abs
    have h1 : Real.exp (-(t : ℝ)) * |D t| ≤
        Real.exp (-(t : ℝ)) * ∫ s in Set.Icc (0 : ℝ) (t : ℝ), |D (t - s.toNNReal)| ∂μ :=
      mul_le_mul_of_nonneg_left h_abs_int (Real.exp_pos _).le
    have h2 : Real.exp (-(t : ℝ)) * ∫ s in Set.Icc (0 : ℝ) (t : ℝ), |D (t - s.toNNReal)| ∂μ =
        ∫ s in Set.Icc (0 : ℝ) (t : ℝ), Real.exp (-(t : ℝ)) * |D (t - s.toNNReal)| ∂μ := by
      rw [integral_const_mul]
    have h_integrand_le : ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ),
        Real.exp (-(t : ℝ)) * |D (t - s.toNNReal)| ≤ M * Real.exp (-s) := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1
      have hst : s ≤ (t : ℝ) := hs.2
      have hle_nn : s.toNNReal ≤ t := by
        rw [← NNReal.coe_le_coe]
        simpa [Real.coe_toNNReal s hs0] using hst
      have hu_coe : ((t - s.toNNReal : ℝ≥0) : ℝ) = (t : ℝ) - s := by
        rw [NNReal.coe_sub hle_nn, Real.coe_toNNReal s hs0]
      have h_exp_eq : Real.exp (-(t : ℝ)) =
          Real.exp (-((t - s.toNNReal : ℝ≥0) : ℝ)) * Real.exp (-s) := by
        rw [hu_coe, ← Real.exp_add]
        congr 1
        ring
      have hD_bound : Real.exp (-((t - s.toNNReal : ℝ≥0) : ℝ)) * |D (t - s.toNNReal)| ≤ M :=
        hM_upper (le_trans tsub_le_self ht)
      calc
        Real.exp (-(t : ℝ)) * |D (t - s.toNNReal)|
            = (Real.exp (-((t - s.toNNReal : ℝ≥0) : ℝ)) * |D (t - s.toNNReal)|) * Real.exp (-s) := by
              rw [h_exp_eq, mul_right_comm]
        _ ≤ M * Real.exp (-s) := mul_le_mul_of_nonneg_right hD_bound (Real.exp_pos _).le
    have h3 : ∫ s in Set.Icc (0 : ℝ) (t : ℝ), Real.exp (-(t : ℝ)) * |D (t - s.toNNReal)| ∂μ ≤
        ∫ s in Set.Icc (0 : ℝ) (t : ℝ), M * Real.exp (-s) ∂μ := by
      apply setIntegral_mono_of_nonneg (s := Set.Icc (0 : ℝ) (t : ℝ))
      · intro s hs
        exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
      · exact h_integrand_le
      · exact (hint_exp.const_mul M).integrableOn
    have h4 : ∫ s in Set.Icc (0 : ℝ) (t : ℝ), M * Real.exp (-s) ∂μ =
        M * ∫ s in Set.Icc (0 : ℝ) (t : ℝ), Real.exp (-s) ∂μ := by
      rw [integral_const_mul]
    have h5 : M * ∫ s in Set.Icc (0 : ℝ) (t : ℝ), Real.exp (-s) ∂μ ≤ M * q := by
      apply mul_le_mul_of_nonneg_left _ hM_nonneg
      exact setIntegral_le_integral hint_exp (ae_of_all _ fun s => (Real.exp_pos _).le)
    linarith
  have hM_le : M ≤ M * q := by
    apply csSup_le hSne
    rintro x ⟨u, hu, rfl⟩
    exact hstep u hu
  have hM_mul_le : M * q ≤ M := by
    calc
      M * q ≤ M * 1 := mul_le_mul_of_nonneg_left (le_of_lt hq_lt_one) hM_nonneg
      _ = M := mul_one M
  have hM_zero : M = 0 := by
    have hM_eq : M = M * q := le_antisymm hM_le hM_mul_le
    have hpos : 0 < 1 - q := by linarith
    have hmul : M * (1 - q) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (ne_of_gt hpos)
  intro t ht
  have hle : Real.exp (-(t : ℝ)) * |D t| ≤ 0 := by
    rw [hM_zero] at hM_upper
    exact hM_upper ht
  have hzero : Real.exp (-(t : ℝ)) * |D t| = 0 :=
    le_antisymm hle (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
  have habs : |D t| = 0 := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt (Real.exp_pos _))
  exact abs_eq_zero.mp habs

/-- Uniqueness of the locally bounded solution of the renewal equation. -/
private lemma renewalEquation_unique (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hne : μ ≠ Measure.dirac 0)
    {f : ℝ≥0 → ℝ} (hf : Measurable f) (hfb : IsLocallyBoundedFun f)
    (F : ℝ≥0 → ℝ) (hFb : IsLocallyBoundedFun F)
    (hFint : ∀ t : ℝ≥0, IntegrableOn (fun s : ℝ ↦ F (t - s.toNNReal)) (Set.Icc 0 (t : ℝ)) μ)
    (hFeq : ∀ t, F t = f t + halfLineConv F μ t) :
    F = halfLineConv f μ.renewalMeasure := by
  let hS : SFinite μ.renewalMeasure := sfinite_renewalMeasure_of_isProbabilityMeasure μ
  let G : ℝ≥0 → ℝ := halfLineConv f μ.renewalMeasure
  have hGm : Measurable G := measurable_halfLineConv μ.renewalMeasure hf
  have hGb : IsLocallyBoundedFun G := locallyBounded_halfLineConv_renewalMeasure μ hμ hne f hfb
  have hGeq : ∀ t, G t = f t + halfLineConv G μ t :=
    fun t => renewalEquation_halfLineConv_renewalMeasure μ hμ hne hf hfb t
  have hGint : ∀ t : ℝ≥0, IntegrableOn (fun s : ℝ ↦ G (t - s.toNNReal)) (Set.Icc 0 (t : ℝ)) μ :=
    fun t => integrableOn_halfLineConv_of_measurable_locallyBounded hGm hGb μ t
  let D : ℝ≥0 → ℝ := fun u => F u - G u
  have hDb : IsLocallyBoundedFun D := by
    intro t
    rcases hFb t with ⟨C1, hC1⟩
    rcases hGb t with ⟨C2, hC2⟩
    refine ⟨C1 + C2, ?_⟩
    intro u hu
    calc
      |D u| = |F u - G u| := rfl
      _ ≤ |F u| + |G u| := abs_sub _ _
      _ ≤ C1 + C2 := add_le_add (hC1 u hu) (hC2 u hu)
  have hDeq : ∀ t, D t = halfLineConv D μ t := by
    intro t
    have hsub := integral_sub (hFint t) (hGint t)
    dsimp [D]
    calc
      F t - G t = (f t + halfLineConv F μ t) - (f t + halfLineConv G μ t) := by
        rw [hFeq t, hGeq t]
      _ = halfLineConv F μ t - halfLineConv G μ t := by ring
      _ = (∫ s in Set.Icc (0 : ℝ) (t : ℝ), F (t - s.toNNReal) ∂μ) -
            ∫ s in Set.Icc (0 : ℝ) (t : ℝ), G (t - s.toNNReal) ∂μ := rfl
      _ = ∫ s in Set.Icc (0 : ℝ) (t : ℝ), (F (t - s.toNNReal) - G (t - s.toNNReal)) ∂μ := hsub.symm
      _ = halfLineConv D μ t := by
        rw [halfLineConv]
  have hDzero : ∀ u : ℝ≥0, D u = 0 := by
    intro u
    exact uniqueness_contraction μ hμ hne D hDb hDeq u u (le_refl u)
  funext u
  have hu := hDzero u
  dsimp [D] at hu
  linarith

/-- [kallenberg2021], Theorem 12.24 (i): let `μ ≠ δ₀` be a law on `[0, ∞)`, with renewal measure
`μ̄`, and let `f` be measurable and locally bounded on `[0, ∞)`. Then `F = f ∗ μ̄` is measurable and
locally bounded, it solves the renewal equation `F = f + F ∗ μ`, and it is the only locally bounded
solution. A solution is a function `F`, measurable or not, whose integrals `(F ∗ μ)_t` exist for all
`t`; this holds if `F` is measurable and locally bounded. -/
theorem renewalEquation_existsUnique {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ≥0 → ℝ}
    (hμ : μ (Set.Iio 0) = 0) (hne : μ ≠ Measure.dirac 0) (hf : Measurable f)
    (hfb : IsLocallyBoundedFun f) :
    (Measurable (halfLineConv f μ.renewalMeasure) ∧ IsLocallyBoundedFun (halfLineConv f μ.renewalMeasure) ∧
      ∀ t, halfLineConv f μ.renewalMeasure t = f t + halfLineConv (halfLineConv f μ.renewalMeasure) μ t) ∧
      ∀ F : ℝ≥0 → ℝ, IsLocallyBoundedFun F →
        (∀ t : ℝ≥0, IntegrableOn (fun s : ℝ ↦ F (t - s.toNNReal)) (Set.Icc 0 (t : ℝ)) μ) →
          (∀ t, F t = f t + halfLineConv F μ t) → F = halfLineConv f μ.renewalMeasure := by
  let hS : SFinite μ.renewalMeasure := sfinite_renewalMeasure_of_isProbabilityMeasure μ
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact measurable_halfLineConv μ.renewalMeasure hf
  · exact locallyBounded_halfLineConv_renewalMeasure μ hμ hne f hfb
  · intro t
    exact renewalEquation_halfLineConv_renewalMeasure μ hμ hne hf hfb t
  · intro F hFb hFint hFeq
    exact renewalEquation_unique μ hμ hne hf hfb F hFb hFint hFeq

end Kallenberg.Internal.Renewal
