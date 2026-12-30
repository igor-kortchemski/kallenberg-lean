/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.Internal.Renewal.StationaryDelay
public import Kallenberg.JumpProcess.Poisson
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Auxiliary results ([kallenberg2021], 12.19 (iii))

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.StationaryRenewal`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.unusedSectionVars false

universe u

namespace Kallenberg.Internal.Renewal

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ}

/-! ### Exponential law and equilibrium delay -/

/-- The exponential law has no mass on `(-∞, 0)`. -/
private lemma expMeasure_Iio_zero_node (c : ℝ) : expMeasure c (Set.Iio 0) = 0 := by
  change (volume.withDensity (exponentialPDF c)) (Set.Iio 0) = 0
  rw [withDensity_apply _ measurableSet_Iio]
  rw [setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0)]
  · simp
  · intro x hx
    exact exponentialPDF_of_neg hx

/-- The cumulative mass of the exponential law on `(-∞, t]`. -/
private lemma expMeasure_Iic_eq_node {c : ℝ} (hc : 0 < c) (t : ℝ) :
    expMeasure c (Set.Iic t) =
      if 0 ≤ t then ENNReal.ofReal (1 - Real.exp (-(c * t))) else 0 := by
  have : IsProbabilityMeasure (expMeasure c) := isProbabilityMeasure_expMeasure hc
  rw [← ofReal_cdf (expMeasure c) t, cdf_expMeasure_eq hc t]
  split_ifs <;> simp

/-- The tail mass of the exponential law on `(t, ∞)`. -/
private lemma expMeasure_Ioi_eq_node {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    expMeasure c (Set.Ioi t) = ENNReal.ofReal (Real.exp (-(c * t))) := by
  have : IsProbabilityMeasure (expMeasure c) := isProbabilityMeasure_expMeasure hc
  have hcompl : expMeasure c (Set.Ioi t) = 1 - expMeasure c (Set.Iic t) := by
    have h := measure_compl (μ := expMeasure c) (s := Set.Iic t) measurableSet_Iic
      (measure_ne_top _ _)
    simpa [Set.compl_Iic] using h
  rw [hcompl, expMeasure_Iic_eq_node hc t, ite_eq_left ht]
  rw [ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one]
  have hle : ENNReal.ofReal (Real.exp (-(c * t))) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hle]

/-- The mean of the exponential law of rate `c`. -/
private lemma lintegral_ofReal_id_expMeasure_node {c : ℝ} (hc : 0 < c) :
    ∫⁻ x, ENNReal.ofReal x ∂(expMeasure c) = ENNReal.ofReal c⁻¹ := by
  have hμ : expMeasure c (Set.Iio 0) = 0 := expMeasure_Iio_zero_node c
  have hnn : 0 ≤ᵐ[expMeasure c] (fun x : ℝ => x) :=
    ae_nonneg_of_measure_Iio_eq_zero hμ
  have hlayer := lintegral_eq_lintegral_meas_lt (expMeasure c) hnn aemeasurable_id
  have hcongr : (∫⁻ t in Set.Ioi (0 : ℝ), expMeasure c {a : ℝ | t < a}) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(c * t))) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change expMeasure c {a : ℝ | t < a} = ENNReal.ofReal (Real.exp (-(c * t)))
    rw [show {a : ℝ | t < a} = Set.Ioi t from rfl]
    exact expMeasure_Ioi_eq_node hc (le_of_lt ht)
  have hint_exp : IntegrableOn (fun t : ℝ => Real.exp (-(c * t))) (Set.Ioi 0) volume := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (a := -c) (by linarith) (0 : ℝ)
  have hnonneg_exp : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun t : ℝ => Real.exp (-(c * t))) :=
    ae_of_all _ fun t => (Real.exp_pos _).le
  have hreal := (ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Set.Ioi 0))
    hint_exp hnonneg_exp).symm
  have hval : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c * t)) = c⁻¹ := by
    have h := integral_exp_mul_Ioi (a := -c) (by linarith) (0 : ℝ)
    have h' : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c * t))) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp ((-c) * t) := by
      congr 1; funext t; ring_nf
    rw [h', h]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
    exact one_div c
  calc
    ∫⁻ x, ENNReal.ofReal x ∂(expMeasure c)
        = ∫⁻ t in Set.Ioi (0 : ℝ), expMeasure c {a : ℝ | t < a} := hlayer
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(c * t))) := hcongr
    _ = ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c * t))) := hreal
    _ = ENNReal.ofReal c⁻¹ := by rw [hval]

/-- The exponential law is its own equilibrium delay. -/
private lemma equilibriumDelay_expMeasure_node {c : ℝ} (hc : 0 < c) :
    (expMeasure c).equilibriumDelay = expMeasure c := by
  let M : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal x ∂(expMeasure c)
  have hM : M = ENNReal.ofReal c⁻¹ := lintegral_ofReal_id_expMeasure_node hc
  have hMinv : M⁻¹ = ENNReal.ofReal c := by
    rw [hM, ENNReal.ofReal_inv_of_pos hc, inv_inv]
  rw [Measure.equilibriumDelay, hMinv]
  have htail : (fun s : ℝ => expMeasure c (Set.Ioi s)) =ᵐ[volume.restrict (Set.Ici (0 : ℝ))]
      fun s : ℝ => ENNReal.ofReal (Real.exp (-(c * s))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact expMeasure_Ioi_eq_node hc hs
  rw [withDensity_congr_ae htail]
  have hmeas_exp : Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp (-(c * s)))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id).neg)
  rw [← withDensity_smul _ hmeas_exp]
  have hdensity_eq : (ENNReal.ofReal c • (fun s : ℝ => ENNReal.ofReal (Real.exp (-(c * s))))) =ᵐ[
      volume.restrict (Set.Ici (0 : ℝ))] exponentialPDF c := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [exponentialPDF_of_nonneg hs, ← ENNReal.ofReal_mul hc.le]
  rw [withDensity_congr_ae hdensity_eq]
  have hrestrict : (volume.restrict (Set.Ici (0 : ℝ))).withDensity (exponentialPDF c) =
      volume.withDensity (exponentialPDF c) := by
    rw [← withDensity_indicator measurableSet_Ici]
    congr 1
    funext x
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ici (0 : ℝ) from hx)]
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ici (0 : ℝ) from hx)]
      exact (exponentialPDF_of_neg (lt_of_not_ge hx)).symm
  rw [hrestrict]
  rfl

/-- A probability law on `[0, ∞)` equal to its own equilibrium delay is an exponential law. -/
private lemma eq_expMeasure_of_eq_equilibriumDelay_node {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0)
    (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ) (hfin : ∫⁻ x, ENNReal.ofReal x ∂μ < ∞)
    (heq : μ = μ.equilibriumDelay) :
    μ = expMeasure (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹.toReal := by
  let M : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal x ∂μ
  let c : ℝ := M⁻¹.toReal
  have hc : 0 < c := by
    refine ENNReal.toReal_pos_iff.mpr ⟨ENNReal.inv_pos.mpr (ne_of_lt hfin),
      ENNReal.inv_lt_top.mpr hpos⟩
  let G : ℝ → ℝ := fun t => (μ (Set.Ioi t)).toReal
  have htail_meas : Measurable (fun s : ℝ => μ (Set.Ioi s)) := by
    apply Antitone.measurable
    intro s t hst
    exact measure_mono (Set.Ioi_subset_Ioi hst)
  have hG_meas : Measurable G := ENNReal.measurable_toReal.comp htail_meas
  have hG_nonneg : ∀ t, 0 ≤ G t := fun t => ENNReal.toReal_nonneg
  have hG_le_one : ∀ t, G t ≤ 1 := by
    intro t
    have hle : μ (Set.Ioi t) ≤ 1 := by
      calc μ (Set.Ioi t) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have h := ENNReal.toReal_mono (by simp) hle
    simpa using h
  have hG_int : ∀ a b, IntervalIntegrable G volume a b := by
    intro a b
    rcases le_total a b with hab | hab
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      refine Measure.integrableOn_of_bounded (M := 1) measure_Icc_lt_top.ne
        hG_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
      rw [Real.norm_eq_abs, abs_of_nonneg (hG_nonneg x)]
      exact hG_le_one x
    · have hba : IntervalIntegrable G volume b a := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
        refine Measure.integrableOn_of_bounded (M := 1) measure_Icc_lt_top.ne
          hG_meas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
        rw [Real.norm_eq_abs, abs_of_nonneg (hG_nonneg x)]
        exact hG_le_one x
      exact hba.symm
  have hpart_interval : ∀ t : ℝ, 0 ≤ t →
      (∫ s in Set.Icc (0 : ℝ) t, G s) = ∫ s in (0 : ℝ)..t, G s := by
    intro t ht
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  have hG_eq : ∀ t : ℝ, 0 ≤ t → G t = 1 - c * ∫ s in (0 : ℝ)..t, G s := by
    intro t ht
    let T : ℝ≥0 := ⟨t, ht⟩
    have hspec := (equilibriumDelay_spec hμ hpos hfin).2.2 μ hμ
    have hμIcc := hspec.mpr heq T
    have hT : (T : ℝ) = t := rfl
    rw [hT] at hμIcc
    have hlin : (∫⁻ s in Set.Icc (0 : ℝ) t, μ (Set.Ioi s)).toReal =
        ∫ s in Set.Icc (0 : ℝ) t, G s := by
      have h := (integral_toReal (μ := volume.restrict (Set.Icc (0 : ℝ) (T : ℝ)))
        htail_meas.aemeasurable (Eventually.of_forall fun s => measure_lt_top _ _)).symm
      rw [hT] at h
      change (∫⁻ s in Set.Icc (0 : ℝ) t, μ (Set.Ioi s)).toReal =
        ∫ s in Set.Icc (0 : ℝ) t, (μ (Set.Ioi s)).toReal
      exact h
    have hμIcc_real : (μ (Set.Icc (0 : ℝ) t)).toReal =
        c * ∫ s in Set.Icc (0 : ℝ) t, G s := by
      rw [hμIcc, ENNReal.toReal_mul, hlin]
    have hIci : μ (Set.Ici (0 : ℝ)) = 1 := by
      have h := measure_compl (μ := μ) (s := Set.Iio (0 : ℝ)) measurableSet_Iio
        (measure_ne_top _ _)
      rw [Set.compl_Iio] at h
      simpa [hμ] using h
    have hdisj : Disjoint (Set.Icc (0 : ℝ) t) (Set.Ioi t) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact (not_lt_of_ge hx1.2) hx2
    have hunion : Set.Icc (0 : ℝ) t ∪ Set.Ioi t = Set.Ici 0 :=
      Set.Icc_union_Ioi_eq_Ici ht
    have hsum : μ (Set.Icc (0 : ℝ) t) + μ (Set.Ioi t) = 1 := by
      have h := measure_union (μ := μ) hdisj measurableSet_Ioi
      rw [hunion, hIci] at h
      exact h.symm
    have hμIoi_eq : μ (Set.Ioi t) = 1 - μ (Set.Icc (0 : ℝ) t) :=
      ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) (by rwa [add_comm] at hsum)
    have hμIoi_real : G t = 1 - (μ (Set.Icc (0 : ℝ) t)).toReal := by
      change (μ (Set.Ioi t)).toReal = 1 - (μ (Set.Icc (0 : ℝ) t)).toReal
      rw [hμIoi_eq, ENNReal.toReal_sub_of_le]
      · simp
      · have hle : μ (Set.Icc (0 : ℝ) t) ≤ 1 := by
          calc μ (Set.Icc (0 : ℝ) t) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
        exact hle
      · simp
    calc
      G t = 1 - (μ (Set.Icc (0 : ℝ) t)).toReal := hμIoi_real
      _ = 1 - c * ∫ s in Set.Icc (0 : ℝ) t, G s := by rw [hμIcc_real]
      _ = 1 - c * ∫ s in (0 : ℝ)..t, G s := by rw [hpart_interval t ht]
  have hprim_cont : Continuous (fun u : ℝ => ∫ s in (0 : ℝ)..u, G s) :=
    intervalIntegral.continuous_primitive hG_int 0
  have hrhs_cont : Continuous (fun u : ℝ => 1 - c * ∫ s in (0 : ℝ)..u, G s) :=
    continuous_const.sub (continuous_const.mul hprim_cont)
  have hG_contOn : ContinuousOn G (Set.Ici (0 : ℝ)) :=
    hrhs_cont.continuousOn.congr fun x hx => hG_eq x hx
  have hG_deriv : ∀ t : ℝ, 0 < t → HasDerivAt G (-c * G t) t := by
    intro t ht
    have hcontAt : ContinuousAt G t := hG_contOn.continuousAt (Ici_mem_nhds ht)
    have hprim_deriv : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, G s) (G t) t :=
      intervalIntegral.integral_hasDerivAt_right (hG_int 0 t)
        hG_meas.stronglyMeasurable.stronglyMeasurableAtFilter hcontAt
    have hrhs_deriv : HasDerivAt (fun u : ℝ => 1 - c * ∫ s in (0 : ℝ)..u, G s)
        (-(c * G t)) t :=
      (hprim_deriv.const_mul c).const_sub 1
    have hev : G =ᶠ[𝓝 t] (fun u : ℝ => 1 - c * ∫ s in (0 : ℝ)..u, G s) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact hG_eq u (le_of_lt hu)
    have h := hrhs_deriv.congr_of_eventuallyEq hev
    simpa [neg_mul] using h
  let H : ℝ → ℝ := fun t => Real.exp (c * t) * G t
  have hexp_cont : Continuous (fun t : ℝ => Real.exp (c * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hH_contOn : ContinuousOn H (Set.Ici (0 : ℝ)) :=
    hexp_cont.continuousOn.mul hG_contOn
  have hH_hasDeriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt H 0 t := by
    intro t ht
    have hexp_deriv : HasDerivAt (fun u : ℝ => Real.exp (c * u))
        (c * Real.exp (c * t)) t := by
      have h1 : HasDerivAt (fun u : ℝ => c * u) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      simpa [mul_comm] using h1.exp
    have hmul := hexp_deriv.mul (hG_deriv t ht)
    have hmul' : HasDerivAt H (c * Real.exp (c * t) * G t +
        Real.exp (c * t) * (-c * G t)) t := hmul
    exact hmul'.congr_deriv (by ring)
  have hH_diff : DifferentiableOn ℝ H (Set.Ioi (0 : ℝ)) :=
    fun t ht => (hH_hasDeriv t ht).differentiableAt.differentiableWithinAt
  have hH_deriv_zero : Set.EqOn (deriv H) 0 (Set.Ioi (0 : ℝ)) :=
    fun t ht => (hH_hasDeriv t ht).deriv
  have hH_const : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ), H x = H y :=
    fun x hx y hy => isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hH_diff
      hH_deriv_zero hx hy
  have hH0 : H 0 = 1 := by
    have hG0 : G 0 = 1 := by
      have h := hG_eq 0 le_rfl
      simpa using h
    dsimp [H]
    rw [hG0]
    simp
  have hH_one : ∀ t : ℝ, 0 ≤ t → H t = 1 := by
    intro t ht
    by_cases ht0 : t = 0
    · subst t
      exact hH0
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hcont0 : ContinuousWithinAt H (Set.Ici (0 : ℝ)) 0 :=
        hH_contOn 0 (Set.mem_Ici.mpr le_rfl)
      have hseq : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hseq' : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hseq
      have hmem : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n + 1 : ℝ) ∈ Set.Ici (0 : ℝ) :=
        Eventually.of_forall fun n => Set.mem_Ici.mpr (by positivity)
      have hseq'' : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop
          (𝓝[Set.Ici (0 : ℝ)] 0) := tendsto_nhdsWithin_iff.mpr ⟨hseq', hmem⟩
      have htend : Tendsto (fun n : ℕ => H ((1 : ℝ) / (n + 1 : ℝ))) atTop (𝓝 (H 0)) :=
        hcont0.tendsto.comp hseq''
      have heq_n : (fun n : ℕ => H t) =ᶠ[atTop]
          fun n : ℕ => H ((1 : ℝ) / (n + 1 : ℝ)) :=
        Eventually.of_forall fun n =>
          hH_const t htpos _ (Set.mem_Ioi.mpr (by positivity))
      have htend_const : Tendsto (fun n : ℕ => H t) atTop (𝓝 (H t)) := tendsto_const_nhds
      have htend_const' : Tendsto (fun n : ℕ => H ((1 : ℝ) / (n + 1 : ℝ))) atTop (𝓝 (H t)) :=
        htend_const.congr' heq_n
      have hEq : H t = H 0 := tendsto_nhds_unique htend_const' htend
      rw [hEq, hH0]
  have hG_exp : ∀ t : ℝ, 0 ≤ t → G t = Real.exp (-(c * t)) := by
    intro t ht
    have hHt1 : Real.exp (c * t) * G t = 1 := by
      have h := hH_one t ht
      simpa [H] using h
    have hinv : G t = (Real.exp (c * t))⁻¹ := eq_inv_of_mul_eq_one_right hHt1
    rw [hinv, ← Real.exp_neg]
  apply Measure.ext_of_Iic μ (expMeasure c)
  intro a
  by_cases ha : 0 ≤ a
  · have hcomp : μ (Set.Iic a) = 1 - μ (Set.Ioi a) := by
      have hdisj : Disjoint (Set.Iic a) (Set.Ioi a) := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        exact (not_lt_of_ge hx1) hx2
      have h1 := measure_union (μ := μ) hdisj measurableSet_Ioi
      rw [Set.Iic_union_Ioi, measure_univ] at h1
      exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) h1.symm
    have htoReal : (μ (Set.Iic a)).toReal = 1 - G a := by
      rw [hcomp, ENNReal.toReal_sub_of_le]
      · simp [G]
      · have hle : μ (Set.Ioi a) ≤ 1 := by
          calc μ (Set.Ioi a) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
        exact hle
      · simp
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Set.Iic a)), htoReal, hG_exp a ha,
      expMeasure_Iic_eq_node hc a, ite_eq_left ha]
  · have ha' : a < 0 := lt_of_not_ge ha
    have hμ_zero : μ (Set.Iic a) = 0 := by
      have hle : μ (Set.Iic a) ≤ μ (Set.Iio 0) := by
        apply measure_mono
        intro x hx
        exact lt_of_le_of_lt hx ha'
      simpa [hμ] using hle
    have hexp_zero : expMeasure c (Set.Iic a) = 0 := by
      rw [expMeasure_Iic_eq_node hc a]
      exact ite_eq_right ha
    rw [hμ_zero, hexp_zero]

/-! ### Occupations measures as sums of Dirac masses -/

/-- A nonnegative real belongs to the image of `B ⊆ ℝ≥0` iff its `ℝ≥0` version belongs to `B`. -/
private lemma mem_nnreal_image_iff_node {B : Set ℝ≥0} {x : ℝ} (hx : 0 ≤ x) :
    x ∈ (((↑) : ℝ≥0 → ℝ) '' B) ↔ Real.toNNReal x ∈ B := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hxy : Real.toNNReal x = y := by
      apply NNReal.eq
      rw [Real.coe_toNNReal x hx, ← hyx]
    rwa [hxy]
  · intro hB
    exact ⟨Real.toNNReal x, hB, Real.coe_toNNReal x hx⟩

/-- For a path with nonnegative values, the occupation measure seen from `0` is the sum of the
Dirac masses at the `ℝ≥0` versions of its values. -/
private lemma futureFrom0_eq_sum_dirac_node {Ω' : Type*}
    {X : ℕ → Ω' → ℝ} {ω : Ω'} (hXnn : ∀ n, 0 ≤ X n ω) :
    (occupationMeasure X ω).futureFrom 0 =
      Measure.sum (fun n => Measure.dirac (Real.toNNReal (X n ω))) := by
  refine Measure.ext fun B hB => ?_
  let hcoe : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hS : MeasurableSet (((↑) : ℝ≥0 → ℝ) '' B) := hcoe.measurableSet_image.mpr hB
  have h0 : ((fun x : ℝ≥0 => (x : ℝ) + 0) '' B) = (((↑) : ℝ≥0 → ℝ) '' B) := by
    congr 1
    funext x
    simp
  rw [(futureFrom_apply (occupationMeasure X ω) 0 hB).1, h0]
  have hocc : occupationMeasure X ω (((↑) : ℝ≥0 → ℝ) '' B) =
      ∑' n : ℕ, (((↑) : ℝ≥0 → ℝ) '' B).indicator (fun _ => (1 : ℝ≥0∞)) (X n ω) := by
    rw [occupationMeasure, Measure.sum_apply _ hS]
    refine tsum_congr fun n => ?_
    rw [Measure.dirac_apply' _ hS]
    rfl
  rw [hocc, Measure.sum_apply _ hB]
  apply tsum_congr
  intro n
  rw [Measure.dirac_apply' _ hB]
  by_cases hmem : X n ω ∈ (((↑) : ℝ≥0 → ℝ) '' B)
  · have hmem' : Real.toNNReal (X n ω) ∈ B := (mem_nnreal_image_iff_node (hXnn n)).mp hmem
    simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
  · have hmem' : Real.toNNReal (X n ω) ∉ B := fun h => hmem ((mem_nnreal_image_iff_node (hXnn n)).mpr h)
    simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']

/-- A strictly increasing sequence in `[0, ∞)` tending to `∞` gives a simple point measure. -/
private lemma isSimplePointMeasure_sum_dirac_node {f : ℕ → ℝ≥0}
    (hf : StrictMono f) (htop : Tendsto f atTop atTop) :
    (Measure.sum fun n => Measure.dirac (f n)).IsSimplePointMeasure := by
  classical
  constructor
  · intro B hB hBound
    obtain ⟨r, hsub⟩ := hBound.subset_closedBall (0 : ℝ≥0)
    let R : ℝ≥0 := ⟨max r 0, le_max_right r 0⟩
    have hRB : ∀ x ∈ B, x ≤ R := by
      intro x hx
      have hxr : dist x 0 ≤ r := by
        have := hsub hx
        simpa [Metric.mem_closedBall] using this
      have hxr' : (x : ℝ) ≤ r := by
        simpa [NNReal.dist_eq] using hxr
      have hxle : (x : ℝ) ≤ (R : ℝ) := by
        exact hxr'.trans (le_max_left r 0)
      exact_mod_cast hxle
    have hev : ∀ᶠ n in atTop, R + 1 ≤ f n := htop.eventually (eventually_ge_atTop (R + 1))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    have hterm (n : ℕ) : Measure.dirac (f n) B =
        (if f n ∈ B then (1 : ℝ≥0∞) else 0) := by
      rw [Measure.dirac_apply' _ hB]
      by_cases hmem : f n ∈ B <;> simp [hmem]
    have hzero : ∀ n ∉ Finset.range N, Measure.dirac (f n) B = 0 := by
      intro n hn
      rw [hterm n]
      simp only [Finset.mem_range, not_lt] at hn
      have hgt : R < f n := lt_of_lt_of_le (lt_add_one R) (hN n hn)
      have hnot : f n ∉ B := fun hmem => by
        exact (not_lt_of_ge (hRB (f n) hmem)) hgt
      simp [hnot]
    rw [Measure.sum_apply _ hB]
    rw [tsum_eq_sum hzero]
    have hsum : (∑ n ∈ Finset.range N, Measure.dirac (f n) B) =
        (∑ n ∈ Finset.range N, if f n ∈ B then (1 : ℝ≥0∞) else 0) := by
      apply Finset.sum_congr rfl
      intro n _
      exact hterm n
    rw [hsum, Finset.sum_boole]
    exact ⟨((Finset.range N).filter fun n => f n ∈ B).card, rfl⟩
  · intro s
    rw [Measure.sum_apply _ (measurableSet_singleton s)]
    by_cases h : ∃ n, f n = s
    · obtain ⟨k, hk⟩ := h
      right
      have hzero : ∀ n ≠ k, Measure.dirac (f n) {s} = 0 := by
        intro n hn
        rw [Measure.dirac_apply' _ (measurableSet_singleton s)]
        have hne : f n ≠ s := by
          intro hEq
          exact hn (hf.injective (hEq.trans hk.symm))
        simp [hne]
      rw [tsum_eq_single k hzero]
      rw [Measure.dirac_apply' _ (measurableSet_singleton s)]
      simp [hk]
    · left
      have hzero : ∀ n, Measure.dirac (f n) {s} = 0 := by
        intro n
        rw [Measure.dirac_apply' _ (measurableSet_singleton s)]
        have hne : f n ≠ s := fun hEq => h ⟨n, hEq⟩
        simp [hne]
      rw [tsum_congr hzero, tsum_zero]

/-- The `n`-th point of the sum of Dirac masses along a monotone sequence. -/
private lemma pointTime_le_iff_le_nnreal_node {f : ℕ → ℝ≥0} (hf : Monotone f)
    (hsimple : (Measure.sum fun k => Measure.dirac (f k)).IsSimplePointMeasure)
    (n : ℕ) (t : ℝ≥0) :
    pointTime (Measure.sum fun k => Measure.dirac (f k)) (n + 1) ≤ (t : WithTop ℝ≥0) ↔
      f n ≤ t := by
  classical
  let η : Measure ℝ≥0 := Measure.sum fun k => Measure.dirac (f k)
  have hcount : (η (Set.Iic t)) =
      ∑' k : ℕ, (Set.Iic t).indicator (fun _ => (1 : ℝ≥0∞)) (f k) := by
    dsimp [η]
    rw [Measure.sum_apply _ measurableSet_Iic]
    refine tsum_congr fun k => ?_
    rw [Measure.dirac_apply' _ measurableSet_Iic]
    rfl
  have hcount_le : (η (Set.Iic t)) =
      (Kallenberg.Internal.JumpProcess.pointCount η t : ℝ≥0∞) := (Kallenberg.Internal.JumpProcess.isSimplePointMeasure_coe_pointCount hsimple t).symm
  rw [Kallenberg.Internal.JumpProcess.pointTime_le_iff_of_simple hsimple (n + 1) t]
  have hnat : ((n + 1 : ℕ) : ℝ≥0∞) ≤ η (Set.Iic t) ↔
      n + 1 ≤ Kallenberg.Internal.JumpProcess.pointCount η t := by
    rw [hcount_le]
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  rw [← hnat, hcount]
  constructor
  · intro hle
    by_contra hnot
    have hgt : t < f n := lt_of_not_ge hnot
    have hzero : ∀ k ∉ Finset.range n,
        (Set.Iic t).indicator (fun _ => (1 : ℝ≥0∞)) (f k) = 0 := by
      intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      have hk_gt : t < f k := lt_of_lt_of_le hgt (hf hk)
      rw [Set.indicator_of_notMem (show f k ∉ Set.Iic t from not_le.mpr hk_gt)]
    have htsum : (∑' k : ℕ, (Set.Iic t).indicator (fun _ => (1 : ℝ≥0∞)) (f k)) =
        ∑ k ∈ Finset.range n, (Set.Iic t).indicator (fun _ => (1 : ℝ≥0∞)) (f k) :=
      tsum_eq_sum hzero
    have hle_n : (∑ k ∈ Finset.range n, (Set.Iic t).indicator (fun _ => (1 : ℝ≥0∞)) (f k)) ≤
        (n : ℝ≥0∞) := by
      calc ∑ k ∈ Finset.range n, (Set.Iic t).indicator (fun _ => (1 : ℝ≥0∞)) (f k)
          ≤ ∑ k ∈ Finset.range n, (1 : ℝ≥0∞) := by
            apply Finset.sum_le_sum
            intro k _
            by_cases hk : f k ≤ t
            · rw [Set.indicator_of_mem (show f k ∈ Set.Iic t from hk)]
            · rw [Set.indicator_of_notMem (show f k ∉ Set.Iic t from hk)]
              exact zero_le
        _ = n := by simp
    rw [htsum] at hle
    have hcontra : ((n + 1 : ℕ) : ℝ≥0∞) ≤ ((n : ℕ) : ℝ≥0∞) :=
      le_trans hle hle_n
    have hcontra_nat : n + 1 ≤ n := by exact_mod_cast hcontra
    omega
  · intro hfn
    have hsum_finset : (∑ k ∈ Finset.range (n + 1),
        (Set.Iic t).indicator (fun _ => (1 : ℝ≥0∞)) (f k)) = ((n + 1 : ℕ) : ℝ≥0∞) := by
      have h1 : ∀ k ∈ Finset.range (n + 1),
          (Set.Iic t).indicator (fun _ => (1 : ℝ≥0∞)) (f k) = 1 := by
        intro k hk
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hk_le : f k ≤ t := (hf hkn).trans hfn
        rw [Set.indicator_of_mem (show f k ∈ Set.Iic t from hk_le)]
      rw [Finset.sum_congr rfl h1]
      simp
    calc ((n + 1 : ℕ) : ℝ≥0∞)
        = ∑ k ∈ Finset.range (n + 1),
            (Set.Iic t).indicator (fun _ => (1 : ℝ≥0∞)) (f k) := hsum_finset.symm
      _ ≤ ∑' k : ℕ, (Set.Iic t).indicator (fun _ => (1 : ℝ≥0∞)) (f k) :=
          ENNReal.sum_le_tsum _

/-- For a nonnegative monotone walk with simple occupation measure, the `n`-th point time is
`X n`. -/
private lemma pointTime_futureFrom0_succ_eq_node {X : ℕ → Ω → ℝ} {ω : Ω}
    (hXnn : ∀ n, 0 ≤ X n ω) (hXmono : Monotone (fun n => X n ω))
    (hsimple : ((occupationMeasure X ω).futureFrom 0).IsSimplePointMeasure) (n : ℕ) :
    pointTime ((occupationMeasure X ω).futureFrom 0) (n + 1) =
      ↑(Real.toNNReal (X n ω)) := by
  classical
  let f : ℕ → ℝ≥0 := fun k => Real.toNNReal (X k ω)
  have hf_mono : Monotone f := fun a b hab => Real.toNNReal_mono (hXmono hab)
  have hη : ((occupationMeasure X ω).futureFrom 0) = Measure.sum fun k => Measure.dirac (f k) :=
    futureFrom0_eq_sum_dirac_node hXnn
  have hsimple' : (Measure.sum fun k => Measure.dirac (f k)).IsSimplePointMeasure := by
    rwa [← hη]
  have hiff := pointTime_le_iff_le_nnreal_node hf_mono hsimple' n
  have hle : pointTime ((occupationMeasure X ω).futureFrom 0) (n + 1) ≤
      (f n : WithTop ℝ≥0) := by
    rw [hη]
    exact (hiff (f n)).mpr le_rfl
  have hne_top : pointTime ((occupationMeasure X ω).futureFrom 0) (n + 1) ≠ ⊤ := by
    intro htop
    rw [htop] at hle
    have hEq : (f n : WithTop ℝ≥0) = ⊤ := le_antisymm le_top hle
    exact WithTop.coe_ne_top hEq
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hne_top
  have hs' : pointTime (Measure.sum fun k => Measure.dirac (f k)) (n + 1) = ↑s := by
    rw [← hη]
    exact hs.symm
  have hfn_le_s : f n ≤ s := (hiff s).mp hs'.le
  have hs_le_fn : s ≤ f n := by
    have h := (hiff (f n)).mpr le_rfl
    rw [hs'] at h
    exact WithTop.coe_le_coe.mp h
  have hseq : s = f n := le_antisymm hs_le_fn hfn_le_s
  rw [hη, hs', hseq]

/-- The spacings of the occupation measure seen from `0` are the initial value and the steps. -/
private lemma pointSpacing_futureFrom0_node {X : ℕ → Ω → ℝ} {ω : Ω}
    (hXnn : ∀ n, 0 ≤ X n ω) (hXmono : Monotone (fun n => X n ω))
    (hsimple : ((occupationMeasure X ω).futureFrom 0).IsSimplePointMeasure) (n : ℕ) :
    pointSpacing ((occupationMeasure X ω).futureFrom 0) n =
      if n = 0 then X 0 ω else X n ω - X (n - 1) ω := by
  classical
  have hpt (k : ℕ) := pointTime_futureFrom0_succ_eq_node hXnn hXmono hsimple k
  have hpt0 : pointTime ((occupationMeasure X ω).futureFrom 0) 0 = 0 := Kallenberg.Internal.JumpProcess.pointTime_zero _
  rcases n with _ | n
  · simp only [pointSpacing, hpt0, hpt 0, WithTop.untopD_coe]
    simp [Real.coe_toNNReal _ (hXnn 0)]
  · simp only [pointSpacing, Nat.succ_ne_zero, ite_false, hpt (n + 1), hpt n,
      WithTop.untopD_coe]
    simp [Real.coe_toNNReal _ (hXnn (n + 1)), Real.coe_toNNReal _ (hXnn n)]

/-- Prepending an independent random variable to an i.i.d. family keeps an i.i.d. family. -/
private lemma iIndepFun_prepend_node {X0 : Ω → ℝ} {ξ : ℕ → Ω → ℝ}
    (hξ : iIndepFun ξ P) (hX0 : IndepFun X0 (fun ω n => ξ n ω) P) :
    iIndepFun (fun n ω => if n = 0 then X0 ω else ξ (n - 1) ω) P := by
  classical
  let Y : ℕ → Ω → ℝ := fun n ω => if n = 0 then X0 ω else ξ (n - 1) ω
  change iIndepFun Y P
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hξ ⊢
  intro S sets hsets
  have hsets_image : ∀ T : Finset ℕ, (∀ i ∈ T, i ≠ 0) → (∀ i ∈ T, i ∈ S) →
      ∀ k ∈ T.image (fun i => i - 1), MeasurableSet (sets (k + 1)) := by
    intro T hT hTS k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨i, hi, rfl⟩
    have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr (hT i hi)
    rw [Nat.sub_add_cancel hi1]
    exact hsets i (hTS i hi)
  have hshift_meas : ∀ T : Finset ℕ, (∀ i ∈ T, i ≠ 0) → (∀ i ∈ T, i ∈ S) →
      MeasurableSet (⋂ k ∈ T.image (fun i => i - 1),
        (fun x : ℕ → ℝ => x k) ⁻¹' sets (k + 1)) := by
    intro T hT hTS
    exact Finset.measurableSet_biInter _ fun k hk =>
      measurable_pi_apply k (hsets_image T hT hTS k hk)
  have hshift_measure : ∀ T : Finset ℕ, (∀ i ∈ T, i ≠ 0) →
      P (⋂ i ∈ T, Y i ⁻¹' sets i) =
        P (⋂ k ∈ T.image (fun i => i - 1), ξ k ⁻¹' sets (k + 1)) := by
    intro T hT
    congr 1
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Finset.mem_image]
    constructor
    · intro h k hk
      rcases hk with ⟨i, hi, rfl⟩
      have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr (hT i hi)
      have hik : i - 1 + 1 = i := Nat.sub_add_cancel hi1
      have h1 := h i hi
      simp only [Y, hT i hi, ite_false] at h1
      rw [hik]
      exact h1
    · intro h i hi
      have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr (hT i hi)
      have hik : i - 1 + 1 = i := Nat.sub_add_cancel hi1
      have h1 := h (i - 1) ⟨i, hi, rfl⟩
      simp only [Y, hT i hi, ite_false]
      rwa [hik] at h1
  have hshift_prod : ∀ T : Finset ℕ, (∀ i ∈ T, i ≠ 0) →
      (∏ i ∈ T, P (Y i ⁻¹' sets i)) =
        ∏ k ∈ T.image (fun i => i - 1), P (ξ k ⁻¹' sets (k + 1)) := by
    intro T hT
    refine Finset.prod_bij (fun i hi => i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    · intro i1 hi1 i2 hi2 hEq
      have h1 : 1 ≤ i1 := Nat.one_le_iff_ne_zero.mpr (hT i1 hi1)
      have h2 : 1 ≤ i2 := Nat.one_le_iff_ne_zero.mpr (hT i2 hi2)
      omega
    · intro k hk
      rw [Finset.mem_image] at hk
      rcases hk with ⟨i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
    · intro i hi
      have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr (hT i hi)
      have h1 : Y i = ξ (i - 1) := by
        funext ω
        simp [Y, hT i hi]
      rw [h1, Nat.sub_add_cancel hi1]
  by_cases h0 : (0 : ℕ) ∈ S
  · let S' : Finset ℕ := S.erase 0
    let T : Finset ℕ := S'.image (fun i => i - 1)
    let E : Set (ℕ → ℝ) := ⋂ k ∈ T, (fun x : ℕ → ℝ => x k) ⁻¹' sets (k + 1)
    have hS'0 : ∀ i ∈ S', i ≠ 0 := fun i hi => (Finset.mem_erase.mp hi).1
    have hS'S : ∀ i ∈ S', i ∈ S := fun i hi => (Finset.mem_erase.mp hi).2
    have hE : MeasurableSet E := hshift_meas S' hS'0 hS'S
    have hpreE' : ((fun ω n => ξ n ω) ⁻¹' E) = ⋂ k ∈ T, ξ k ⁻¹' sets (k + 1) := by
      ext ω
      simp [E, Set.mem_iInter, Set.mem_preimage]
    have hpre : (X0 ⁻¹' sets 0) ∩ (fun ω n => ξ n ω) ⁻¹' E =
        ⋂ i ∈ S, Y i ⁻¹' sets i := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, E]
      constructor
      · rintro ⟨h0mem, hrest⟩ i hi
        by_cases hi0 : i = 0
        · subst i
          simpa [Y] using h0mem
        · have hi_mem : i ∈ S' := Finset.mem_erase.mpr ⟨hi0, hi⟩
          have h1 := hrest (i - 1) (show i - 1 ∈ T from Finset.mem_image.mpr ⟨i, hi_mem, rfl⟩)
          have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
          simp only [Y, hi0, ite_false]
          rwa [Nat.sub_add_cancel hi1] at h1
      · intro h
        refine ⟨?_, ?_⟩
        · have := h 0 h0
          simpa [Y] using this
        · intro k hk
          change k ∈ S'.image (fun i => i - 1) at hk
          rw [Finset.mem_image] at hk
          rcases hk with ⟨i, hi', rfl⟩
          have hmem := h i (Finset.mem_erase.mp hi').2
          simp only [Y, (Finset.mem_erase.mp hi').1, ite_false] at hmem
          have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr (Finset.mem_erase.mp hi').1
          rw [Nat.sub_add_cancel hi1]
          exact hmem
    have hξT := hξ T (sets := fun k => sets (k + 1)) (hsets_image S' hS'0 hS'S)
    have hprodS : (∏ i ∈ S, P (Y i ⁻¹' sets i)) =
        P (Y 0 ⁻¹' sets 0) * ∏ i ∈ S', P (Y i ⁻¹' sets i) := by
      rw [← Finset.mul_prod_erase S (fun i => P (Y i ⁻¹' sets i)) h0]
    have hprodS' : (∏ i ∈ S', P (Y i ⁻¹' sets i)) =
        ∏ k ∈ T, P (ξ k ⁻¹' sets (k + 1)) := hshift_prod S' hS'0
    have hY0 : Y 0 = X0 := by funext ω; simp [Y]
    calc
      P (⋂ i ∈ S, Y i ⁻¹' sets i)
          = P ((X0 ⁻¹' sets 0) ∩ (fun ω n => ξ n ω) ⁻¹' E) := by rw [hpre]
      _ = P (X0 ⁻¹' sets 0) * P ((fun ω n => ξ n ω) ⁻¹' E) :=
            hX0.measure_inter_preimage_eq_mul (sets 0) E (hsets 0 h0) hE
      _ = P (X0 ⁻¹' sets 0) * P (⋂ k ∈ T, ξ k ⁻¹' sets (k + 1)) := by
            rw [hpreE']
      _ = P (X0 ⁻¹' sets 0) * ∏ k ∈ T, P (ξ k ⁻¹' sets (k + 1)) := by
            rw [hξT]
      _ = P (Y 0 ⁻¹' sets 0) * ∏ i ∈ S', P (Y i ⁻¹' sets i) := by
            rw [hY0, hprodS']
      _ = ∏ i ∈ S, P (Y i ⁻¹' sets i) := by rw [hprodS]
  · have hS0 : ∀ i ∈ S, i ≠ 0 := fun i hi => by
      intro hEq
      exact h0 (hEq ▸ hi)
    have hSS : ∀ i ∈ S, i ∈ S := fun _ hi => hi
    have hξS := hξ (S.image (fun i => i - 1))
      (sets := fun k => sets (k + 1)) (hsets_image S hS0 hSS)
    calc
      P (⋂ i ∈ S, Y i ⁻¹' sets i)
          = P (⋂ k ∈ S.image (fun i => i - 1), ξ k ⁻¹' sets (k + 1)) :=
            hshift_measure S hS0
      _ = ∏ k ∈ S.image (fun i => i - 1), P (ξ k ⁻¹' sets (k + 1)) := hξS
      _ = ∏ i ∈ S, P (Y i ⁻¹' sets i) := (hshift_prod S hS0).symm

/-- If a stationary renewal process has delay law equal to its spacing law, then the spacing law is
exponential. -/
private lemma delay_eq_spacing_imp_expMeasure_node (hX : IsRandomWalkFrom X μ ν P)
    (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0)
    (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ)
    (hst : IsStationaryOnHalfLine (occupationMeasure X) P)
    (hνμ : ν = μ) :
    μ = expMeasure (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹.toReal := by
  have : IsProbabilityMeasure μ := hX.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  have hstat := (isStationaryOnHalfLine_iff_eq_equilibriumDelay hX hμ hν hpos).1 hst
  have hfin : ∫⁻ x, ENNReal.ofReal x ∂μ < ∞ := hstat.1
  have heq : μ = μ.equilibriumDelay := hνμ.symm.trans hstat.2
  exact eq_expMeasure_of_eq_equilibriumDelay_node hμ hpos hfin heq

/-- If the spacing law of a stationary renewal process is exponential with rate `m⁻¹`, then the
delay law equals the spacing law and the process is a stationary Poisson process of rate `m⁻¹`. -/
private lemma expMeasure_imp_poisson_and_delay_node (hXm : ∀ n, Measurable (X n))
    (hX : IsRandomWalkFrom X μ ν P)
    (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0)
    (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ)
    (hst : IsStationaryOnHalfLine (occupationMeasure X) P)
    (hμexp : μ = expMeasure (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹.toReal) :
    ν = μ ∧ IsPoissonProcess (fun ω ↦ (occupationMeasure X ω).futureFrom 0)
      ((∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ • lebesgueNNReal) P := by
  classical
  have hμprob : IsProbabilityMeasure μ := hX.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  have hνprob : IsProbabilityMeasure ν := hX.hasLaw_zero.isProbabilityMeasure_iff.1 inferInstance
  let M : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal x ∂μ
  let c : ℝ := M⁻¹.toReal
  have hμexp' : μ = expMeasure c := by simpa [M, c] using hμexp
  have hstat := (isStationaryOnHalfLine_iff_eq_equilibriumDelay hX hμ hν hpos).1 hst
  have hfin : M < ∞ := by simpa [M] using hstat.1
  have hνeq : ν = μ.equilibriumDelay := hstat.2
  have hc : 0 < c := by
    refine ENNReal.toReal_pos_iff.mpr ⟨ENNReal.inv_pos.mpr (ne_of_lt hfin),
      ENNReal.inv_lt_top.mpr hpos⟩
  have hνμ : ν = μ := by
    calc ν = μ.equilibriumDelay := hνeq
      _ = (expMeasure c).equilibriumDelay := by rw [hμexp']
      _ = expMeasure c := equilibriumDelay_expMeasure_node hc
      _ = μ := hμexp'.symm
  refine ⟨hνμ, ?_⟩
  obtain ⟨hX0law, ξ, hξi, hξlaw, hξind, hXsum⟩ :=
    (isRandomWalkFrom_iff_exists_iid_sum (P := P) (X := X) (μ := μ) (ν := ν)).1 hX
  let ζ : ℕ → Ω → ℝ := fun n ω => match n with
    | 0 => X 0 ω
    | m + 1 => ξ m ω
  have hζ_ind : iIndepFun ζ P := by
    have h := iIndepFun_prepend_node (P := P) hξi hξind
    refine (iIndepFun_congr (fun n => ?_)).2 h
    filter_upwards [] with ω
    cases n <;> simp [ζ]
  have hζ_law : ∀ n, HasLaw (ζ n) (expMeasure c) P := by
    intro n
    rcases n with _ | m
    · have h : HasLaw (ζ 0) ν P := by simpa only [ζ] using hX0law
      rwa [hνμ, hμexp'] at h
    · have h : HasLaw (ζ (m + 1)) μ P := by simpa only [ζ] using hξlaw m
      rwa [hμexp'] at h
  have hXnn : ∀ᵐ ω ∂P, ∀ n, 0 ≤ X n ω :=
    ae_nonneg_of_isRandomWalkFrom hX hμ hν
  have hXtop : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop atTop :=
    ae_tendsto_atTop_of_isRandomWalkFrom_of_lintegral_pos hX hμ hpos
  have hζ_pos_ae : ∀ᵐ x ∂(expMeasure c), 0 < x := by
    rw [MeasureTheory.ae_iff]
    have hset : {x : ℝ | ¬ 0 < x} = Set.Iic 0 := by ext x; simp
    rw [hset, expMeasure_Iic_eq_node hc 0, ite_eq_left le_rfl]
    simp
  have hζ_pos : ∀ᵐ ω ∂P, ∀ n, 0 < ζ n ω := by
    rw [ae_all_iff]
    intro n
    exact ((hζ_law n).ae_iff (p := fun x : ℝ => 0 < x)
      (measurableSet_setOfPred.mp measurableSet_Ioi)).2 hζ_pos_ae
  have hXstrict : ∀ᵐ ω ∂P, StrictMono (fun n => X n ω) := by
    filter_upwards [hXsum, hζ_pos] with ω hsum hz
    apply strictMono_nat_of_lt_succ
    intro n
    have h1 := hsum (n + 1)
    have h2 := hsum n
    have hstep : X (n + 1) ω - X n ω = ζ (n + 1) ω := by
      rw [h1, h2, Finset.sum_range_succ]
      simp only [ζ]
      ring
    have hpos_step : 0 < X (n + 1) ω - X n ω := by rw [hstep]; exact hz (n + 1)
    linarith
  let η : Ω → Measure ℝ≥0 := fun ω => (occupationMeasure X ω).futureFrom 0
  have hη_meas : Measurable η :=
    (measurable_futureFrom 0).comp (measurable_occupationMeasure hXm)
  have hsimple_ae : ∀ᵐ ω ∂P, (η ω).IsSimplePointMeasure := by
    filter_upwards [hXnn, hXstrict, hXtop] with ω hnn hstrict htop
    let f : ℕ → ℝ≥0 := fun k => Real.toNNReal (X k ω)
    have hf_strict : StrictMono f := by
      intro m n hmn
      exact (Real.toNNReal_lt_toNNReal_iff_of_nonneg (hnn m)).mpr (hstrict hmn)
    have hf_top : Tendsto f atTop atTop := by
      rw [tendsto_atTop] at htop ⊢
      intro R
      filter_upwards [htop (R : ℝ)] with n hn
      exact (Real.le_toNNReal_iff_coe_le (hnn n)).mpr hn
    have hsum := futureFrom0_eq_sum_dirac_node (X := X) (ω := ω) hnn
    have hsimp : (Measure.sum fun k => Measure.dirac (f k)).IsSimplePointMeasure :=
      isSimplePointMeasure_sum_dirac_node hf_strict hf_top
    dsimp [η]
    rw [hsum]
    exact hsimp
  have hspacing_ae : ∀ᵐ ω ∂P, ∀ n, pointSpacing (η ω) n = ζ n ω := by
    filter_upwards [hsimple_ae, hXnn, hXstrict, hXsum] with ω hsimp hnn hstrict hsum
    intro n
    rw [pointSpacing_futureFrom0_node hnn hstrict.monotone hsimp n]
    rcases n with _ | m
    · simp [ζ]
    · simp only [Nat.succ_ne_zero, ite_false]
      change X (m + 1) ω - X m ω = ξ m ω
      have h1 := hsum (m + 1)
      have h2 := hsum m
      rw [h1, h2, Finset.sum_range_succ]
      ring
  have hlaw_spacing : ∀ n, HasLaw (fun ω => pointSpacing (η ω) n) (expMeasure c) P := by
    intro n
    exact (hζ_law n).congr (by
      filter_upwards [hspacing_ae] with ω hω
      exact hω n)
  have hind_spacing : iIndepFun (fun n ω => pointSpacing (η ω) n) P := by
    refine (iIndepFun_congr (fun n => ?_)).2 hζ_ind
    filter_upwards [hspacing_ae] with ω hω
    exact hω n
  have hfin_pts : ∀ᵐ ω ∂P, ∀ n, pointTime (η ω) n ≠ ⊤ := by
    filter_upwards [hsimple_ae, hXnn, hXstrict] with ω hsimp hnn hstrict n
    rcases n with _ | m
    · rw [Kallenberg.Internal.JumpProcess.pointTime_zero]
      exact WithTop.coe_ne_top
    · rw [show η ω = (occupationMeasure X ω).futureFrom 0 from rfl,
        pointTime_futureFrom0_succ_eq_node hnn hstrict.monotone hsimp m]
      exact WithTop.coe_ne_top
  let cNN : ℝ≥0 := (M⁻¹).toNNReal
  have hcNN_real : (cNN : ℝ) = c := rfl
  have hcNN : 0 < cNN := ENNReal.toNNReal_pos
    (ne_of_gt (ENNReal.inv_pos.mpr (ne_of_lt hfin)))
    (ne_of_lt (ENNReal.inv_lt_top.mpr hpos))
  have hlaw_spacing_cNN : ∀ n, HasLaw (fun ω => pointSpacing (η ω) n)
      (expMeasure (cNN : ℝ)) P := by
    simpa [hcNN_real] using hlaw_spacing
  have hpois_cNN : IsPoissonProcess η (cNN • lebesgueNNReal) P :=
    Kallenberg.Internal.JumpProcess.isPoissonProcess_of_iid_pointSpacing hη_meas hsimple_ae hfin_pts
      hcNN hlaw_spacing_cNN hind_spacing
  have hsmul : (cNN : ℝ≥0) • lebesgueNNReal = M⁻¹ • lebesgueNNReal := by
    rw [ENNReal.smul_def]
    congr 1
    exact ENNReal.coe_toNNReal (ne_of_lt (ENNReal.inv_lt_top.mpr hpos))
  have hpois : IsPoissonProcess η (M⁻¹ • lebesgueNNReal) P := by
    rw [← hsmul]
    exact hpois_cNN
  exact hpois

/-- If the stationary version of a renewal process is a Poisson process of some positive rate, then
the spacing law is exponential with rate the inverse of its mean. -/
private lemma poisson_imp_expMeasure_node (hX : IsRandomWalkFrom X μ ν P)
    (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0)
    (hpois : ∃ c : ℝ≥0, 0 < c ∧ IsPoissonProcess
      (fun ω ↦ (occupationMeasure X ω).futureFrom 0) (c • lebesgueNNReal) P) :
    μ = expMeasure (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹.toReal := by
  classical
  have hμprob : IsProbabilityMeasure μ := hX.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  have hνprob : IsProbabilityMeasure ν := hX.hasLaw_zero.isProbabilityMeasure_iff.1 inferInstance
  rcases hpois with ⟨c, hc, hp⟩
  let η : Ω → Measure ℝ≥0 := fun ω => (occupationMeasure X ω).futureFrom 0
  have hs_simple : ∀ᵐ ω ∂P, (η ω).IsSimplePointMeasure :=
    Kallenberg.Internal.JumpProcess.ae_isSimplePointMeasure_of_isPoissonProcess (P := P) (c := c) hp
  obtain ⟨_hpt_fin, hspacing_law, _hspacing_ind⟩ :=
    Kallenberg.Internal.JumpProcess.iid_pointSpacing_of_isPoissonProcess hc hp
  have hXnn : ∀ᵐ ω ∂P, ∀ n, 0 ≤ X n ω :=
    ae_nonneg_of_isRandomWalkFrom hX hμ hν
  have hXmono : ∀ᵐ ω ∂P, Monotone (fun n => X n ω) := by
    filter_upwards [ae_steps_nonneg_of_isRandomWalkFrom hX hμ] with ω hω
    exact monotone_nat_of_le_succ fun n => by linarith [hω n]
  have hsp0 : (fun ω => pointSpacing (η ω) 0) =ᵐ[P] fun ω => X 0 ω := by
    filter_upwards [hs_simple, hXnn, hXmono] with ω hsimp hnn hmono
    have h := pointSpacing_futureFrom0_node hnn hmono hsimp 0
    simpa [η] using h
  have hsp1 : (fun ω => pointSpacing (η ω) 1) =ᵐ[P] fun ω => X 1 ω - X 0 ω := by
    filter_upwards [hs_simple, hXnn, hXmono] with ω hsimp hnn hmono
    have h := pointSpacing_futureFrom0_node hnn hmono hsimp 1
    simpa [η] using h
  have hX0_law : HasLaw (fun ω => X 0 ω) (expMeasure (c : ℝ)) P :=
    (hspacing_law 0).congr hsp0.symm
  have hν_exp : ν = expMeasure (c : ℝ) :=
    hX.hasLaw_zero.map_eq.symm.trans hX0_law.map_eq
  have hstep_law : HasLaw (fun ω => X 1 ω - X 0 ω) (expMeasure (c : ℝ)) P :=
    (hspacing_law 1).congr hsp1.symm
  have hμ_exp : μ = expMeasure (c : ℝ) :=
    hX.hasLaw_step.map_eq.symm.trans hstep_law.map_eq
  have hνμ : ν = μ := hν_exp.trans hμ_exp.symm
  have hpt1 : (fun ω => timeToENNReal (pointTime (η ω) 1)) =ᵐ[P]
      fun ω => ENNReal.ofReal (X 0 ω) := by
    filter_upwards [hs_simple, hXnn, hXmono] with ω hsimp hnn hmono
    have h := pointTime_futureFrom0_succ_eq_node hnn hmono hsimp 0
    change timeToENNReal (pointTime (η ω) 1) = ENNReal.ofReal (X 0 ω)
    rw [show pointTime (η ω) 1 = ↑(Real.toNNReal (X 0 ω)) from by simpa [η] using h]
    exact ENNReal.ofNNReal_toNNReal (X 0 ω)
  have hlin : (∫⁻ ω, timeToENNReal (pointTime (η ω) 1) ∂P) =
      ∫⁻ x, ENNReal.ofReal x ∂μ := by
    rw [lintegral_congr_ae hpt1]
    calc ∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂P
        = ∫⁻ x, ENNReal.ofReal x ∂ν :=
          hX.hasLaw_zero.lintegral_comp ENNReal.measurable_ofReal.aemeasurable
      _ = ∫⁻ x, ENNReal.ofReal x ∂μ := by rw [hνμ]
  have hRate : (c : ℝ≥0∞) = (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ := by
    rw [← hlin]
    exact Kallenberg.rate_eq_inv_lintegral_pointTime hc hp
  have hc_real : (c : ℝ) = (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹.toReal := by
    have h := congrArg ENNReal.toReal hRate
    simpa using h
  calc μ = expMeasure (c : ℝ) := hμ_exp
    _ = expMeasure (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹.toReal := by rw [hc_real]

/-- [kallenberg2021], Theorem 12.19 (iii), for the stationary version `η` and not for `ξ`: let `η`
be a stationary renewal process with spacing law `μ` of mean `m`, and delay law `ν`. Equivalent are:
`ν = μ`; `η` is a stationary Poisson process on `[0, ∞)`, of some rate `c > 0`; `η` is such a
process with rate `m⁻¹`; `μ` is exponential with mean `m`. -/
theorem delay_eq_spacing_tfae_isPoissonProcess (hXm : ∀ n, Measurable (X n))
    (hX : IsRandomWalkFrom X μ ν P) (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0)
    (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ)
    (hst : IsStationaryOnHalfLine (occupationMeasure X) P) :
    [ν = μ,
      ∃ c : ℝ≥0, 0 < c ∧ IsPoissonProcess (fun ω ↦ (occupationMeasure X ω).futureFrom 0) (c • lebesgueNNReal) P,
      IsPoissonProcess (fun ω ↦ (occupationMeasure X ω).futureFrom 0)
        ((∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ • lebesgueNNReal) P,
      μ = expMeasure (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹.toReal].TFAE := by
  have hstat := (isStationaryOnHalfLine_iff_eq_equilibriumDelay hX hμ hν hpos).1 hst
  have hfin : (∫⁻ x, ENNReal.ofReal x ∂μ) < ∞ := hstat.1
  tfae_have 1 ↔ 4 := by
    constructor
    · intro hνμ
      exact delay_eq_spacing_imp_expMeasure_node hX hμ hν hpos hst hνμ
    · intro hμexp
      exact (expMeasure_imp_poisson_and_delay_node hXm hX hμ hν hpos hst hμexp).1
  tfae_have 4 → 3 := by
    intro hμexp
    exact (expMeasure_imp_poisson_and_delay_node hXm hX hμ hν hpos hst hμexp).2
  tfae_have 3 → 2 := by
    intro h3
    let c : ℝ≥0 := ((∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹).toNNReal
    have hcpos : 0 < c := by
      refine ENNReal.toNNReal_pos ?_ ?_
      · exact ne_of_gt (ENNReal.inv_pos.mpr (ne_of_lt hfin))
      · exact ne_of_lt (ENNReal.inv_lt_top.mpr hpos)
    refine ⟨c, hcpos, ?_⟩
    have hsmul : (c : ℝ≥0) • lebesgueNNReal =
        ((∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹) • lebesgueNNReal := by
      rw [ENNReal.smul_def]
      congr 1
      exact ENNReal.coe_toNNReal (ne_of_lt (ENNReal.inv_lt_top.mpr hpos))
    rw [hsmul]
    exact h3
  tfae_have 2 → 4 := by
    intro h2
    exact poisson_imp_expMeasure_node hX hμ hν h2
  tfae_finish

end Kallenberg.Internal.Renewal
