/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LargeDeviations.LargeDeviationExponentialMoments
public import Kallenberg.Internal.LargeDeviations.LargeDeviationExtendedReals
public import Kallenberg.Internal.LargeDeviations.LargeDeviationSampleMeans
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.Sequences

/-! # Auxiliary results: Cramér's theorem for real variables

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.SampleMeans`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology Function

namespace Kallenberg.Internal.LargeDeviations

/-! ### The Legendre transform as an infimum of logarithmic exponential moments -/

private lemma neg_sub_cumulantFunction_eq_log_lintegral (μ : Measure ℝ) (u x : ℝ) :
    -((((u * x : ℝ) : EReal)) - cumulantFunction μ u) =
      ENNReal.log (∫⁻ t, ENNReal.ofReal (Real.exp (u * (t - x))) ∂μ) := by
  rw [lintegral_exp_mul_sub, ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    cumulantFunction_eq_log_lintegral_exp_mul, EReal.neg_sub (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)), EReal.coe_neg]

/-- For a measure on `ℝ`, the negative Legendre transform at `x` is the infimum over `u ∈ ℝ` of
`log ∫ exp (u (t - x)) dμ`. -/
theorem neg_cumulantTransform_eq_iInf_log_lintegral_exp (μ : Measure ℝ) (x : ℝ) :
    -cumulantTransform μ x =
      ⨅ u : ℝ, ENNReal.log (∫⁻ t, ENNReal.ofReal (Real.exp (u * (t - x))) ∂μ) := by
  simp only [cumulantTransform, legendreFenchel]
  rw [neg_iSup_eq_iInf_neg]
  congr 1
  funext u
  have hinner : (⟪u, x⟫ : ℝ) = u * x := by simp [mul_comm]
  rw [hinner]
  exact neg_sub_cumulantFunction_eq_log_lintegral μ u x

/-! ### Upper bound: Chernoff -/

/-- Chernoff's bound: for `u ≥ 0`, the probability that the sample mean is at least `x` is at most
`(E exp (u (ξ 0 - x))) ^ n`. -/
private lemma measure_le_sampleMean_le_pow {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ P) (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    {x u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : 1 ≤ n) :
    P {ω | x ≤ sampleMean ξ n ω} ≤
      (∫⁻ t, ENNReal.ofReal (Real.exp (u * (t - x))) ∂(P.map (ξ 0))) ^ n := by
  refine (measure_mono fun ω hω ↦ ?_).trans ((measure_le_sum_le_pow hξ (hasLaw_map_of_identDistrib hident) (measurable_const_mul u)
    (u * x) n).trans_eq (by simp only [mul_sub]))
  rw [Set.mem_ofPred_eq, ← Finset.mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((le_sampleMean_iff ξ hn x ω).1 hω) hu

private lemma limsup_rate_le_neg_cumulantTransform {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ P) (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) {x : ℝ}
    (hx : (Integrable (ξ 0) P ∧ ∫ ω, ξ 0 ω ∂P ≤ x) ∨
      (∫⁻ ω, ENNReal.ofReal (ξ 0 ω) ∂P < ⊤ ∧ ∫⁻ ω, ENNReal.ofReal (-ξ 0 ω) ∂P = ⊤)) :
    limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ sampleMean ξ n ω})) atTop
      ≤ -cumulantTransform (P.map (ξ 0)) x := by
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hmeas : ∀ i, AEMeasurable (ξ i) P := fun i => (hident i).aemeasurable_fst
  rw [neg_cumulantTransform_eq_iInf_log_lintegral_exp]
  refine le_iInf fun u ↦ ?_
  by_cases hu : 0 ≤ u
  · refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hbound := measure_le_sampleMean_le_pow (x := x) hξ hident hu hn
    have hlog := ENNReal.log_le_log hbound
    rw [ENNReal.log_pow] at hlog
    have h1 : (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ sampleMean ξ n ω}) ≤
        (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ((n : EReal) * ENNReal.log (∫⁻ t, ENNReal.ofReal (Real.exp (u * (t - x))) ∂(P.map (ξ 0)))) :=
      mul_le_mul_of_nonneg_left hlog (by
        exact EReal.coe_nonneg.mpr (inv_nonneg.mpr (by positivity)))
    exact h1.trans (le_of_eq (inv_natCast_mul_natCast_mul hn _))
  · have hu' : u < 0 := lt_of_not_ge hu
    have hlog_nonneg : (0 : EReal) ≤ ENNReal.log (∫⁻ t, ENNReal.ofReal (Real.exp (u * (t - x))) ∂(P.map (ξ 0))) := by
      rw [ENNReal.zero_le_log_iff]
      rcases hx with ⟨hInt, hmean⟩ | ⟨hpos, hneg⟩
      · exact one_le_lintegral_exp_mul_sub hInt hmean hu'.le
      · let a : ℝ := -u
        have ha : 0 < a := by dsimp [a]; linarith
        have htop := lintegral_exp_neg_mul_eq_top (hident 0).aemeasurable_fst hneg ha
        have hscale := lintegral_exp_mul_sub (P.map (ξ 0)) u x
        rw [hscale]
        have hueq : u = -a := by dsimp [a]; ring
        rw [hueq, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
        exact le_top
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hPE : P {ω | x ≤ sampleMean ξ n ω} ≤ 1 := by
      calc P {ω | x ≤ sampleMean ξ n ω} ≤ P Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have hlog_le : ENNReal.log (P {ω | x ≤ sampleMean ξ n ω}) ≤ 0 := by
      simpa using ENNReal.log_le_log hPE
    have hrate : (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ sampleMean ξ n ω}) ≤ 0 := by
      calc (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ sampleMean ξ n ω})
          ≤ (((n : ℝ)⁻¹ : ℝ) : EReal) * 0 :=
            mul_le_mul_of_nonneg_left hlog_le (EReal.coe_nonneg.mpr (inv_nonneg.mpr (by positivity)))
        _ = 0 := by rw [mul_zero]
    exact hrate.trans hlog_nonneg

/-! ### Lower bound: the case where the law has no mass to the right of `x` -/

private lemma tendsto_lintegral_exp_sub_mul_of_no_right_mass {μ : Measure ℝ} [IsProbabilityMeasure μ] {x : ℝ}
    (hright : μ (Set.Ioi x) = 0) :
    Tendsto (fun u : ℝ => ∫⁻ t, ENNReal.ofReal (Real.exp (u * (t - x))) ∂μ) atTop
      (𝓝 (μ {x})) := by
  let F : ℝ → ℝ → ℝ≥0∞ := fun u t => ENNReal.ofReal (Real.exp (u * (t - x)))
  let bound : ℝ → ℝ≥0∞ := (Set.Iic x).indicator (fun _ => 1)
  let f : ℝ → ℝ≥0∞ := ({x} : Set ℝ).indicator (fun _ => 1)
  have h_ae_le_x : ∀ᵐ t ∂μ, t ≤ x := by
    rw [ae_iff]
    have hset : {t : ℝ | ¬ t ≤ x} = Set.Ioi x := by ext t; simp [not_le]
    rw [hset, hright]
  have h_meas : ∀ᶠ u in atTop, Measurable (F u) :=
    Eventually.of_forall fun u => by fun_prop
  have h_bound : ∀ᶠ u in atTop, ∀ᵐ t ∂μ, F u t ≤ bound t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    filter_upwards [h_ae_le_x] with t ht
    simp only [F, bound, Set.indicator_of_mem (Set.mem_Iic.mpr ht)]
    rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hu (sub_nonpos.mpr ht)
  have h_fin : ∫⁻ t, bound t ∂μ ≠ ⊤ := by
    change ∫⁻ t, (Set.Iic x).indicator (fun _ => (1 : ℝ≥0∞)) t ∂μ ≠ ⊤
    rw [lintegral_indicator_const measurableSet_Iic (1 : ℝ≥0∞), one_mul]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
  have h_lim : ∀ᵐ t ∂μ, Tendsto (fun u : ℝ => F u t) atTop (𝓝 (f t)) := by
    filter_upwards [h_ae_le_x] with t ht
    by_cases htx : t = x
    · subst htx
      have hf : f t = 1 := by simp [f]
      rw [hf]
      have hconst : (fun u : ℝ => F u t) = fun _ => (1 : ℝ≥0∞) := by
        funext u; simp [F, ENNReal.ofReal_one]
      rw [hconst]
      exact tendsto_const_nhds
    · have hlt : t < x := lt_of_le_of_ne ht htx
      have hf : f t = 0 := by simp [f, htx]
      rw [hf]
      have hmul : Tendsto (fun u : ℝ => u * (t - x)) atTop atBot :=
        tendsto_id.atTop_mul_neg (sub_neg.mpr hlt) tendsto_const_nhds
      have hexp : Tendsto (fun u : ℝ => Real.exp (u * (t - x))) atTop (𝓝 (0 : ℝ)) :=
        Real.tendsto_exp_atBot.comp hmul
      have hof := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hexp
      simpa [F, Function.comp_def] using hof
  have htend := tendsto_lintegral_filter_of_dominated_convergence bound h_meas h_bound h_fin h_lim
  have hf_int : ∫⁻ t, f t ∂μ = μ {x} := by
    change ∫⁻ t, ({x} : Set ℝ).indicator (fun _ => (1 : ℝ≥0∞)) t ∂μ = μ {x}
    rw [lintegral_indicator_const (measurableSet_singleton x) (1 : ℝ≥0∞), one_mul]
  rwa [hf_int] at htend

private lemma le_liminf_rate_of_no_right_mass {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ P) (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) {x : ℝ}
    (hright : (P.map (ξ 0)) (Set.Ioi x) = 0) :
    -cumulantTransform (P.map (ξ 0)) x ≤
      liminf (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ sampleMean ξ n ω})) atTop := by
  let μ := P.map (ξ 0)
  let q : ℝ≥0∞ := μ {x}
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hlim : Tendsto (fun u : ℝ => ENNReal.log (∫⁻ t, ENNReal.ofReal (Real.exp (u * (t - x))) ∂μ)) atTop
      (𝓝 (ENNReal.log q)) := by
    have hbase := tendsto_lintegral_exp_sub_mul_of_no_right_mass hright
    exact ((ENNReal.continuous_log).tendsto q).comp hbase
  have hinf_le : (⨅ u : ℝ, ENNReal.log (∫⁻ t, ENNReal.ofReal (Real.exp (u * (t - x))) ∂μ)) ≤ ENNReal.log q := by
    rw [← hlim.liminf_eq]
    exact iInf_le_liminf
  have hmeas : AEMeasurable (ξ 0) P := (hident 0).aemeasurable_fst
  have hle : ∀ᵐ ω ∂P, ξ 0 ω ≤ x := by
    rw [Measure.map_apply_of_aemeasurable hmeas measurableSet_Ioi] at hright
    exact (measure_eq_zero_iff_ae_notMem.1 hright).mono fun ω hω ↦ not_lt.1 hω
  have hq : q = P {ω | ξ 0 ω = x} := Measure.map_apply_of_aemeasurable hmeas (measurableSet_singleton x)
  have heq : ∀ᶠ n : ℕ in atTop,
      (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ sampleMean ξ n ω}) = ENNReal.log q := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [measure_le_sampleMean_eq_pow_of_ae_le hξ hident hle hn, ← hq, ENNReal.log_pow]
    exact inv_natCast_mul_natCast_mul hn _
  rw [neg_cumulantTransform_eq_iInf_log_lintegral_exp]
  calc (⨅ u : ℝ, ENNReal.log (∫⁻ t, ENNReal.ofReal (Real.exp (u * (t - x))) ∂μ))
      ≤ ENNReal.log q := hinf_le
    _ ≤ liminf (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ sampleMean ξ n ω})) atTop :=
        le_liminf_of_le (by isBoundedDefault) (heq.mono fun _ h => le_of_eq h.symm)

/-! ### Lower bound: the case of positive mass to the right of `x` -/

private lemma measure_Iio_pos_of_mean_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξ : AEMeasurable ξ P) {x : ℝ}
    (hx : (Integrable ξ P ∧ ∫ ω, ξ ω ∂P ≤ x) ∨
      (∫⁻ ω, ENNReal.ofReal (ξ ω) ∂P < ⊤ ∧ ∫⁻ ω, ENNReal.ofReal (-ξ ω) ∂P = ⊤))
    (hright : 0 < (P.map ξ) (Set.Ioi x)) :
    0 < (P.map ξ) (Set.Iio x) := by
  let μ := P.map ξ
  have hμ : IsProbabilityMeasure μ := inferInstance
  by_contra hnot
  have hzero : μ (Set.Iio x) = 0 := le_antisymm (not_lt.mp hnot) zero_le
  have hae_ge : ∀ᵐ t ∂μ, x ≤ t := by
    rw [ae_iff]
    have hset : {t : ℝ | ¬ x ≤ t} = Set.Iio x := by ext t; simp
    rw [hset, hzero]
  rcases hx with ⟨hInt, hmean⟩ | ⟨hpos, hneg⟩
  · have hIntId : Integrable (fun t : ℝ => t) μ := by
      exact (integrable_map_measure aestronglyMeasurable_id hξ).2 (by simpa [Function.comp_def] using hInt)
    have hmean' : ∫ t, t ∂μ ≤ x := by
      have hlaw : HasLaw ξ μ P := ⟨hξ, rfl⟩
      rw [← hlaw.integral_eq]
      exact hmean
    have hIntSub : Integrable (fun t : ℝ => t - x) μ := by
      have h := hIntId.sub (integrable_const (μ := μ) x)
      convert h using 1
    have hnonneg : 0 ≤ᵐ[μ] fun t : ℝ => t - x := by
      filter_upwards [hae_ge] with t ht
      exact sub_nonneg.mpr ht
    have h_int_nonpos : ∫ t, (t - x) ∂μ ≤ 0 := by
      have h := integral_sub (f := fun t : ℝ => t) (g := fun _ : ℝ => x) hIntId (integrable_const (μ := μ) x)
      have hsub : ∫ t, (t - x) ∂μ = ∫ t, t ∂μ - x := by
        simpa [Pi.sub_apply, integral_const] using h
      rw [hsub]; linarith
    have h_int_zero : ∫ t, (t - x) ∂μ = 0 :=
      le_antisymm h_int_nonpos (integral_nonneg_of_ae hnonneg)
    have hae_eq : (fun t : ℝ => t - x) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg hIntSub).1 h_int_zero
    have hae_le : ∀ᵐ t ∂μ, t ≤ x := by
      filter_upwards [hae_eq] with t ht
      have : t - x = 0 := by simpa using ht
      linarith
    have hzero_right : μ (Set.Ioi x) = 0 := by
      rw [ae_iff] at hae_le
      have hset : {t : ℝ | ¬ t ≤ x} = Set.Ioi x := by ext t; simp [not_le]
      rwa [hset] at hae_le
    exact hright.ne' hzero_right
  · have hae_le : ∀ᵐ t ∂μ, -t ≤ -x := by
      filter_upwards [hae_ge] with t ht
      exact neg_le_neg ht
    have hbound : ∀ᵐ t ∂μ, ENNReal.ofReal (-t) ≤ ENNReal.ofReal (-x) :=
      hae_le.mono fun t ht => ENNReal.ofReal_le_ofReal ht
    have hfin_le : ∫⁻ t, ENNReal.ofReal (-t) ∂μ ≤ ENNReal.ofReal (-x) := by
      calc ∫⁻ t, ENNReal.ofReal (-t) ∂μ
          ≤ ∫⁻ t, ENNReal.ofReal (-x) ∂μ := lintegral_mono_ae hbound
        _ = ENNReal.ofReal (-x) * μ Set.univ := by
            rw [lintegral_const]
        _ = ENNReal.ofReal (-x) := by rw [measure_univ, mul_one]
    have hfin_lt : ∫⁻ t, ENNReal.ofReal (-t) ∂μ < ⊤ := hfin_le.trans_lt ENNReal.ofReal_lt_top
    have hnegμ : ∫⁻ t, ENNReal.ofReal (-t) ∂μ = ⊤ := by
      rw [show μ = P.map ξ from rfl]
      rw [lintegral_map' (μ := P) (g := ξ)
        (f := fun t : ℝ => ENNReal.ofReal (-t))
        (Measurable.aemeasurable (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (-t))) hξ]
      exact hneg
    rw [hnegμ] at hfin_lt
    exact (lt_irrefl _) hfin_lt

private lemma cumulantTransform_lt_top_of_pos_measure_Iio_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ] {x : ℝ}
    (hleft : 0 < μ (Set.Iio x)) (hright : 0 < μ (Set.Ioi x)) :
    cumulantTransform μ x < ⊤ := by
  let c : ℝ≥0∞ := min (μ (Set.Iio x)) (μ (Set.Ioi x))
  have hc_pos : 0 < c := lt_min hleft hright
  have hc_le : ∀ u : ℝ, c ≤ ∫⁻ t, ENNReal.ofReal (Real.exp (u * (t - x))) ∂μ := by
    intro u
    by_cases hu : 0 ≤ u
    · refine (min_le_right _ _).trans ?_
      have hpoint : (Set.Ioi x).indicator (fun _ => (1 : ℝ≥0∞)) ≤
          fun t : ℝ => ENNReal.ofReal (Real.exp (u * (t - x))) := by
        intro t
        by_cases ht : t ∈ Set.Ioi x
        · rw [Set.indicator_of_mem ht]
          rw [Set.mem_Ioi] at ht
          have hpos : 0 ≤ u * (t - x) := mul_nonneg hu (sub_nonneg.mpr (le_of_lt ht))
          have hexp : 1 ≤ Real.exp (u * (t - x)) := by
            rw [← Real.exp_zero]
            exact Real.exp_le_exp.mpr hpos
          simpa using ENNReal.ofReal_le_ofReal hexp
        · rw [Set.indicator_of_notMem ht]
          exact zero_le
      calc μ (Set.Ioi x) = ∫⁻ t, (Set.Ioi x).indicator (fun _ => (1 : ℝ≥0∞)) t ∂μ := by
            rw [lintegral_indicator_const measurableSet_Ioi (1 : ℝ≥0∞), one_mul]
        _ ≤ _ := lintegral_mono hpoint
    · have hu' : u < 0 := lt_of_not_ge hu
      refine (min_le_left _ _).trans ?_
      have hpoint : (Set.Iio x).indicator (fun _ => (1 : ℝ≥0∞)) ≤
          fun t : ℝ => ENNReal.ofReal (Real.exp (u * (t - x))) := by
        intro t
        by_cases ht : t ∈ Set.Iio x
        · rw [Set.indicator_of_mem ht]
          rw [Set.mem_Iio] at ht
          have hpos : 0 ≤ u * (t - x) := mul_nonneg_of_nonpos_of_nonpos hu'.le (sub_nonpos.mpr (le_of_lt ht))
          have hexp : 1 ≤ Real.exp (u * (t - x)) := by
            rw [← Real.exp_zero]
            exact Real.exp_le_exp.mpr hpos
          simpa using ENNReal.ofReal_le_ofReal hexp
        · rw [Set.indicator_of_notMem ht]
          exact zero_le
      calc μ (Set.Iio x) = ∫⁻ t, (Set.Iio x).indicator (fun _ => (1 : ℝ≥0∞)) t ∂μ := by
            rw [lintegral_indicator_const measurableSet_Iio (1 : ℝ≥0∞), one_mul]
        _ ≤ _ := lintegral_mono hpoint
  have hlog_bound : ENNReal.log c ≤
      ⨅ u : ℝ, ENNReal.log (∫⁻ t, ENNReal.ofReal (Real.exp (u * (t - x))) ∂μ) := by
    refine le_iInf fun u => ?_
    exact ENNReal.log_le_log (hc_le u)
  have hbot : (⊥ : EReal) < ENNReal.log c := ENNReal.bot_lt_log_iff.mpr hc_pos
  rw [← neg_cumulantTransform_eq_iInf_log_lintegral_exp] at hlog_bound
  have hneg_gt : (⊥ : EReal) < -cumulantTransform μ x := lt_of_lt_of_le hbot hlog_bound
  have hlt : cumulantTransform μ x < ⊤ := by
    have := EReal.neg_lt_neg_iff.mpr hneg_gt
    simpa using this
  exact hlt

private lemma cumulantTransform_eq_iSup_ereal (μ : Measure ℝ) (x : ℝ) :
    cumulantTransform μ x = ⨆ u : ℝ, (((u * x : ℝ) : EReal) - cumulantFunction μ u) := by
  rw [cumulantTransform, legendreFenchel]
  congr 1
  funext u
  have hinner : (⟪u, x⟫ : ℝ) = u * x := by simp [mul_comm]
  rw [hinner]

private lemma cumulantFunction_ne_bot_of_prob {μ : Measure ℝ} [IsProbabilityMeasure μ] (u : ℝ) :
    cumulantFunction μ u ≠ ⊥ := by
  rw [cumulantFunction_eq_log_lintegral_exp_mul, ne_eq, ENNReal.log_eq_bot_iff]
  have hpos : 0 < ∫⁻ t, ENNReal.ofReal (Real.exp (u * t)) ∂μ := by
    have hmeas : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (u * t)) := by fun_prop
    rw [lintegral_pos_iff_support hmeas]
    have hsupp : Function.support (fun t : ℝ => ENNReal.ofReal (Real.exp (u * t))) = Set.univ := by
      ext t
      simp [Function.mem_support, Real.exp_pos]
    rw [hsupp, measure_univ]
    exact zero_lt_one
  exact hpos.ne' 

private lemma cumulantTransform_convex_ineq {μ : Measure ℝ} [IsProbabilityMeasure μ] (x y : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    cumulantTransform μ (a * x + b * y) ≤
      (a : EReal) * cumulantTransform μ x + (b : EReal) * cumulantTransform μ y := by
  rw [cumulantTransform_eq_iSup_ereal μ (a * x + b * y)]
  refine iSup_le fun u => ?_
  have hΛ_bot : cumulantFunction μ u ≠ ⊥ := cumulantFunction_ne_bot_of_prob u
  have hterm_x : (((u * x : ℝ) : EReal) - cumulantFunction μ u) ≤ cumulantTransform μ x := by
    rw [cumulantTransform_eq_iSup_ereal μ x]
    exact le_iSup (fun v : ℝ => (((v * x : ℝ) : EReal) - cumulantFunction μ v)) u
  have hterm_y : (((u * y : ℝ) : EReal) - cumulantFunction μ u) ≤ cumulantTransform μ y := by
    rw [cumulantTransform_eq_iSup_ereal μ y]
    exact le_iSup (fun v : ℝ => (((v * y : ℝ) : EReal) - cumulantFunction μ v)) u
  by_cases hΛ_top : cumulantFunction μ u = ⊤
  · have hbot : (((u * (a * x + b * y) : ℝ) : EReal) - cumulantFunction μ u) = ⊥ := by
      rw [hΛ_top, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
    rw [hbot]
    exact bot_le
  · induction hΛ : cumulantFunction μ u using EReal.rec with
    | bot => exact absurd hΛ hΛ_bot
    | top => exact absurd hΛ hΛ_top
    | coe r =>
        have hsplit : (((u * (a * x + b * y) : ℝ) : EReal) - (r : EReal)) =
            (a : EReal) * ((((u * x : ℝ) : EReal)) - (r : EReal)) +
              (b : EReal) * ((((u * y : ℝ) : EReal)) - (r : EReal)) := by
          rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul,
            ← EReal.coe_add]
          congr 1
          have h1 : a * (u * x - r) + b * (u * y - r) = u * (a * x + b * y) - (a + b) * r := by
            ring
          rw [h1, hab, one_mul]
        rw [hsplit]
        have hx' : (a : EReal) * ((((u * x : ℝ) : EReal)) - (r : EReal)) ≤
            (a : EReal) * cumulantTransform μ x :=
          mul_le_mul_of_nonneg_left (by simpa [hΛ] using hterm_x) (EReal.coe_nonneg.mpr ha)
        have hy' : (b : EReal) * ((((u * y : ℝ) : EReal)) - (r : EReal)) ≤
            (b : EReal) * cumulantTransform μ y :=
          mul_le_mul_of_nonneg_left (by simpa [hΛ] using hterm_y) (EReal.coe_nonneg.mpr hb)
        exact add_le_add hx' hy'

private lemma exists_cumulantTransform_le_add {μ : Measure ℝ} [IsProbabilityMeasure μ] {x y1 : ℝ}
    (hy1 : x < y1) (hx_fin : cumulantTransform μ x < ⊤) (hy1_fin : cumulantTransform μ y1 < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y : ℝ, x < y ∧ y < y1 ∧ cumulantTransform μ y ≤ cumulantTransform μ x + (ε : EReal) := by
  let rx : ℝ := (cumulantTransform μ x).toReal
  let ry : ℝ := (cumulantTransform μ y1).toReal
  have hx_ge : 0 ≤ cumulantTransform μ x := cumulantTransform_nonneg μ x
  have hy_ge : 0 ≤ cumulantTransform μ y1 := cumulantTransform_nonneg μ y1
  have hx_ne_bot : cumulantTransform μ x ≠ ⊥ := by
    intro h; rw [h] at hx_ge; exact not_le_of_gt EReal.bot_lt_zero hx_ge
  have hy_ne_bot : cumulantTransform μ y1 ≠ ⊥ := by
    intro h; rw [h] at hy_ge; exact not_le_of_gt EReal.bot_lt_zero hy_ge
  have hx_eq : ((rx : ℝ) : EReal) = cumulantTransform μ x := EReal.coe_toReal (ne_of_lt hx_fin) hx_ne_bot
  have hy_eq : ((ry : ℝ) : EReal) = cumulantTransform μ y1 := EReal.coe_toReal (ne_of_lt hy1_fin) hy_ne_bot
  have h_diff_bound : ∃ b : ℝ, 0 < b ∧ b < 1 ∧ b * (ry - rx) ≤ ε := by
    by_cases hle : ry - rx ≤ 0
    · exact ⟨1 / 2, by norm_num, by norm_num, by nlinarith⟩
    · push Not at hle
      let b : ℝ := min (1 / 2) (ε / (2 * (ry - rx)))
      have hb_pos : 0 < b := lt_min (by norm_num) (by positivity)
      have hb_lt_one : b < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hb_le : b ≤ ε / (2 * (ry - rx)) := min_le_right _ _
      have hprod : b * (ry - rx) ≤ ε := by
        have h1 : b * (ry - rx) ≤ (ε / (2 * (ry - rx))) * (ry - rx) :=
          mul_le_mul_of_nonneg_right hb_le hle.le
        have h2 : (ε / (2 * (ry - rx))) * (ry - rx) = ε / 2 := by
          field_simp [hle.ne']
        linarith
      exact ⟨b, hb_pos, hb_lt_one, hprod⟩
  obtain ⟨b, hb0, hb1, hb_le⟩ := h_diff_bound
  let a : ℝ := 1 - b
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have hab : a + b = 1 := by dsimp [a]; ring
  let y : ℝ := a * x + b * y1
  refine ⟨y, ?_, ?_, ?_⟩
  · dsimp [y, a]
    nlinarith
  · dsimp [y, a]
    nlinarith
  · have hconv := cumulantTransform_convex_ineq (μ := μ) x y1 ha0 hb0.le hab
    have hreal : (a : EReal) * cumulantTransform μ x + (b : EReal) * cumulantTransform μ y1 =
        ((a * rx + b * ry : ℝ) : EReal) := by
      rw [← hx_eq, ← hy_eq, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    rw [hreal] at hconv
    refine hconv.trans ?_
    have hle_real : a * rx + b * ry ≤ rx + ε := by
      have h : a * rx + b * ry - rx = b * (ry - rx) := by dsimp [a]; ring
      linarith
    have hx_le : cumulantTransform μ x + (ε : EReal) = ((rx + ε : ℝ) : EReal) := by
      rw [← hx_eq, ← EReal.coe_add]
    rw [hx_le]
    exact EReal.coe_le_coe_iff.mpr hle_real

private lemma exists_pos_measure_Ioi_add {μ : Measure ℝ} {y : ℝ} (h : 0 < μ (Set.Ioi y)) :
    ∃ δ > 0, 0 < μ (Set.Ioi (y + δ)) := by
  by_contra hnone
  have hzero : ∀ n : ℕ, μ (Set.Ioi (y + ((n + 1 : ℕ) : ℝ)⁻¹)) = 0 := by
    intro n
    have hpos : 0 < ((n + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
    have hnot : ¬ 0 < μ (Set.Ioi (y + ((n + 1 : ℕ) : ℝ)⁻¹)) := fun hh => hnone ⟨_, hpos, hh⟩
    exact le_antisymm (not_lt.mp hnot) zero_le
  have hunion : Set.Ioi y = ⋃ n : ℕ, Set.Ioi (y + ((n + 1 : ℕ) : ℝ)⁻¹) := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_iUnion]
    constructor
    · intro ht
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr ht)
      refine ⟨N, ?_⟩
      have hN' : ((N + 1 : ℕ) : ℝ)⁻¹ < t - y := by simpa [one_div, sub_eq_add_neg, add_comm] using hN
      linarith
    · rintro ⟨n, ht⟩
      have hpos : 0 < ((n + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
      linarith
  have : μ (Set.Ioi y) = 0 := by
    rw [hunion]
    exact measure_iUnion_null hzero
  exact h.ne' this

private lemma exists_pos_measure_Iio_sub {μ : Measure ℝ} {y : ℝ} (h : 0 < μ (Set.Iio y)) :
    ∃ δ > 0, 0 < μ (Set.Iio (y - δ)) := by
  by_contra hnone
  have hzero : ∀ n : ℕ, μ (Set.Iio (y - ((n + 1 : ℕ) : ℝ)⁻¹)) = 0 := by
    intro n
    have hpos : 0 < ((n + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
    have hnot : ¬ 0 < μ (Set.Iio (y - ((n + 1 : ℕ) : ℝ)⁻¹)) := fun hh => hnone ⟨_, hpos, hh⟩
    exact le_antisymm (not_lt.mp hnot) zero_le
  have hunion : Set.Iio y = ⋃ n : ℕ, Set.Iio (y - ((n + 1 : ℕ) : ℝ)⁻¹) := by
    ext t
    simp only [Set.mem_Iio, Set.mem_iUnion]
    constructor
    · intro ht
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr ht)
      refine ⟨N, ?_⟩
      have hN' : ((N + 1 : ℕ) : ℝ)⁻¹ < y - t := by simpa [one_div] using hN
      linarith
    · rintro ⟨n, ht⟩
      have hpos : 0 < ((n + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
      linarith
  have : μ (Set.Iio y) = 0 := by
    rw [hunion]
    exact measure_iUnion_null hzero
  exact h.ne' this

private lemma exists_pos_measure_restrict_Icc_of_pos_Ioi {μ : Measure ℝ} {y : ℝ}
    (h : 0 < μ (Set.Ioi y)) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ 0 < μ.restrict (Set.Icc (-R₀) R₀) (Set.Ioi y) := by
  let s : ℕ → Set ℝ := fun n => Set.Ioi y ∩ Set.Icc (-(((n + 1 : ℕ) : ℝ))) (((n + 1 : ℕ) : ℝ))
  have hs_union : Set.Ioi y = ⋃ n : ℕ, s n := by
    ext t
    simp only [Set.mem_iUnion, s, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc]
    constructor
    · intro ht
      obtain ⟨N, hN⟩ := exists_nat_gt |t|
      have hmem : t ∈ Set.Icc (-(((N + 1 : ℕ) : ℝ))) (((N + 1 : ℕ) : ℝ)) := by
        apply abs_le.mp
        have : (N : ℝ) + 1 > |t| := by linarith
        simpa [Nat.cast_add, Nat.cast_one] using this.le
      refine ⟨N, ht, ?_, ?_⟩
      · simpa using hmem.1
      · simpa using hmem.2
    · rintro ⟨n, ht, _, _⟩; exact ht
  by_contra hnone
  have hzero : ∀ n : ℕ, μ (s n) = 0 := by
    intro n
    have hnot : ¬ 0 < μ.restrict (Set.Icc (-(((n + 1 : ℕ) : ℝ))) (((n + 1 : ℕ) : ℝ))) (Set.Ioi y) := by
      intro hpos
      exact hnone ⟨(((n + 1 : ℕ) : ℝ)), Nat.cast_pos.mpr (Nat.succ_pos n), hpos⟩
    have hle : μ.restrict (Set.Icc (-(((n + 1 : ℕ) : ℝ))) (((n + 1 : ℕ) : ℝ))) (Set.Ioi y) = 0 :=
      le_antisymm (not_lt.mp hnot) zero_le
    rw [Measure.restrict_apply measurableSet_Ioi] at hle
    convert hle using 1
  have : μ (Set.Ioi y) = 0 := by
    rw [hs_union]
    exact measure_iUnion_null hzero
  exact h.ne' this

private lemma exists_pos_measure_restrict_Icc_of_pos_Iio {μ : Measure ℝ} {y : ℝ}
    (h : 0 < μ (Set.Iio y)) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ 0 < μ.restrict (Set.Icc (-R₀) R₀) (Set.Iio y) := by
  let s : ℕ → Set ℝ := fun n => Set.Iio y ∩ Set.Icc (-(((n + 1 : ℕ) : ℝ))) (((n + 1 : ℕ) : ℝ))
  have hs_union : Set.Iio y = ⋃ n : ℕ, s n := by
    ext t
    simp only [Set.mem_iUnion, s, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc]
    constructor
    · intro ht
      obtain ⟨N, hN⟩ := exists_nat_gt |t|
      have hmem : t ∈ Set.Icc (-(((N + 1 : ℕ) : ℝ))) (((N + 1 : ℕ) : ℝ)) := by
        apply abs_le.mp
        have : (N : ℝ) + 1 > |t| := by linarith
        simpa [Nat.cast_add, Nat.cast_one] using this.le
      refine ⟨N, ht, ?_, ?_⟩
      · simpa using hmem.1
      · simpa using hmem.2
    · rintro ⟨n, ht, _, _⟩; exact ht
  by_contra hnone
  have hzero : ∀ n : ℕ, μ (s n) = 0 := by
    intro n
    have hnot : ¬ 0 < μ.restrict (Set.Icc (-(((n + 1 : ℕ) : ℝ))) (((n + 1 : ℕ) : ℝ))) (Set.Iio y) := by
      intro hpos
      exact hnone ⟨(((n + 1 : ℕ) : ℝ)), Nat.cast_pos.mpr (Nat.succ_pos n), hpos⟩
    have hle : μ.restrict (Set.Icc (-(((n + 1 : ℕ) : ℝ))) (((n + 1 : ℕ) : ℝ))) (Set.Iio y) = 0 :=
      le_antisymm (not_lt.mp hnot) zero_le
    rw [Measure.restrict_apply measurableSet_Iio] at hle
    convert hle using 1
  have : μ (Set.Iio y) = 0 := by
    rw [hs_union]
    exact measure_iUnion_null hzero
  exact h.ne' this

private lemma exists_pos_measure_restrict_Icc_both {μ : Measure ℝ} {y : ℝ}
    (hleft : 0 < μ (Set.Iio y)) (hright : 0 < μ (Set.Ioi y)) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ 0 < μ.restrict (Set.Icc (-R₀) R₀) (Set.Iio y) ∧
      0 < μ.restrict (Set.Icc (-R₀) R₀) (Set.Ioi y) := by
  obtain ⟨R₁, hR₁, h₁⟩ := exists_pos_measure_restrict_Icc_of_pos_Iio hleft
  obtain ⟨R₂, hR₂, h₂⟩ := exists_pos_measure_restrict_Icc_of_pos_Ioi hright
  refine ⟨max R₁ R₂, lt_of_lt_of_le hR₁ (le_max_left _ _), ?_, ?_⟩
  · have hsub : Set.Icc (-R₁) R₁ ⊆ Set.Icc (-(max R₁ R₂)) (max R₁ R₂) := by
      intro t ht
      constructor <;> linarith [ht.1, ht.2, le_max_left R₁ R₂, le_max_right R₁ R₂]
    exact lt_of_lt_of_le h₁ (Measure.restrict_mono_set μ hsub (Set.Iio y))
  · have hsub : Set.Icc (-R₂) R₂ ⊆ Set.Icc (-(max R₁ R₂)) (max R₁ R₂) := by
      intro t ht
      constructor <;> linarith [ht.1, ht.2, le_max_left R₁ R₂, le_max_right R₁ R₂]
    exact lt_of_lt_of_le h₂ (Measure.restrict_mono_set μ hsub (Set.Ioi y))

private lemma tendsto_mgf_sub_atTop_of_pos_measure_Ioi {μ : Measure ℝ} [IsFiniteMeasure μ] {y : ℝ}
    (hright : 0 < μ (Set.Ioi y)) (hInt : ∀ u : ℝ, Integrable (fun t : ℝ => Real.exp (u * (t - y))) μ) :
    Tendsto (mgf (fun t : ℝ => t - y) μ) atTop atTop := by
  obtain ⟨δ, hδ, hp⟩ := exists_pos_measure_Ioi_add hright
  let p : ℝ := (μ (Set.Ioi (y + δ))).toReal
  have hp_pos : 0 < p := ENNReal.toReal_pos hp.ne' (measure_ne_top μ _)
  have hp_real : p = μ.real (Set.Ioi (y + δ)) := by simp [p, Measure.real]
  have h_lower : ∀ᶠ u in atTop, p * Real.exp (δ * u) ≤ mgf (fun t : ℝ => t - y) μ u := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    have h_int_ind : Integrable ((Set.Ioi (y + δ)).indicator (fun _ : ℝ => Real.exp (δ * u))) μ :=
      (integrable_const (μ := μ) (Real.exp (δ * u))).indicator measurableSet_Ioi
    have h_point : ∀ t : ℝ, (Set.Ioi (y + δ)).indicator (fun _ : ℝ => Real.exp (δ * u)) t ≤
        Real.exp (u * (t - y)) := by
      intro t
      by_cases ht : t ∈ Set.Ioi (y + δ)
      · rw [Set.indicator_of_mem ht]
        have ht' : y + δ < t := ht
        have hsub : δ ≤ t - y := by linarith
        have hmul : δ * u ≤ u * (t - y) := by
          rw [mul_comm δ u]
          exact mul_le_mul_of_nonneg_left hsub hu
        exact Real.exp_le_exp.mpr hmul
      · rw [Set.indicator_of_notMem ht]
        exact (Real.exp_pos _).le
    have hcalc : p * Real.exp (δ * u) =
        ∫ t, (Set.Ioi (y + δ)).indicator (fun _ : ℝ => Real.exp (δ * u)) t ∂μ := by
      rw [integral_indicator_const (μ := μ) (Real.exp (δ * u)) measurableSet_Ioi, smul_eq_mul, hp_real,
        mul_comm]
    calc p * Real.exp (δ * u)
        = ∫ t, (Set.Ioi (y + δ)).indicator (fun _ : ℝ => Real.exp (δ * u)) t ∂μ := hcalc
      _ ≤ ∫ t, Real.exp (u * (t - y)) ∂μ := integral_mono h_int_ind (hInt u) h_point
      _ = mgf (fun t : ℝ => t - y) μ u := by rw [mgf]
  have hlin : Tendsto (fun u : ℝ => δ * u) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (f := id) hδ tendsto_id
  have hexp : Tendsto (fun u : ℝ => Real.exp (δ * u)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hlin
  have hcomp : Tendsto (fun u : ℝ => p * Real.exp (δ * u)) atTop atTop :=
    Filter.Tendsto.pos_mul_atTop hp_pos tendsto_const_nhds hexp
  exact Filter.tendsto_atTop_mono' atTop h_lower hcomp

private lemma tendsto_mgf_sub_atBot_of_pos_measure_Iio {μ : Measure ℝ} [IsFiniteMeasure μ] {y : ℝ}
    (hleft : 0 < μ (Set.Iio y)) (hInt : ∀ u : ℝ, Integrable (fun t : ℝ => Real.exp (u * (t - y))) μ) :
    Tendsto (mgf (fun t : ℝ => t - y) μ) atBot atTop := by
  obtain ⟨δ, hδ, hq⟩ := exists_pos_measure_Iio_sub hleft
  let q : ℝ := (μ (Set.Iio (y - δ))).toReal
  have hq_pos : 0 < q := ENNReal.toReal_pos hq.ne' (measure_ne_top μ _)
  have hq_real : q = μ.real (Set.Iio (y - δ)) := by simp [q, Measure.real]
  have h_lower : ∀ᶠ u in atBot, q * Real.exp (δ * (-u)) ≤ mgf (fun t : ℝ => t - y) μ u := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with u hu
    have h_int_ind : Integrable ((Set.Iio (y - δ)).indicator (fun _ : ℝ => Real.exp (δ * (-u)))) μ :=
      (integrable_const (μ := μ) (Real.exp (δ * (-u)))).indicator measurableSet_Iio
    have h_point : ∀ t : ℝ, (Set.Iio (y - δ)).indicator (fun _ : ℝ => Real.exp (δ * (-u))) t ≤
        Real.exp (u * (t - y)) := by
      intro t
      by_cases ht : t ∈ Set.Iio (y - δ)
      · rw [Set.indicator_of_mem ht]
        have ht' : t < y - δ := ht
        have hsub : δ ≤ y - t := by linarith
        have hmul : δ * (-u) ≤ u * (t - y) := by
          calc δ * (-u) = (-u) * δ := by ring
            _ ≤ (-u) * (y - t) := mul_le_mul_of_nonneg_left hsub (neg_nonneg.mpr hu)
            _ = u * (t - y) := by ring
        exact Real.exp_le_exp.mpr hmul
      · rw [Set.indicator_of_notMem ht]
        exact (Real.exp_pos _).le
    have hcalc : q * Real.exp (δ * (-u)) =
        ∫ t, (Set.Iio (y - δ)).indicator (fun _ : ℝ => Real.exp (δ * (-u))) t ∂μ := by
      rw [integral_indicator_const (μ := μ) (Real.exp (δ * (-u))) measurableSet_Iio, smul_eq_mul, hq_real,
        mul_comm]
    calc q * Real.exp (δ * (-u))
        = ∫ t, (Set.Iio (y - δ)).indicator (fun _ : ℝ => Real.exp (δ * (-u))) t ∂μ := hcalc
      _ ≤ ∫ t, Real.exp (u * (t - y)) ∂μ := integral_mono h_int_ind (hInt u) h_point
      _ = mgf (fun t : ℝ => t - y) μ u := by rw [mgf]
  have hlin : Tendsto (fun u : ℝ => δ * (-u)) atBot atTop :=
    Filter.Tendsto.const_mul_atTop (f := fun u : ℝ => -u) hδ tendsto_neg_atBot_atTop
  have hexp : Tendsto (fun u : ℝ => Real.exp (δ * (-u))) atBot atTop :=
    Real.tendsto_exp_atTop.comp hlin
  have hcomp : Tendsto (fun u : ℝ => q * Real.exp (δ * (-u))) atBot atTop :=
    Filter.Tendsto.pos_mul_atTop hq_pos tendsto_const_nhds hexp
  exact Filter.tendsto_atTop_mono' atBot h_lower hcomp

private lemma exists_minimizer_mgf_sub {μ : Measure ℝ} [IsFiniteMeasure μ] {y : ℝ}
    (hleft : 0 < μ (Set.Iio y)) (hright : 0 < μ (Set.Ioi y))
    (hInt : ∀ u : ℝ, Integrable (fun t : ℝ => Real.exp (u * (t - y))) μ) :
    ∃ u₀ : ℝ, (∀ u : ℝ, mgf (fun t : ℝ => t - y) μ u₀ ≤ mgf (fun t : ℝ => t - y) μ u) ∧
      (0 : ℝ) < mgf (fun t : ℝ => t - y) μ u₀ ∧
      ∫ t, (t - y) * Real.exp (u₀ * (t - y)) ∂μ = 0 := by
  let ψ : ℝ → ℝ := mgf (fun t : ℝ => t - y) μ
  have hcont : Continuous ψ := by
    exact continuous_mgf (X := fun t : ℝ => t - y) (μ := μ) hInt
  have htop : Tendsto ψ atTop atTop := tendsto_mgf_sub_atTop_of_pos_measure_Ioi hright hInt
  have hbot : Tendsto ψ atBot atTop := tendsto_mgf_sub_atBot_of_pos_measure_Iio hleft hInt
  have hcocompact : ∀ᶠ u in Filter.cocompact ℝ, ψ 0 ≤ ψ u := by
    rw [cocompact_eq_atBot_atTop]
    exact ⟨hbot.eventually_ge_atTop (ψ 0), htop.eventually_ge_atTop (ψ 0)⟩
  obtain ⟨u₀, hmin⟩ := hcont.exists_forall_le' (0 : ℝ) hcocompact
  have hmem : u₀ ∈ interior (integrableExpSet (fun t : ℝ => t - y) μ) := by
    have hset : integrableExpSet (fun t : ℝ => t - y) μ = Set.univ :=
      Set.eq_univ_of_forall hInt
    rw [hset, interior_univ]
    exact Set.mem_univ _
  have hderiv : HasDerivAt ψ (∫ t, (t - y) * Real.exp (u₀ * (t - y)) ∂μ) u₀ :=
    hasDerivAt_mgf (X := fun t : ℝ => t - y) (μ := μ) hmem
  have hloc : IsLocalMin ψ u₀ := Filter.Eventually.of_forall fun u => hmin u
  have hzero : ∫ t, (t - y) * Real.exp (u₀ * (t - y)) ∂μ = 0 :=
    hloc.hasDerivAt_eq_zero hderiv
  have hsupp : 0 < μ (Function.support (fun t : ℝ => Real.exp (u₀ * (t - y)))) := by
    have hsupp_eq : Function.support (fun t : ℝ => Real.exp (u₀ * (t - y))) = Set.univ := by
      ext t; simp [Function.mem_support]
    rw [hsupp_eq]
    exact hright.trans_le (measure_mono (Set.subset_univ _))
  have hpos : 0 < ψ u₀ := by
    change 0 < ∫ t, Real.exp (u₀ * (t - y)) ∂μ
    rw [integral_pos_iff_support_of_nonneg (fun t : ℝ => (Real.exp_pos _).le) (hInt u₀)]
    exact hsupp
  exact ⟨u₀, hmin, hpos, hzero⟩

private noncomputable def tiltDensity (R y u ψ : ℝ) : ℝ → ℝ≥0 :=
  fun t => if t ∈ Set.Icc (-R) R then Real.toNNReal (Real.exp (u * (t - y)) / ψ) else 0

private noncomputable def tiltMeasure (μ : Measure ℝ) (R y u ψ : ℝ) : Measure ℝ :=
  μ.withDensity fun t => (tiltDensity R y u ψ t : ℝ≥0∞)

private lemma measurable_tiltDensity (R y u ψ : ℝ) : Measurable (tiltDensity R y u ψ) := by
  unfold tiltDensity
  exact Measurable.ite measurableSet_Icc (by fun_prop) measurable_const

private lemma tiltMeasure_ae_mem_Icc (μ : Measure ℝ) (R y u ψ : ℝ) :
    ∀ᵐ t ∂(tiltMeasure μ R y u ψ), t ∈ Set.Icc (-R) R := by
  rw [ae_iff]
  change tiltMeasure μ R y u ψ (Set.Icc (-R) R)ᶜ = 0
  rw [tiltMeasure, withDensity_apply _ measurableSet_Icc.compl]
  exact (setLIntegral_eq_zero_iff measurableSet_Icc.compl
    (measurable_coe_nnreal_ennreal.comp (measurable_tiltDensity R y u ψ))).2
    (Eventually.of_forall fun t ht => by
      have ht' : t ∉ Set.Icc (-R) R := by simpa using ht
      simp [tiltDensity, ht'])

private lemma tiltMeasure_univ {μ : Measure ℝ} [IsProbabilityMeasure μ] {R y u ψ : ℝ}
    (hψ : 0 < ψ)
    (hψ_def : ψ = ∫ t, Real.exp (u * (t - y)) ∂(μ.restrict (Set.Icc (-R) R)))
    (hInt : Integrable (fun t : ℝ => Real.exp (u * (t - y))) (μ.restrict (Set.Icc (-R) R))) :
    tiltMeasure μ R y u ψ Set.univ = 1 := by
  rw [tiltMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h_eq : (fun t : ℝ => (tiltDensity R y u ψ t : ℝ≥0∞)) =
      (Set.Icc (-R) R).indicator (fun t => ENNReal.ofReal (Real.exp (u * (t - y)) / ψ)) := by
    funext t
    by_cases ht : t ∈ Set.Icc (-R) R
    · simp [tiltDensity, ht, ENNReal.ofNNReal_toNNReal]
    · simp [tiltDensity, ht]
  rw [h_eq, lintegral_indicator measurableSet_Icc]
  have hdiv : (fun t : ℝ => ENNReal.ofReal (Real.exp (u * (t - y)) / ψ)) =
      fun t => ENNReal.ofReal (Real.exp (u * (t - y))) * (ENNReal.ofReal ψ)⁻¹ := by
    funext t
    rw [ENNReal.ofReal_div_of_pos hψ, div_eq_mul_inv]
  rw [hdiv]
  have hmeas_exp : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (u * (t - y))) := by fun_prop
  rw [lintegral_mul_const'' _ hmeas_exp.aemeasurable]
  have hlin : (∫⁻ t in Set.Icc (-R) R, ENNReal.ofReal (Real.exp (u * (t - y))) ∂μ) = ENNReal.ofReal ψ := by
    rw [hψ_def]
    exact (ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
  rw [hlin]
  have h0 : ENNReal.ofReal ψ ≠ 0 := (ENNReal.ofReal_pos.mpr hψ).ne'
  have htop : ENNReal.ofReal ψ ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.mul_inv_cancel h0 htop]

private lemma tiltMeasure_log_props {μ : Measure ℝ} [IsProbabilityMeasure μ] {R y u ψ : ℝ}
    (hR : 0 ≤ R) (hψ : 0 < ψ)
    (hψ_def : ψ = ∫ t, Real.exp (u * (t - y)) ∂(μ.restrict (Set.Icc (-R) R)))
    (hderiv_zero : ∫ t, (t - y) * Real.exp (u * (t - y)) ∂(μ.restrict (Set.Icc (-R) R)) = 0)
    (hInt : Integrable (fun t : ℝ => Real.exp (u * (t - y))) (μ.restrict (Set.Icc (-R) R))) :
    Integrable (fun t : ℝ => Real.log (tiltDensity R y u ψ t)) (tiltMeasure μ R y u ψ) ∧
      ∫ t, Real.log (tiltDensity R y u ψ t) ∂(tiltMeasure μ R y u ψ) = - Real.log ψ := by
  let μR : Measure ℝ := μ.restrict (Set.Icc (-R) R)
  let g : ℝ → ℝ≥0 := tiltDensity R y u ψ
  have hνprob : IsProbabilityMeasure (tiltMeasure μ R y u ψ) :=
    ⟨tiltMeasure_univ (μ := μ) hψ hψ_def hInt⟩
  have hg_meas : Measurable g := measurable_tiltDensity R y u ψ
  have hlog_meas : Measurable fun t : ℝ => Real.log (g t) :=
    (hg_meas.coe_nnreal_real).log
  have hlog_ae : AEStronglyMeasurable (fun t : ℝ => Real.log (g t)) (tiltMeasure μ R y u ψ) :=
    hlog_meas.aestronglyMeasurable
  let C : ℝ := |u| * (R + |y|) + |Real.log ψ| + 1
  have hlog_bound : ∀ᵐ t ∂(tiltMeasure μ R y u ψ), ‖Real.log (g t)‖ ≤ C := by
    apply Eventually.of_forall
    intro t
    by_cases ht : t ∈ Set.Icc (-R) R
    · have hgt : (g t : ℝ) = Real.exp (u * (t - y)) / ψ := by
        simp [g, tiltDensity, ht, Real.coe_toNNReal _ (div_nonneg (Real.exp_pos _).le hψ.le)]
      have hlog_eq : Real.log (g t) = u * (t - y) - Real.log ψ := by
        rw [hgt, Real.log_div (Real.exp_pos _).ne' hψ.ne', Real.log_exp]
      rw [hlog_eq, Real.norm_eq_abs]
      have ht_abs : |t| ≤ R := abs_le.mpr ht
      have h1 : |u * (t - y)| ≤ |u| * (R + |y|) := by
        calc |u * (t - y)| = |u| * |t - y| := abs_mul _ _
          _ ≤ |u| * (|t| + |y|) := by gcongr; exact abs_sub _ _
          _ ≤ |u| * (R + |y|) := by gcongr
      calc |u * (t - y) - Real.log ψ|
          ≤ |u * (t - y)| + |Real.log ψ| := abs_sub _ _
        _ ≤ |u| * (R + |y|) + |Real.log ψ| := by linarith
        _ ≤ C := by dsimp [C]; linarith
    · have hgt : g t = 0 := by simp [g, tiltDensity, ht]
      rw [hgt]
      simp only [NNReal.coe_zero, Real.log_zero, norm_zero]
      dsimp [C]
      positivity
  have hlog_int : Integrable (fun t : ℝ => Real.log (g t)) (tiltMeasure μ R y u ψ) :=
    Integrable.of_bound hlog_ae C hlog_bound
  refine ⟨by simpa [g] using hlog_int, ?_⟩
  change ∫ t, Real.log (g t) ∂(tiltMeasure μ R y u ψ) = - Real.log ψ
  change ∫ t, Real.log (g t) ∂(μ.withDensity fun t => (g t : ℝ≥0∞)) = - Real.log ψ
  rw [integral_withDensity_eq_integral_toReal_smul₀ (f := fun t : ℝ => (g t : ℝ≥0∞))
    ((measurable_coe_nnreal_ennreal.comp hg_meas).aemeasurable)
    (Eventually.of_forall fun _ => ENNReal.coe_lt_top)]
  change ∫ t, (g t : ℝ) * Real.log (g t) ∂μ = - Real.log ψ
  let F : ℝ → ℝ := fun t => (g t : ℝ) * Real.log (g t)
  have hcompl : ∀ t, t ∉ Set.Icc (-R) R → F t = 0 := by
    intro t ht
    have hgt : g t = 0 := by simp [g, tiltDensity, ht]
    simp [F, hgt]
  rw [show (fun t : ℝ => (g t : ℝ) * Real.log (g t)) = F from rfl]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ) (s := Set.Icc (-R) R) hcompl]
  have hcongr : Set.EqOn F
      (fun t : ℝ => (Real.exp (u * (t - y)) / ψ) * (u * (t - y) - Real.log ψ)) (Set.Icc (-R) R) := by
    intro t ht
    have hgt : (g t : ℝ) = Real.exp (u * (t - y)) / ψ := by
      simp [g, tiltDensity, ht, Real.coe_toNNReal _ (div_nonneg (Real.exp_pos _).le hψ.le)]
    have hlog_eq : Real.log (g t) = u * (t - y) - Real.log ψ := by
      rw [hgt, Real.log_div (Real.exp_pos _).ne' hψ.ne', Real.log_exp]
    dsimp [F]
    rw [hlog_eq, hgt]
  rw [setIntegral_congr_fun measurableSet_Icc hcongr]
  change ∫ t, (Real.exp (u * (t - y)) / ψ) * (u * (t - y) - Real.log ψ) ∂μR = - Real.log ψ
  have hInt_tg : Integrable (fun t : ℝ => (t - y) * Real.exp (u * (t - y))) μR := by
    have hbdd : ∀ᵐ t ∂μR, ‖t - y‖ ≤ R + |y| := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have ht1 : |t| ≤ R := abs_le.mpr ht
      calc ‖t - y‖ = |t - y| := Real.norm_eq_abs _
        _ ≤ |t| + |y| := abs_sub _ _
        _ ≤ R + |y| := by linarith
    exact hInt.bdd_mul (by fun_prop : AEStronglyMeasurable (fun t : ℝ => t - y) μR) hbdd
  have hrewrite : (fun t : ℝ => (Real.exp (u * (t - y)) / ψ) * (u * (t - y) - Real.log ψ)) =
      fun t => (u / ψ) * ((t - y) * Real.exp (u * (t - y))) +
        (- Real.log ψ / ψ) * Real.exp (u * (t - y)) := by
    funext t; ring
  rw [hrewrite, integral_add (hInt_tg.const_mul (u / ψ)) (hInt.const_mul (-Real.log ψ / ψ)),
    integral_const_mul, integral_const_mul]
  change (u / ψ) * (∫ t, (t - y) * Real.exp (u * (t - y)) ∂μR) +
      (-Real.log ψ / ψ) * (∫ t, Real.exp (u * (t - y)) ∂μR) = - Real.log ψ
  rw [hderiv_zero, ← hψ_def]
  field_simp [hψ.ne']
  ring

private lemma integrable_exp_sub_of_restrict_Icc {μ : Measure ℝ} [IsFiniteMeasure μ] {y R u : ℝ} :
    Integrable (fun t : ℝ => Real.exp (u * (t - y))) (μ.restrict (Set.Icc (-R) R)) := by
  have hIcc : ∀ᵐ t ∂(μ.restrict (Set.Icc (-R) R)), t - y ∈ Set.Icc (-R - y) (R - y) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    constructor <;> linarith [ht.1, ht.2]
  exact integrable_exp_mul_of_mem_Icc (X := fun t : ℝ => t - y) (a := -R - y) (b := R - y)
    (t := u) (by fun_prop) hIcc

private lemma integrable_mul_exp_sub_of_restrict_Icc {μ : Measure ℝ} [IsFiniteMeasure μ] {y R u : ℝ} :
    Integrable (fun t : ℝ => (t - y) * Real.exp (u * (t - y))) (μ.restrict (Set.Icc (-R) R)) := by
  have hInt := integrable_exp_sub_of_restrict_Icc (μ := μ) (y := y) (R := R) (u := u)
  have hbdd : ∀ᵐ t ∂(μ.restrict (Set.Icc (-R) R)), ‖t - y‖ ≤ R + |y| := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht1 : |t| ≤ R := abs_le.mpr ht
    calc ‖t - y‖ = |t - y| := Real.norm_eq_abs _
      _ ≤ |t| + |y| := abs_sub _ _
      _ ≤ R + |y| := by linarith
  exact hInt.bdd_mul (by fun_prop : AEStronglyMeasurable (fun t : ℝ => t - y) _) hbdd

private lemma tiltMeasure_mean {μ : Measure ℝ} [IsProbabilityMeasure μ] {R y u ψ : ℝ}
    (hψ : 0 < ψ)
    (hψ_def : ψ = ∫ t, Real.exp (u * (t - y)) ∂(μ.restrict (Set.Icc (-R) R)))
    (hderiv_zero : ∫ t, (t - y) * Real.exp (u * (t - y)) ∂(μ.restrict (Set.Icc (-R) R)) = 0)
    (hInt : Integrable (fun t : ℝ => Real.exp (u * (t - y))) (μ.restrict (Set.Icc (-R) R))) :
    ∫ t, t ∂(tiltMeasure μ R y u ψ) = y := by
  let μR : Measure ℝ := μ.restrict (Set.Icc (-R) R)
  let g : ℝ → ℝ≥0 := tiltDensity R y u ψ
  have hg_meas : Measurable g := measurable_tiltDensity R y u ψ
  change ∫ t, t ∂(μ.withDensity fun t => (g t : ℝ≥0∞)) = y
  rw [integral_withDensity_eq_integral_toReal_smul₀ (f := fun t : ℝ => (g t : ℝ≥0∞))
    ((measurable_coe_nnreal_ennreal.comp hg_meas).aemeasurable)
    (Eventually.of_forall fun _ => ENNReal.coe_lt_top)]
  change ∫ t, (g t : ℝ) * t ∂μ = y
  have hcompl : ∀ t, t ∉ Set.Icc (-R) R → (g t : ℝ) * t = 0 := by
    intro t ht
    have hgt : g t = 0 := by simp [g, tiltDensity, ht]
    simp [hgt]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ) hcompl]
  have hcongr : Set.EqOn (fun t : ℝ => (g t : ℝ) * t)
      (fun t : ℝ => (Real.exp (u * (t - y)) / ψ) * (t - y) + y * (Real.exp (u * (t - y)) / ψ))
      (Set.Icc (-R) R) := by
    intro t ht
    have hgt : (g t : ℝ) = Real.exp (u * (t - y)) / ψ := by
      simp [g, tiltDensity, ht, Real.coe_toNNReal _ (div_nonneg (Real.exp_pos _).le hψ.le)]
    change (g t : ℝ) * t = Real.exp (u * (t - y)) / ψ * (t - y) + y * (Real.exp (u * (t - y)) / ψ)
    rw [hgt]; ring
  rw [setIntegral_congr_fun measurableSet_Icc hcongr]
  change ∫ t, (Real.exp (u * (t - y)) / ψ) * (t - y) + y * (Real.exp (u * (t - y)) / ψ) ∂μR = y
  have hInt_tg : Integrable (fun t : ℝ => (t - y) * Real.exp (u * (t - y))) μR :=
    integrable_mul_exp_sub_of_restrict_Icc (μ := μ) (y := y) (R := R) (u := u)
  have hrewrite : (fun t : ℝ => (Real.exp (u * (t - y)) / ψ) * (t - y) +
        y * (Real.exp (u * (t - y)) / ψ)) =
      fun t => (1 / ψ) * ((t - y) * Real.exp (u * (t - y))) +
        (y / ψ) * Real.exp (u * (t - y)) := by
    funext t; ring
  rw [hrewrite, integral_add (hInt_tg.const_mul (1 / ψ)) (hInt.const_mul (y / ψ)),
    integral_const_mul, integral_const_mul]
  change (1 / ψ) * (∫ t, (t - y) * Real.exp (u * (t - y)) ∂μR) +
      (y / ψ) * (∫ t, Real.exp (u * (t - y)) ∂μR) = y
  rw [hderiv_zero, ← hψ_def]
  field_simp [hψ.ne']
  ring

private lemma tiltMeasure_slln_eventually_gt {μ : Measure ℝ} [IsProbabilityMeasure μ] {R x y u ψ : ℝ}
    (hxy : x < y) (hψ : 0 < ψ)
    (hψ_def : ψ = ∫ t, Real.exp (u * (t - y)) ∂(μ.restrict (Set.Icc (-R) R)))
    (hderiv_zero : ∫ t, (t - y) * Real.exp (u * (t - y)) ∂(μ.restrict (Set.Icc (-R) R)) = 0)
    (hInt : Integrable (fun t : ℝ => Real.exp (u * (t - y))) (μ.restrict (Set.Icc (-R) R))) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => tiltMeasure μ R y u ψ),
      ∀ᶠ n : ℕ in atTop, x < (∑ i ∈ Finset.range n, z i) / n := by
  let ν : Measure ℝ := tiltMeasure μ R y u ψ
  have hνprob : IsProbabilityMeasure ν := ⟨tiltMeasure_univ (μ := μ) hψ hψ_def hInt⟩
  have hmean : ∫ t, t ∂ν = y := tiltMeasure_mean (μ := μ) hψ hψ_def hderiv_zero hInt
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i z => z i
  have hmp : ∀ i : ℕ, MeasurePreserving (fun z : ℕ → ℝ => z i)
      (Measure.infinitePi (fun _ : ℕ => ν)) ν := fun i => measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i
  have hInt_id : Integrable (fun t : ℝ => t) ν := by
    refine Integrable.of_bound (by fun_prop : AEStronglyMeasurable (fun t : ℝ => t) ν) R ?_
    filter_upwards [tiltMeasure_ae_mem_Icc μ R y u ψ] with t ht
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ht
  have hint : Integrable (X 0) (Measure.infinitePi (fun _ : ℕ => ν)) := by
    simpa [X, Function.comp_def] using (hmp 0).integrable_comp_of_integrable hInt_id
  have hX_indep : iIndepFun X (Measure.infinitePi (fun _ : ℕ => ν)) := by
    have h := iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ (s : ℝ) => s) (by fun_prop)
    simpa [X] using h
  have hindep : Pairwise ((· ⟂ᵢ[Measure.infinitePi (fun _ : ℕ => ν)] ·) on X) :=
    fun i j hij => hX_indep.indepFun hij
  have hident : ∀ i : ℕ, IdentDistrib (X i) (X 0)
      (Measure.infinitePi (fun _ : ℕ => ν)) (Measure.infinitePi (fun _ : ℕ => ν)) := fun i =>
    ⟨(hmp i).measurable.aemeasurable, (hmp 0).measurable.aemeasurable,
      (hmp i).map_eq.trans (hmp 0).map_eq.symm⟩
  have hint_eval : ∫ z, X 0 z ∂(Measure.infinitePi (fun _ : ℕ => ν)) = y := by
    have h := integral_map (μ := Measure.infinitePi (fun _ : ℕ => ν))
      (φ := fun z : ℕ → ℝ => z 0) (hmp 0).measurable.aemeasurable
      (f := fun t : ℝ => t) aestronglyMeasurable_id
    rw [(hmp 0).map_eq] at h
    rw [hmean] at h
    simpa [X] using h.symm
  have hslln := strong_law_ae_real X hint hindep hident
  rw [hint_eval] at hslln
  filter_upwards [hslln] with z hz
  exact hz.eventually (isOpen_Ioi.mem_nhds hxy)

private lemma fixed_measure_rate_le_liminf {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ P) (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P)
    {x y R : ℝ} (hR : 0 ≤ R) (hxy : x < y)
    (hleft : 0 < (P.map (ξ 0)).restrict (Set.Icc (-R) R) (Set.Iio y))
    (hright : 0 < (P.map (ξ 0)).restrict (Set.Icc (-R) R) (Set.Ioi y)) :
    ∃ u₀ ψ : ℝ, 0 < ψ ∧ ψ = mgf (fun t : ℝ => t - y) ((P.map (ξ 0)).restrict (Set.Icc (-R) R)) u₀ ∧
      (∀ u : ℝ, ψ ≤ mgf (fun t : ℝ => t - y) ((P.map (ξ 0)).restrict (Set.Icc (-R) R)) u) ∧
      ((Real.log ψ : ℝ) : EReal) ≤
        liminf (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ sampleMean ξ n ω})) atTop := by
  let μ := P.map (ξ 0)
  let μR := μ.restrict (Set.Icc (-R) R)
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hμ : IsProbabilityMeasure μ := inferInstance
  have hInt : ∀ u : ℝ, Integrable (fun t : ℝ => Real.exp (u * (t - y))) μR := fun u =>
    integrable_exp_sub_of_restrict_Icc (μ := μ) (y := y) (R := R) (u := u)
  obtain ⟨u₀, hmin, hψ_pos, hderiv_zero⟩ := exists_minimizer_mgf_sub (μ := μR) (y := y) hleft hright hInt
  let ψ : ℝ := mgf (fun t : ℝ => t - y) μR u₀
  have hψ_def : ψ = ∫ t, Real.exp (u₀ * (t - y)) ∂μR := by simp [ψ, mgf]
  have hlog_props := tiltMeasure_log_props (μ := μ) hR hψ_pos hψ_def hderiv_zero (hInt u₀)
  let ν : Measure ℝ := tiltMeasure μ R y u₀ ψ
  have hνprob : IsProbabilityMeasure ν := ⟨tiltMeasure_univ (μ := μ) hψ_pos hψ_def (hInt u₀)⟩
  have hslln := tiltMeasure_slln_eventually_gt (μ := μ) hxy hψ_pos hψ_def hderiv_zero (hInt u₀)
  let A : ∀ n : ℕ, Set (Fin n → ℝ) := fun n => {v | x < (∑ i : Fin n, v i) / n}
  have hA_meas : ∀ n, MeasurableSet (A n) := by
    intro n
    have hcont : Measurable fun v : Fin n → ℝ => (∑ i : Fin n, v i) / (n : ℝ) := by fun_prop
    exact measurableSet_lt measurable_const hcont
  have hAν : ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => ν), ∀ᶠ n : ℕ in atTop, (fun i : Fin n => z i) ∈ A n := by
    filter_upwards [hslln] with z hz
    filter_upwards [hz] with n hn
    show x < (∑ i : Fin n, z i) / n
    simpa [Finset.sum_range] using hn
  have hμ_law : ∀ n, HasLaw (ξ n) μ P := fun n => hasLaw_map_of_identDistrib hident n
  have hg_meas : Measurable (tiltDensity R y u₀ ψ) := measurable_tiltDensity R y u₀ ψ
  have hν_eq : ν = μ.withDensity fun s => (tiltDensity R y u₀ ψ s : ℝ≥0∞) := rfl
  have hchange := neg_integral_log_le_liminf_log_measure (S := ℝ) hξ hμ_law hg_meas hν_eq
    hlog_props.1 hA_meas hAν
  have hleft_val : ((-∫ s, Real.log (tiltDensity R y u₀ ψ s) ∂ν : ℝ) : EReal) = ((Real.log ψ : ℝ) : EReal) := by
    rw [hlog_props.2, neg_neg]
  rw [hleft_val] at hchange
  have hALE : liminf (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P {ω | (fun i : Fin n => ξ i ω) ∈ A n})) atTop ≤
      liminf (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ sampleMean ξ n ω})) atTop := by
    refine liminf_le_liminf ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    refine mul_le_mul_of_nonneg_left ?_ (EReal.coe_nonneg.mpr (inv_nonneg.mpr (by positivity)))
    refine ENNReal.log_le_log (measure_mono ?_)
    intro ω hω
    have hω' : x < (∑ i : Fin n, ξ i ω) / n := by simpa [A] using hω
    show x ≤ sampleMean ξ n ω
    rw [sampleMean_eq_smul_sum_fin, smul_eq_mul]
    have hdiv : ((n : ℝ)⁻¹ * ∑ i : Fin n, ξ i ω) = (∑ i : Fin n, ξ i ω) / n := by
      rw [div_eq_mul_inv, mul_comm]
    rw [hdiv]
    exact hω'.le
  exact ⟨u₀, ψ, hψ_pos, rfl, hmin, hchange.trans hALE⟩

private lemma mgf_sub_mono_restrict {μ : Measure ℝ} [IsProbabilityMeasure μ] {y R₁ R₂ u : ℝ}
    (hR : R₁ ≤ R₂) :
    mgf (fun t : ℝ => t - y) (μ.restrict (Set.Icc (-R₁) R₁)) u ≤
      mgf (fun t : ℝ => t - y) (μ.restrict (Set.Icc (-R₂) R₂)) u := by
  have hsub : Set.Icc (-R₁) R₁ ⊆ Set.Icc (-R₂) R₂ := by
    intro t ht; constructor <;> linarith [ht.1, ht.2, hR]
  have hle : μ.restrict (Set.Icc (-R₁) R₁) ≤ μ.restrict (Set.Icc (-R₂) R₂) :=
    Measure.restrict_mono_set μ hsub
  have hInt₂ : Integrable (fun t : ℝ => Real.exp (u * (t - y))) (μ.restrict (Set.Icc (-R₂) R₂)) :=
    integrable_exp_sub_of_restrict_Icc (μ := μ) (y := y) (R := R₂) (u := u)
  simpa [mgf] using integral_mono_measure hle (Eventually.of_forall fun _ => (Real.exp_pos _).le) hInt₂

private lemma mgf_sub_zero_le_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {y R : ℝ} :
    mgf (fun t : ℝ => t - y) (μ.restrict (Set.Icc (-R) R)) 0 ≤ 1 := by
  have h : mgf (fun t : ℝ => t - y) (μ.restrict (Set.Icc (-R) R)) 0 =
      (μ.restrict (Set.Icc (-R) R)).real Set.univ := by
    simp [mgf, integral_const]
  rw [h]
  have hle : μ.restrict (Set.Icc (-R) R) Set.univ ≤ 1 := by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  calc (μ.restrict (Set.Icc (-R) R)).real Set.univ
      = (μ.restrict (Set.Icc (-R) R) Set.univ).toReal := rfl
    _ ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hle
    _ = 1 := by simp

private lemma tendsto_lintegral_restrict_Icc_add (μ : Measure ℝ) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (u y : ℝ) :
    Tendsto (fun n : ℕ => ∫⁻ t, ENNReal.ofReal (Real.exp (u * (t - y)))
      ∂(μ.restrict (Set.Icc (-(R₀ + (n : ℝ))) (R₀ + (n : ℝ))))) atTop
      (𝓝 (∫⁻ t, ENNReal.ofReal (Real.exp (u * (t - y))) ∂μ)) := by
  let f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (u * (t - y)))
  let R : ℕ → ℝ := fun n => R₀ + (n : ℝ)
  let fseq : ℕ → ℝ → ℝ≥0∞ := fun n => (Set.Icc (-(R n)) (R n)).indicator f
  have hf_meas : ∀ n, AEMeasurable (fseq n) μ := fun n =>
    ((Measurable.indicator (by fun_prop : Measurable f) measurableSet_Icc)).aemeasurable
  have h_mono : ∀ᵐ t ∂μ, Monotone fun n => fseq n t := by
    apply Eventually.of_forall
    intro t i j hij
    have hRij : R i ≤ R j := by
      dsimp [R]
      have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      linarith
    have hsub : Set.Icc (-(R i)) (R i) ⊆ Set.Icc (-(R j)) (R j) := by
      intro s hs; constructor <;> linarith [hs.1, hs.2, hRij]
    by_cases ht : t ∈ Set.Icc (-(R i)) (R i)
    · have ht' : t ∈ Set.Icc (-(R j)) (R j) := hsub ht
      simp [fseq, ht, ht']
    · by_cases ht' : t ∈ Set.Icc (-(R j)) (R j)
      · simp [fseq, ht, ht']
      · simp [fseq, ht, ht']
  have h_tendsto : ∀ᵐ t ∂μ, Tendsto (fun n => fseq n t) atTop (𝓝 (f t)) := by
    apply Eventually.of_forall
    intro t
    obtain ⟨N, hN⟩ := exists_nat_gt |t|
    have hev : ∀ᶠ n : ℕ in atTop, t ∈ Set.Icc (-(R n)) (R n) := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hRn : |t| ≤ R n := by dsimp [R]; linarith
      exact abs_le.mp hRn
    exact (tendsto_const_nhds (x := f t)).congr' (hev.mono fun n hn => by simp [fseq, hn])
  have hconv := lintegral_tendsto_of_tendsto_of_monotone hf_meas h_mono h_tendsto
  have h_congr : ∀ n : ℕ, (∫⁻ t, fseq n t ∂μ) =
      ∫⁻ t, f t ∂(μ.restrict (Set.Icc (-(R n)) (R n))) := by
    intro n
    rw [show (fun t : ℝ => fseq n t) = (Set.Icc (-(R n)) (R n)).indicator f from rfl,
      lintegral_indicator measurableSet_Icc f]
  simpa [h_congr, f, R] using hconv

private lemma neg_cumulantTransform_le_of_truncation_bounds
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {R₀ : ℝ} {L : EReal} (y : ℝ)
    (hR₀ : 0 ≤ R₀)
    (hleft0 : 0 < (μ.restrict (Set.Icc (-R₀) R₀)) (Set.Iio y))
    (hright0 : 0 < (μ.restrict (Set.Icc (-R₀) R₀)) (Set.Ioi y))
    (hbound : ∀ R : ℝ, R₀ ≤ R →
      ∃ u₀ ψ : ℝ, 0 < ψ ∧ ψ = mgf (fun t : ℝ => t - y) (μ.restrict (Set.Icc (-R) R)) u₀ ∧
        (∀ u : ℝ, ψ ≤ mgf (fun t : ℝ => t - y) (μ.restrict (Set.Icc (-R) R)) u) ∧
        ((Real.log ψ : ℝ) : EReal) ≤ L) :
    -cumulantTransform μ y ≤ L := by
  let R : ℕ → ℝ := fun n => R₀ + (n : ℝ)
  let μ0 : Measure ℝ := μ.restrict (Set.Icc (-R₀) R₀)
  have hEx : ∀ n : ℕ, ∃ u₀ ψ : ℝ, 0 < ψ ∧
      ψ = mgf (fun t : ℝ => t - y) (μ.restrict (Set.Icc (-(R n)) (R n))) u₀ ∧
      (∀ u : ℝ, ψ ≤ mgf (fun t : ℝ => t - y) (μ.restrict (Set.Icc (-(R n)) (R n))) u) ∧
      ((Real.log ψ : ℝ) : EReal) ≤ L := fun n =>
    hbound (R n) (by
      dsimp [R]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith)
  choose u ψ hu using hEx
  have hψpos : ∀ n, 0 < ψ n := fun n => (hu n).1
  have hψdef : ∀ n, ψ n = mgf (fun t : ℝ => t - y) (μ.restrict (Set.Icc (-(R n)) (R n))) (u n) :=
    fun n => (hu n).2.1
  have hmin : ∀ n u', ψ n ≤ mgf (fun t : ℝ => t - y) (μ.restrict (Set.Icc (-(R n)) (R n))) u' :=
    fun n => (hu n).2.2.1
  have hlog_le : ∀ n, ((Real.log (ψ n) : ℝ) : EReal) ≤ L := fun n => (hu n).2.2.2
  have hInt0 : ∀ v : ℝ, Integrable (fun t : ℝ => Real.exp (v * (t - y))) μ0 := fun v =>
    integrable_exp_sub_of_restrict_Icc (μ := μ) (y := y) (R := R₀) (u := v)
  have htop0 : Tendsto (mgf (fun t : ℝ => t - y) μ0) atTop atTop :=
    tendsto_mgf_sub_atTop_of_pos_measure_Ioi (μ := μ0) (y := y) hright0 hInt0
  have hbot0 : Tendsto (mgf (fun t : ℝ => t - y) μ0) atBot atTop :=
    tendsto_mgf_sub_atBot_of_pos_measure_Iio (μ := μ0) (y := y) hleft0 hInt0
  obtain ⟨A, hA⟩ := eventually_atTop.1 (htop0.eventually_ge_atTop (2 : ℝ))
  obtain ⟨B, hB⟩ := eventually_atBot.1 (hbot0.eventually_ge_atTop (2 : ℝ))
  let M : ℝ := max |A| |B|
  have hu_bound : ∀ n, |u n| ≤ M := by
    intro n
    by_contra hgt
    have hgt' : M < |u n| := lt_of_not_ge hgt
    have hle1 : mgf (fun t : ℝ => t - y) μ0 (u n) ≤ 1 := by
      calc mgf (fun t : ℝ => t - y) μ0 (u n)
          ≤ mgf (fun t : ℝ => t - y) (μ.restrict (Set.Icc (-(R n)) (R n))) (u n) :=
              mgf_sub_mono_restrict (hR := by
                dsimp [R]
                have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
                linarith)
        _ = ψ n := (hψdef n).symm
        _ ≤ mgf (fun t : ℝ => t - y) (μ.restrict (Set.Icc (-(R n)) (R n))) 0 := hmin n 0
        _ ≤ 1 := mgf_sub_zero_le_one
    have hge2 : 2 ≤ mgf (fun t : ℝ => t - y) μ0 (u n) := by
      rcases lt_abs.mp hgt' with hpos | hneg
      · refine hA (u n) ?_
        have h1 : A ≤ M := le_trans (le_abs_self A) (le_max_left _ _)
        linarith
      · refine hB (u n) ?_
        have h1 : -M ≤ B := by
          have h2 : -B ≤ |B| := neg_le_abs B
          have h3 : |B| ≤ M := le_max_right _ _
          dsimp [M] at h3 ⊢
          linarith
        linarith
    linarith
  obtain ⟨u_star, -, φ, hφ_strict, hφ_tendsto⟩ :=
    tendsto_subseq_of_bounded (s := Set.Icc (-M) M) (Metric.isBounded_Icc (-M) M)
      (fun n => abs_le.mp (hu_bound n))
  have hφ_atTop : Tendsto φ atTop atTop := hφ_strict.tendsto_atTop
  have hlog_limit_m : ∀ m : ℕ, ((Real.log (mgf (fun t : ℝ => t - y)
      (μ.restrict (Set.Icc (-(R m)) (R m))) u_star) : ℝ) : EReal) ≤
      liminf (fun k : ℕ => ((Real.log (ψ (φ k)) : ℝ) : EReal)) atTop := by
    intro m
    let μm : Measure ℝ := μ.restrict (Set.Icc (-(R m)) (R m))
    let Lm : ℝ := Real.log (mgf (fun t : ℝ => t - y) μm u_star)
    have hIntm : ∀ v : ℝ, Integrable (fun t : ℝ => Real.exp (v * (t - y))) μm := fun v =>
      integrable_exp_sub_of_restrict_Icc (μ := μ) (y := y) (R := R m) (u := v)
    have hsub : Set.Icc (-R₀) R₀ ⊆ Set.Icc (-(R m)) (R m) := by
      intro t ht
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      constructor <;> dsimp [R] at * <;> linarith [ht.1, ht.2, hm0]
    have hμm_pos : 0 < μm Set.univ := by
      have hmono : μ0 (Set.Ioi y) ≤ μm (Set.Ioi y) :=
        Measure.restrict_mono_set μ hsub (Set.Ioi y)
      exact lt_of_lt_of_le (lt_of_lt_of_le hright0 hmono) (measure_mono (Set.subset_univ _))
    have hpos_any : ∀ v : ℝ, 0 < mgf (fun t : ℝ => t - y) μm v := by
      intro v
      have hsupp_eq : Function.support (fun t : ℝ => Real.exp (v * (t - y))) = Set.univ := by
        ext t; simp [Function.mem_support]
      have hsupp : 0 < μm (Function.support fun t : ℝ => Real.exp (v * (t - y))) := by
        rw [hsupp_eq]; exact hμm_pos
      rw [show mgf (fun t : ℝ => t - y) μm v = ∫ t, Real.exp (v * (t - y)) ∂μm from rfl]
      rw [integral_pos_iff_support_of_nonneg (fun t : ℝ => (Real.exp_pos _).le) (hIntm v)]
      exact hsupp
    have hcont_mgf : Continuous (mgf (fun t : ℝ => t - y) μm) := continuous_mgf hIntm
    have hlim_g : Tendsto (fun k : ℕ => mgf (fun t : ℝ => t - y) μm (u (φ k))) atTop
        (𝓝 (mgf (fun t : ℝ => t - y) μm u_star)) :=
      hcont_mgf.continuousAt.tendsto.comp hφ_tendsto
    have hlim_log_g : Tendsto (fun k : ℕ => Real.log (mgf (fun t : ℝ => t - y) μm (u (φ k)))) atTop
        (𝓝 Lm) :=
      (Real.continuousAt_log (hpos_any u_star).ne').tendsto.comp hlim_g
    have hle_event : ∀ᶠ k : ℕ in atTop,
        mgf (fun t : ℝ => t - y) μm (u (φ k)) ≤ ψ (φ k) := by
      filter_upwards [hφ_atTop.eventually_ge_atTop m] with k hk
      have hRle : R m ≤ R (φ k) := by
        dsimp [R]
        have : (m : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk
        linarith
      calc mgf (fun t : ℝ => t - y) μm (u (φ k))
          ≤ mgf (fun t : ℝ => t - y) (μ.restrict (Set.Icc (-(R (φ k))) (R (φ k)))) (u (φ k)) :=
            mgf_sub_mono_restrict (hR := hRle)
        _ = ψ (φ k) := (hψdef (φ k)).symm
    have hle_log_event : ∀ᶠ k : ℕ in atTop,
        Real.log (mgf (fun t : ℝ => t - y) μm (u (φ k))) ≤ Real.log (ψ (φ k)) := by
      filter_upwards [hle_event] with k hk
      exact Real.log_le_log (hpos_any (u (φ k))) hk
    refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    obtain ⟨r₀, hr_lt, hr₀_lt⟩ := EReal.lt_iff_exists_real_btwn.1 hr
    have hr₀_Lm : r₀ < Lm := EReal.coe_lt_coe_iff.mp hr₀_lt
    have hev_gt : ∀ᶠ k : ℕ in atTop,
        r₀ < Real.log (mgf (fun t : ℝ => t - y) μm (u (φ k))) :=
      hlim_log_g.eventually (isOpen_Ioi.mem_nhds hr₀_Lm)
    have hev : ∀ᶠ k : ℕ in atTop, (r₀ : EReal) ≤ ((Real.log (ψ (φ k)) : ℝ) : EReal) := by
      filter_upwards [hev_gt, hle_log_event] with k hkg hkle
      have h1 : r₀ < Real.log (ψ (φ k)) := lt_of_lt_of_le hkg hkle
      exact_mod_cast h1.le
    exact hr_lt.le.trans (le_liminf_of_le (by isBoundedDefault) hev)
  have hlim_log_phi : Tendsto (fun m : ℕ => ((Real.log (mgf (fun t : ℝ => t - y)
      (μ.restrict (Set.Icc (-(R m)) (R m))) u_star) : ℝ) : EReal)) atTop
      (𝓝 (ENNReal.log (∫⁻ t, ENNReal.ofReal (Real.exp (u_star * (t - y))) ∂μ))) := by
    have hbase := tendsto_lintegral_restrict_Icc_add μ hR₀ u_star y
    have hlog := (ENNReal.continuous_log).tendsto _ |>.comp hbase
    refine hlog.congr' ?_
    filter_upwards with m
    have hIntm := integrable_exp_sub_of_restrict_Icc (μ := μ) (y := y) (R := R m) (u := u_star)
    have hEq : (∫⁻ t, ENNReal.ofReal (Real.exp (u_star * (t - y)))
        ∂(μ.restrict (Set.Icc (-(R m)) (R m)))) =
        ENNReal.ofReal (mgf (fun t : ℝ => t - y) (μ.restrict (Set.Icc (-(R m)) (R m))) u_star) := by
      rw [mgf]
      exact (ofReal_integral_eq_lintegral_ofReal hIntm (Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
    change ENNReal.log (∫⁻ t, ENNReal.ofReal (Real.exp (u_star * (t - y)))
        ∂(μ.restrict (Set.Icc (-(R m)) (R m)))) =
      ((Real.log (mgf (fun t : ℝ => t - y) (μ.restrict (Set.Icc (-(R m)) (R m))) u_star) : ℝ) : EReal)
    rw [hEq]
    have hsub : Set.Icc (-R₀) R₀ ⊆ Set.Icc (-(R m)) (R m) := by
      intro t ht
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      constructor <;> dsimp [R] at * <;> linarith [ht.1, ht.2, hm0]
    have hμm_pos : 0 < (μ.restrict (Set.Icc (-(R m)) (R m))) Set.univ := by
      have hmono : μ0 (Set.Ioi y) ≤ (μ.restrict (Set.Icc (-(R m)) (R m))) (Set.Ioi y) :=
        Measure.restrict_mono_set μ hsub (Set.Ioi y)
      exact lt_of_lt_of_le (lt_of_lt_of_le hright0 hmono) (measure_mono (Set.subset_univ _))
    have hpos : 0 < mgf (fun t : ℝ => t - y) (μ.restrict (Set.Icc (-(R m)) (R m))) u_star := by
      have hsupp_eq : Function.support (fun t : ℝ => Real.exp (u_star * (t - y))) = Set.univ := by
        ext t; simp [Function.mem_support]
      rw [show mgf (fun t : ℝ => t - y) (μ.restrict (Set.Icc (-(R m)) (R m))) u_star =
        ∫ t, Real.exp (u_star * (t - y)) ∂(μ.restrict (Set.Icc (-(R m)) (R m))) from rfl]
      rw [integral_pos_iff_support_of_nonneg (fun t : ℝ => (Real.exp_pos _).le) hIntm]
      rw [hsupp_eq]; exact hμm_pos
    rw [ENNReal.log_ofReal_of_pos hpos]
  have hliminf_bound : ENNReal.log (∫⁻ t, ENNReal.ofReal (Real.exp (u_star * (t - y))) ∂μ) ≤
      liminf (fun k : ℕ => ((Real.log (ψ (φ k)) : ℝ) : EReal)) atTop :=
    le_of_tendsto hlim_log_phi (Eventually.of_forall hlog_limit_m)
  have hlinf_to_L : liminf (fun k : ℕ => ((Real.log (ψ (φ k)) : ℝ) : EReal)) atTop ≤ L := by
    have hsup : limsup (fun k : ℕ => ((Real.log (ψ (φ k)) : ℝ) : EReal)) atTop ≤ L :=
      limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun k => hlog_le (φ k))
    exact (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans hsup
  rw [neg_cumulantTransform_eq_iInf_log_lintegral_exp]
  calc (⨅ v : ℝ, ENNReal.log (∫⁻ t, ENNReal.ofReal (Real.exp (v * (t - y))) ∂μ))
      ≤ ENNReal.log (∫⁻ t, ENNReal.ofReal (Real.exp (u_star * (t - y))) ∂μ) := iInf_le _ u_star
    _ ≤ liminf (fun k : ℕ => ((Real.log (ψ (φ k)) : ℝ) : EReal)) atTop := hliminf_bound
    _ ≤ L := hlinf_to_L

private lemma le_liminf_rate_of_pos_right_mass {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ P) (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) {x : ℝ}
    (hx : (Integrable (ξ 0) P ∧ ∫ ω, ξ 0 ω ∂P ≤ x) ∨
      (∫⁻ ω, ENNReal.ofReal (ξ 0 ω) ∂P < ⊤ ∧ ∫⁻ ω, ENNReal.ofReal (-ξ 0 ω) ∂P = ⊤))
    (hright : 0 < (P.map (ξ 0)) (Set.Ioi x)) :
    -cumulantTransform (P.map (ξ 0)) x ≤
      liminf (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ sampleMean ξ n ω})) atTop := by
  let μ := P.map (ξ 0)
  let L : EReal := liminf (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) *
    ENNReal.log (P {ω | x ≤ sampleMean ξ n ω})) atTop
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hμ : IsProbabilityMeasure μ := inferInstance
  have hleft_x : 0 < μ (Set.Iio x) :=
    measure_Iio_pos_of_mean_le (hident 0).aemeasurable_fst hx hright
  obtain ⟨δ, hδ, hright_δ⟩ := exists_pos_measure_Ioi_add hright
  let y₀ : ℝ := x + δ
  have hxy₀ : x < y₀ := by dsimp [y₀]; linarith
  have hright_y₀ : 0 < μ (Set.Ioi y₀) := by simpa [y₀] using hright_δ
  have hy_le : ∀ y : ℝ, x < y → y < y₀ → -cumulantTransform μ y ≤ L := by
    intro y hxy hyy₀
    have hleft_y : 0 < μ (Set.Iio y) :=
      lt_of_lt_of_le hleft_x (measure_mono (fun t ht => lt_trans ht hxy))
    have hright_y : 0 < μ (Set.Ioi y) :=
      lt_of_lt_of_le hright_y₀ (measure_mono (fun t ht => lt_trans hyy₀ ht))
    obtain ⟨R₀, hR₀_pos, hleft0, hright0⟩ := exists_pos_measure_restrict_Icc_both (μ := μ) hleft_y hright_y
    have hR₀ : 0 ≤ R₀ := hR₀_pos.le
    have hbound : ∀ R : ℝ, R₀ ≤ R →
        ∃ u₀ ψ : ℝ, 0 < ψ ∧ ψ = mgf (fun t : ℝ => t - y) (μ.restrict (Set.Icc (-R) R)) u₀ ∧
          (∀ u : ℝ, ψ ≤ mgf (fun t : ℝ => t - y) (μ.restrict (Set.Icc (-R) R)) u) ∧
          ((Real.log ψ : ℝ) : EReal) ≤ L := by
      intro R hR
      have hsub : Set.Icc (-R₀) R₀ ⊆ Set.Icc (-R) R := by
        intro t ht; constructor <;> linarith [ht.1, ht.2, hR]
      have hleftR : 0 < (μ.restrict (Set.Icc (-R) R)) (Set.Iio y) :=
        lt_of_lt_of_le hleft0 (Measure.restrict_mono_set μ hsub (Set.Iio y))
      have hrightR : 0 < (μ.restrict (Set.Icc (-R) R)) (Set.Ioi y) :=
        lt_of_lt_of_le hright0 (Measure.restrict_mono_set μ hsub (Set.Ioi y))
      exact fixed_measure_rate_le_liminf hξ hident (le_trans hR₀ hR) hxy hleftR hrightR
    exact neg_cumulantTransform_le_of_truncation_bounds (μ := μ) (R₀ := R₀) (L := L) y hR₀
      hleft0 hright0 hbound
  let y₁ : ℝ := (x + y₀) / 2
  have hxy1 : x < y₁ := by dsimp [y₁]; linarith
  have hy1y0 : y₁ < y₀ := by dsimp [y₁]; linarith
  have hleft_y1 : 0 < μ (Set.Iio y₁) :=
    lt_of_lt_of_le hleft_x (measure_mono (fun t ht => lt_trans ht hxy1))
  have hright_y1 : 0 < μ (Set.Ioi y₁) :=
    lt_of_lt_of_le hright_y₀ (measure_mono (fun t ht => lt_trans hy1y0 ht))
  have hfin_x : cumulantTransform μ x < ⊤ :=
    cumulantTransform_lt_top_of_pos_measure_Iio_Ioi hleft_x hright
  have hfin_y1 : cumulantTransform μ y₁ < ⊤ :=
    cumulantTransform_lt_top_of_pos_measure_Iio_Ioi hleft_y1 hright_y1
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  obtain ⟨r₀, hr_lt, hr₀_lt⟩ := EReal.lt_iff_exists_real_btwn.1 hr
  let α : ℝ := (-cumulantTransform μ x).toReal
  have hneg_ne_top : -cumulantTransform μ x ≠ ⊤ := by
    intro h
    have hbot : cumulantTransform μ x = ⊥ := by
      have := congrArg Neg.neg h
      simpa using this
    have hnonneg := cumulantTransform_nonneg μ x
    rw [hbot] at hnonneg
    exact not_le_of_gt EReal.bot_lt_zero hnonneg
  have hneg_ne_bot : -cumulantTransform μ x ≠ ⊥ := by
    intro h
    have htop : cumulantTransform μ x = ⊤ := by
      have := congrArg Neg.neg h
      simpa using this
    exact ne_of_lt hfin_x htop
  have hneg_x_eq : -cumulantTransform μ x = ((α : ℝ) : EReal) :=
    (EReal.coe_toReal hneg_ne_top hneg_ne_bot).symm
  have hΛx_eq : cumulantTransform μ x = ((-α : ℝ) : EReal) := by
    have := congrArg (fun z : EReal => -z) hneg_x_eq
    simpa using this
  have hr₀_lt_α : r₀ < α := by
    have h : (r₀ : EReal) < (α : EReal) := by rwa [hneg_x_eq] at hr₀_lt
    exact EReal.coe_lt_coe_iff.mp h
  let ε : ℝ := α - r₀
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨y, hxy, hyy1, hconv⟩ :=
    exists_cumulantTransform_le_add (μ := μ) hxy1 hfin_x hfin_y1 hε
  have hconv' : cumulantTransform μ y ≤ ((-r₀ : ℝ) : EReal) := by
    calc cumulantTransform μ y ≤ cumulantTransform μ x + (ε : EReal) := hconv
      _ = ((-α : ℝ) : EReal) + ((α - r₀ : ℝ) : EReal) := by rw [hΛx_eq]
      _ = ((-r₀ : ℝ) : EReal) := by
          rw [← EReal.coe_add]
          congr 1
          ring
  have hr₀_le_neg : (r₀ : EReal) ≤ -cumulantTransform μ y := by
    have h := EReal.neg_le_neg_iff.2 hconv'
    simpa using h
  have hle_L : -cumulantTransform μ y ≤ L := hy_le y hxy (lt_trans hyy1 hy1y0)
  exact hr_lt.le.trans (hr₀_le_neg.trans hle_L)

section TendstoLogMeasureLeSampleMean

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → ℝ}

/-- [kallenberg2021], Theorem 24.3 (Cramér, Chernoff): for independent, identically distributed real
variables whose mean exists in `[-∞, ∞)`, `n⁻¹ log P {(ξ 0 + ⋯ + ξ (n - 1)) / n ≥ x} → -Λ*(x)` for
every real `x ≥ m`. -/
theorem tendsto_log_measure_le_sampleMean (hξ : iIndepFun ξ P) (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) {x : ℝ}
    (hx : (Integrable (ξ 0) P ∧ ∫ ω, ξ 0 ω ∂P ≤ x) ∨
      (∫⁻ ω, ENNReal.ofReal (ξ 0 ω) ∂P < ⊤ ∧ ∫⁻ ω, ENNReal.ofReal (-ξ 0 ω) ∂P = ⊤)) :
    Tendsto (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ sampleMean ξ n ω})) atTop
      (𝓝 (-cumulantTransform (P.map (ξ 0)) x)) := by
  have hsup := limsup_rate_le_neg_cumulantTransform hξ hident hx
  have hinf : -cumulantTransform (P.map (ξ 0)) x ≤
      liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ sampleMean ξ n ω})) atTop := by
    by_cases hright : (P.map (ξ 0)) (Set.Ioi x) = 0
    · exact le_liminf_rate_of_no_right_mass hξ hident hright
    · have hpos : 0 < (P.map (ξ 0)) (Set.Ioi x) := lt_of_le_of_ne zero_le (Ne.symm hright)
      exact le_liminf_rate_of_pos_right_mass hξ hident hx hpos
  exact tendsto_of_le_liminf_of_limsup_le hinf hsup (by isBoundedDefault) (by isBoundedDefault)

end TendstoLogMeasureLeSampleMean

end Kallenberg.Internal.LargeDeviations
