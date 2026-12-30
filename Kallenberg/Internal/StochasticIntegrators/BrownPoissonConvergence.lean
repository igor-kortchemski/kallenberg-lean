/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticIntegrators.IntegratorGronwall
public import Kallenberg.Internal.StochasticIntegrators.IntegratorLaplaceEquation
public import Kallenberg.Internal.StochasticIntegrators.IntegratorPoissonCompensator
public import Kallenberg.VagueConvergence.RandomMeasureConvergence

/-! # Brown's theorem: convergence of point processes to a Poisson process

If the compensators of simple point processes `ξ_n` converge in probability to the Lebesgue measure
on each interval `[0, t]`, then `ξ_n` converges in law to a unit rate Poisson process. For a simple
function `f`, the Laplace transforms `U_n(t) = E exp(-∫_{(0,t]} f dξ_n)` satisfy up to a small error
the integral equation of the Laplace transform of the Poisson process, and a Gronwall comparison
gives their convergence. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticIntegrators

/-- [kallenberg2021], Corollary 15.19 (Brown): Brown's theorem, convergence to a Poisson process. -/
theorem tendstoInLawVague_isPoissonProcess_of_tendsto_compensator
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {𝓕 : ∀ n, Filtration ℝ≥0 (m n)} {ξ ξh : ∀ n, Ω n → Measure ℝ≥0}
    (hξ : ∀ n, IsTimeCompensator (𝓕 n) (P n) (ξ n) (ξh n))
    (hsimple : ∀ n, ∀ᵐ ω ∂P n, (ξ n ω).IsSimplePointMeasure)
    {ζ : Ω' → Measure ℝ≥0} (hζ : IsPoissonProcess ζ lebesgueNNReal P')
    (h : ∀ t : ℝ≥0, 0 < t → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P n {ω | ε ≤ |massProcess (ξh n) t ω - t|}) atTop (𝓝 0)) :
    TendstoInLawVague ξ atTop ζ P P' := by
  have hP' : IsProbabilityMeasure P' := Kallenberg.Internal.PointProcesses.isProbabilityMeasure_of_isPoissonProcess hζ
  have hbfLeb : lebesgueNNReal.IsBoundedlyFinite :=
    Kallenberg.Internal.LevyProcesses.isBoundedlyFinite_lebesgueNNReal
  have hξrm : ∀ n, IsRandomMeasure (ξ n) (P n) := fun n =>
    ⟨(hξ n).source.measurable, ae_of_all _ (hξ n).source.isBoundedlyFinite⟩
  have htfae := Kallenberg.tendstoInLawVague_tfae (S := ℝ≥0) hξrm
    (isPointProcess_of_isPoissonProcess hζ).toIsRandomMeasure isSetSemiring_intervalSets
    isTopologicallyDissecting_intervalSets (intervalSets_subset_boundedContinuitySets hζ)
  refine (htfae.out 5 1).mp ?_
  intro f hf _
  obtain ⟨T, hT⟩ := exists_forall_lt_eq_zero_of_isSimpleOver_intervalSets hf
  obtain ⟨D, γ, hD, hdecomp⟩ := exists_oneSubExpNeg_eq_sum_indicator hf
  have hfmeas := measurable_of_isSimpleOver_intervalSets hf
  -- A version of the limit on the completed space, whose compensator is the Lebesgue measure.
  obtain ⟨𝓕c, ξ', hPc, hcomp, hsimple', hξ'⟩ :=
    exists_isTimeCompensator_lebesgueNNReal_of_isPoissonProcess hζ
  have hLζ : (laplaceIoc P'.completion ξ' f T).toReal =
      ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ζ ω) ∂P' := by
    rw [toReal_laplaceIoc_eq_integral hcomp.source.measurable hfmeas hT (ae_of_all _ hcomp.source.measure_zero)]
    refine (integral_congr_ae (hξ'.mono fun ω hω => ?_)).trans
      (Kallenberg.Internal.BrownianCalculus.integral_completion_eq_of_aemeasurable
        (Kallenberg.Internal.PointProcesses.measurable_expNeg.comp
          ((Measure.measurable_lintegral hfmeas.coe_nnreal_ennreal).comp hζ.measurable)).aemeasurable)
    simp only [hω]
  -- The probability that the compensator of `(0, T]` exceeds `T + 1` tends to zero.
  have hprob_K : Tendsto (fun n => P n {ω | (T : ℝ) + 1 < massProcess (ξh n) T ω}) atTop (𝓝 0) := by
    rcases eq_or_ne T 0 with rfl | hT0
    · refine tendsto_const_nhds.congr fun n => ?_
      simp [(hξ n).isCompensator.isIncreasingProcess.zero, (zero_le_one' ℝ).not_gt]
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h T (pos_iff_ne_zero.mpr hT0) 1 zero_lt_one) (fun n => zero_le) fun n => measure_mono fun ω hω => ?_
      have hω' : (T : ℝ) + 1 < massProcess (ξh n) T ω := hω
      exact le_trans (by linarith) (le_abs_self (massProcess (ξh n) T ω - T))
  have hg : Measurable fun s : ℝ≥0 => (ENNReal.oneSubExpNeg (f s : ℝ≥0∞)).toReal :=
    (Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg.comp hfmeas.coe_nnreal_ennreal).ennreal_toReal
  have h01 {x : ℝ≥0∞} (hx : x ≤ 1) : x.toReal ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hx⟩
  refine Metric.tendsto_atTop.mpr fun η hη => ?_
  have hexp : 0 < Real.exp (T : ℝ) := Real.exp_pos _
  let C : ℝ := 4 * ((D.card : ℝ) + 1) * Real.exp (T : ℝ)
  have hC : 0 < C := by positivity
  let ε : ℝ := min 1 (η / C)
  have hε : 0 < ε := lt_min one_pos (div_pos hη hC)
  have hsmall : D.card * (2 * ε) * Real.exp (T : ℝ) < η := by
    have h1 : ε * C ≤ η := (le_div_iff₀ hC).1 (min_le_right _ _)
    have h2 : 0 < ε * Real.exp (T : ℝ) := mul_pos hε hexp
    simp only [C] at h1
    linarith
  obtain ⟨G, hG, hGmeas, hGprob⟩ := exists_measurableSet_forall_abs_sub_le
    (A := fun n s ω => massProcess (ξh n) s ω)
    (fun n r => ((hξ n).isCompensator.isIncreasingProcess.adapted r).mono ((𝓕 n).le r) le_rfl)
    (fun n ω => (hξ n).isCompensator.isIncreasingProcess.zero ω)
    (fun n ω => (hξ n).isCompensator.isIncreasingProcess.mono ω) h T hε
  -- The error in the integral equation for `ξ n` tends to `2 ε` times the number of terms of `1 - e^{-f}`.
  have herr : Tendsto (fun n => (D.card * ENNReal.ofReal (2 * ε) + ENNReal.ofReal ((T : ℝ) + 1 + T) * P n (G n)ᶜ +
      P n {ω | (T : ℝ) + 1 < massProcess (ξh n) T ω}).toReal * Real.exp (T : ℝ)) atTop
      (𝓝 (D.card * (2 * ε) * Real.exp (T : ℝ))) := by
    have h1 := ((ENNReal.Tendsto.const_mul hGprob (Or.inr (ENNReal.ofReal_ne_top (r := (T : ℝ) + 1 + T)))).const_add
      (D.card * ENNReal.ofReal (2 * ε))).add hprob_K
    simp only [mul_zero, add_zero] at h1
    have h2 := (ENNReal.tendsto_toReal
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top D.card) ENNReal.ofReal_ne_top)).comp h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h2
    exact h2.mul_const _
  obtain ⟨N, hN⟩ := eventually_atTop.1 (herr.eventually_lt_const hsmall)
  refine ⟨N, fun n hn => lt_of_le_of_lt ?_ (hN n hn)⟩
  rw [Real.dist_eq, ← hLζ, ← toReal_laplaceIoc_eq_integral (hξ n).source.measurable hfmeas hT
    (ae_of_all _ (hξ n).source.measure_zero)]
  exact abs_sub_le_mul_exp_of_integral_equation hg
    (measurable_laplaceIoc (hξ n).source.measurable (hξ n).source.isBoundedlyFinite hf).ennreal_toReal
    (measurable_laplaceIoc hcomp.source.measurable hcomp.source.isBoundedlyFinite hf).ennreal_toReal
    (fun s => h01 (Kallenberg.Internal.PointProcesses.oneSubExpNeg_le_one _)) (fun s => h01 (laplaceIoc_le_one s))
    (fun s => h01 (laplaceIoc_le_one s)) ENNReal.toReal_nonneg
    (fun t ht => laplaceIoc_equation_bounds (hξ n) (hsimple n) hf hD hdecomp hε.le
      (by linarith [min_le_left 1 (η / C)]) (hGmeas n) (hG n) ht)
    fun t _ => laplaceIoc_equation_of_lebesgue_compensator hcomp (ae_of_all _ hsimple') hf t

end Kallenberg.Internal.StochasticIntegrators
