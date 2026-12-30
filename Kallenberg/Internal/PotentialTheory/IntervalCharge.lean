/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.UniformSphereExit
-- `import all` for the private `iSup_timeToENNReal_min_nat`, `integral_norm_sq_sub_min_domainExitTime_ball`, `timeToENNReal_mono`
import all Kallenberg.Internal.PotentialTheory.UniformSphereExit
import Kallenberg.Internal.PotentialTheory.IntervalHit
import Kallenberg.Internal.PotentialTheory.ChargeIdentity
import Kallenberg.Internal.PotentialTheory.EquilibriumLaw
import Kallenberg.Internal.PotentialTheory.GreenSymmetry
import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.PotentialTheory.PotentialBallExit
import Kallenberg.Internal.Feller.CharacteristicOperatorFormula
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! # Auxiliary results: Unit mass from expected occupation

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.EquilibriumMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

local notation "E1" => EuclideanSpace ℝ (Fin 1)

namespace IntervalCharge

/-- A ball in dimension one has volume twice its radius. -/
private lemma volume_ball_dim_one (x : E1) (r : ℝ) :
    volume (Metric.ball x r) = ENNReal.ofReal (2 * r) := by
  rw [InnerProductSpace.volume_ball_of_dim_odd (k := 0) (by simp)]
  norm_num
  rw [mul_comm]

/-- The integral of `ENNReal.ofReal (max (1 - ‖x‖) 0)` over `ℝ¹` is `1`. -/
private lemma lintegral_ofReal_max_sub_norm :
    ∫⁻ x : E1, ENNReal.ofReal (max (1 - ‖x‖) 0) ∂volume = 1 := by
  have hf_cont : Continuous fun x : E1 => max (1 - ‖x‖) 0 :=
    (continuous_const.sub continuous_norm).max continuous_const
  have hnn : 0 ≤ᵐ[volume] fun x : E1 => max (1 - ‖x‖) 0 :=
    Eventually.of_forall fun x => le_max_right _ _
  have hmble : AEMeasurable (fun x : E1 => max (1 - ‖x‖) 0) volume := hf_cont.aemeasurable
  rw [lintegral_eq_lintegral_meas_lt volume hnn hmble]
  have hmeas_set : ∀ t ∈ Set.Ioi (0:ℝ),
      volume {a : E1 | t < max (1 - ‖a‖) 0} =
        if t < 1 then ENNReal.ofReal (2 * (1 - t)) else 0 := by
    intro t ht
    by_cases h1 : t < 1
    · rw [ite_eq_left h1]
      have hset : {a : E1 | t < max (1 - ‖a‖) 0} = Metric.ball (0:E1) (1 - t) := by
        ext a
        simp only [Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq]
        constructor
        · intro h
          have h' : t < 1 - ‖a‖ := by
            rcases lt_max_iff.mp h with h' | h''
            · exact h'
            · linarith [Set.mem_Ioi.mp ht, h'']
          linarith
        · intro h
          exact lt_max_of_lt_left (by linarith)
      rw [hset, volume_ball_dim_one]
    · rw [ite_eq_right h1]
      have hset : {a : E1 | t < max (1 - ‖a‖) 0} = ∅ := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have hmax : max (1 - ‖a‖) 0 ≤ 1 := max_le (by linarith [norm_nonneg a]) (by norm_num)
        exact hmax.trans (le_of_not_gt h1)
      rw [hset, measure_empty]
  have hcong : ∫⁻ t in Set.Ioi (0:ℝ), volume {a : E1 | t < max (1 - ‖a‖) 0}
      = ∫⁻ t in Set.Ioi (0:ℝ), (if t < 1 then ENNReal.ofReal (2 * (1 - t)) else 0) := by
    exact setLIntegral_congr_fun measurableSet_Ioi hmeas_set
  rw [hcong]
  have hper : (fun t : ℝ => (if t < 1 then ENNReal.ofReal (2 * (1 - t)) else 0))
      = (Set.Iio (1:ℝ)).indicator (fun t : ℝ => ENNReal.ofReal (2 * (1 - t))) := by
    funext t
    by_cases h1 : t < 1 <;> simp [h1]
  rw [hper]
  rw [lintegral_indicator measurableSet_Iio]
  have hIoo : ∫⁻ t in Set.Iio (1:ℝ), ENNReal.ofReal (2 * (1 - t)) ∂(volume.restrict (Set.Ioi (0:ℝ))) = ∫⁻ t in Set.Ioo (0:ℝ) 1, ENNReal.ofReal (2 * (1 - t)) := by
    rw [Measure.restrict_restrict measurableSet_Iio]
    have hseteq : Set.Iio (1:ℝ) ∩ Set.Ioi (0:ℝ) = Set.Ioo (0:ℝ) 1 := by
      ext t
      simp [Set.Ioo, and_comm]
    rw [hseteq]
  rw [hIoo]
  have hnn2 : 0 ≤ᵐ[volume.restrict (Set.Ioo (0:ℝ) 1)] (fun t : ℝ => 2 * (1 - t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (by norm_num) (by linarith [ht.2])
  have hint_ii : IntervalIntegrable (fun t : ℝ => 2 * (1 - t)) volume 0 1 :=
    (show Continuous fun t : ℝ => 2 * (1 - t) by fun_prop).intervalIntegrable 0 1
  have hint2 : IntegrableOn (fun t : ℝ => 2 * (1 - t)) (Set.Ioo (0:ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hint_ii
  rw [← ofReal_integral_eq_lintegral_ofReal hint2 hnn2, ← ENNReal.ofReal_one]
  congr 1
  have hIoc : ∫ t in Set.Ioo (0:ℝ) 1, (2 * (1 - t)) = ∫ t in Set.Ioc (0:ℝ) 1, (2 * (1 - t)) := by
    exact (integral_Ioc_eq_integral_Ioo).symm
  rw [hIoc]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have h1int : IntervalIntegrable (fun t : ℝ => (2:ℝ)) volume 0 1 := intervalIntegrable_const
  have h2int : IntervalIntegrable (fun t : ℝ => 2 * t) volume 0 1 :=
    (show Continuous fun t : ℝ => 2 * t by fun_prop).intervalIntegrable 0 1
  calc
    ∫ t in (0:ℝ)..1, 2 * (1 - t) = ∫ t in (0:ℝ)..1, ((2:ℝ) - 2 * t) := by
      congr 1; ext t; ring
    _ = (∫ t in (0:ℝ)..1, (2:ℝ)) - ∫ t in (0:ℝ)..1, 2 * t := by
      rw [intervalIntegral.integral_sub h1int h2int]
    _ = 1 := by
      rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
      norm_num

/-- For fixed `y`, the Green function in dimension one is measurable in its first variable. -/
private lemma measurable_greenFunction_right {Q : Kernel E1 (ContinuousPath E1)}
    {D : Set E1} (hQ : IsBrownianFamily Q) (hD : IsOpen D) (y : E1) :
    Measurable fun x : E1 => greenFunction Q D x y := by
  have h1 : Measurable fun p : E1 × E1 => greenFunction Q D p.1 p.2 :=
    @measurable_greenFunction 1 Q D hQ hD
  have h2 : Measurable fun x : E1 => (x, y) := measurable_id.prodMk measurable_const
  exact h1.comp h2

/-- The mean exit time from the unit ball in dimension one, started at its center, is `1`. -/
private lemma lintegral_timeToENNReal_domainExitTime_ball_one
    {Q : Kernel E1 (ContinuousPath E1)} (hQ : IsBrownianFamily Q) :
    ∫⁻ ω, timeToENNReal (domainExitTime (Metric.ball (0 : E1) 1) ω) ∂Q 0 = 1 := by
  let _ : IsProbabilityMeasure (Q 0) :=
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure 0
  let τ : ContinuousPath E1 → WithTop ℝ≥0 := domainExitTime (Metric.ball (0:E1) 1)
  let σ : ℕ → ContinuousPath E1 → WithTop ℝ≥0 := fun n ω => min (τ ω) (((n : ℝ≥0) : WithTop ℝ≥0))
  let F : ℕ → ContinuousPath E1 → ℝ := fun n ω =>
    ‖ω.1 ((σ n ω).untopD 0) - (0 : E1)‖ ^ 2
  let T : ℕ → ContinuousPath E1 → ℝ := fun n ω =>
    (((σ n ω).untopD 0 : ℝ≥0) : ℝ)
  have hτ_stop : IsStoppingTime (Filtration.pathRightCont Continuous) τ :=
    isStoppingTime_domainExitTime Metric.isOpen_ball
  have hDyn : ∀ n, ∫ ω, F n ω ∂Q 0 = ∫ ω, T n ω ∂Q 0 := by
    intro n
    have h := integral_norm_sq_sub_min_domainExitTime_ball hQ (0 : E1) one_pos n
    simpa [F, T, τ, σ, sub_zero] using h
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) (Q 0) := by
    have hσm : Measurable (σ n) := (hτ_stop.min_const (n : ℝ≥0)).measurable'
    have heval : Measurable fun ω : ContinuousPath E1 => ω.1 ((σ n ω).untopD 0) :=
      Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time (hσm.untopD 0)
    simpa [F] using ((((heval.sub_const (0:E1)).norm.pow_const 2)).aestronglyMeasurable)
  have hbound (n : ℕ) : ∀ᵐ ω ∂Q 0, ‖F n ω‖ ≤ (1:ℝ) := by
    filter_upwards [ae_mem_closedBall_min_domainExitTime_ball hQ (0:E1) one_pos n] with ω hω
    have hmem := hω ((σ n ω).untopD 0) (WithTop.coe_untopD_le (σ n ω) 0)
    have hdist : ‖ω.1 ((σ n ω).untopD 0) - (0:E1)‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa [F] using pow_le_pow_left₀ (norm_nonneg _) hdist 2
  have hfin : ∀ᵐ ω ∂Q 0, τ ω < ⊤ := by
    simpa [τ] using ae_domainExitTime_ball_lt_top hQ (0:E1) one_pos
  have hstart : ∀ᵐ ω ∂Q 0, ω.1 0 = (0:E1) :=
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero 0
  have hconv : ∀ᵐ ω ∂Q 0,
      Tendsto (fun n => F n ω) atTop (𝓝 (‖ω.1 ((τ ω).untopD 0) - (0:E1)‖ ^ 2)) := by
    filter_upwards [hfin] with ω hωfin
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hωfin)
    obtain ⟨N, hN⟩ := exists_nat_ge (m : ℝ)
    have hmin_ge : ∀ n : ℕ, N ≤ n → σ n ω = τ ω := by
      intro n hn
      change min (τ ω) (((n : ℝ≥0) : WithTop ℝ≥0)) = τ ω
      rw [← hm]
      refine min_eq_left ?_
      have hmn : (m : ℝ) ≤ ((n : ℝ≥0) : ℝ) := by
        simpa using le_trans hN (by exact_mod_cast hn)
      exact WithTop.coe_le_coe.2 (NNReal.coe_le_coe.1 hmn)
    have hev : (fun n : ℕ => F n ω) =ᶠ[atTop]
        fun _ => ‖ω.1 ((τ ω).untopD 0) - (0:E1)‖ ^ 2 := by
      filter_upwards [eventually_atTop.2 ⟨N, fun n hn => hmin_ge n hn⟩] with n hn
      simp [F, hn]
    exact tendsto_const_nhds.congr' hev.symm
  have hlim_eq_one : ∫ ω, ‖ω.1 ((τ ω).untopD 0) - (0:E1)‖ ^ 2 ∂Q 0 = 1 := by
    have heval_one : ∀ᵐ ω ∂Q 0,
        ‖ω.1 ((τ ω).untopD 0) - (0:E1)‖ ^ 2 = 1 := by
      filter_upwards [hfin, hstart] with ω hfinω hstartω
      have hmem := domainExitTime_mem_frontier_of_mem (D := Metric.ball (0:E1) 1)
        Metric.isOpen_ball (by rw [hstartω]; exact Metric.mem_ball_self one_pos)
        (by simpa [τ] using hfinω)
      have hsphere : ω.1 ((τ ω).untopD 0) ∈ Metric.sphere (0:E1) 1 :=
        Metric.frontier_ball_subset_sphere hmem
      have hnorm : ‖ω.1 ((τ ω).untopD 0) - (0:E1)‖ = 1 := by
        simpa [Metric.mem_sphere, dist_eq_norm] using hsphere
      rw [hnorm]
      norm_num
    calc
      ∫ ω, ‖ω.1 ((τ ω).untopD 0) - (0:E1)‖ ^ 2 ∂Q 0 =
          ∫ _ω : ContinuousPath E1, (1:ℝ) ∂Q 0 := by
        exact integral_congr_ae heval_one
      _ = 1 := by simp
  have hleft : Tendsto (fun n => ∫ ω, F n ω ∂Q 0) atTop (𝓝 1) := by
    have hDCT := tendsto_integral_of_dominated_convergence
      (F := F) (f := fun ω => ‖ω.1 ((τ ω).untopD 0) - (0:E1)‖ ^ 2)
      (bound := fun _ => (1:ℝ)) hF_meas (integrable_const 1) hbound hconv
    rwa [hlim_eq_one] at hDCT
  have hright : Tendsto (fun n => ∫ ω, T n ω ∂Q 0) atTop (𝓝 1) := by
    refine hleft.congr' ?_
    filter_upwards with n
    exact hDyn n
  have hT_int (n : ℕ) : Integrable (T n) (Q 0) := by
    have hσm : Measurable (σ n) := (hτ_stop.min_const (n : ℝ≥0)).measurable'
    have hm : Measurable fun ω : ContinuousPath E1 => (((σ n ω).untopD 0 : ℝ≥0) : ℝ) :=
      measurable_subtype_coe.comp (hσm.untopD 0)
    refine Integrable.of_bound hm.aestronglyMeasurable (n : ℝ) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast (WithTop.untopD_le_iff (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))).2 (min_le_right _ _)
  have ha_eq (n : ℕ) :
      ∫⁻ ω, timeToENNReal (σ n ω) ∂Q 0 = ENNReal.ofReal (∫ ω, T n ω ∂Q 0) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hT_int n) (ae_of_all _ fun ω => NNReal.coe_nonneg _)]
    apply lintegral_congr
    intro ω
    exact timeToENNReal_eq_ofReal_untopD_of_ne_top
      (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))
  have hfmeas (n : ℕ) : Measurable fun ω => timeToENNReal (σ n ω) := by
    apply Kallenberg.Internal.Feller.measurable_timeToENNReal_comp
    intro t
    exact measurableSet_lt measurable_const ((hτ_stop.min_const (n : ℝ≥0)).measurable')
  have hfmono : Monotone fun (n : ℕ) => fun ω => timeToENNReal (σ n ω) := by
    intro n m hnm ω
    exact timeToENNReal_mono (min_le_min_left _ (WithTop.coe_le_coe.2 (by exact_mod_cast hnm)))
  have ha_mono : Monotone fun n => ∫⁻ ω, timeToENNReal (σ n ω) ∂Q 0 := by
    intro n m hnm
    refine lintegral_mono fun ω => ?_
    exact timeToENNReal_mono (min_le_min_left _ (WithTop.coe_le_coe.2 (by exact_mod_cast hnm)))
  have hsup_lintegral : ∫⁻ ω, timeToENNReal (τ ω) ∂Q 0 =
      ⨆ n, ∫⁻ ω, timeToENNReal (σ n ω) ∂Q 0 := by
    rw [← lintegral_iSup hfmeas hfmono]
    apply lintegral_congr
    intro ω
    exact (iSup_timeToENNReal_min_nat (τ ω)).symm
  have ha_tendsto : Tendsto (fun n => ∫⁻ ω, timeToENNReal (σ n ω) ∂Q 0) atTop (𝓝 1) := by
    have hof := ENNReal.tendsto_ofReal hright
    rw [ENNReal.ofReal_one] at hof
    refine hof.congr' ?_
    filter_upwards with n
    exact (ha_eq n).symm
  have hsup_eq_one : (⨆ n, ∫⁻ ω, timeToENNReal (σ n ω) ∂Q 0) = 1 :=
    iSup_eq_of_tendsto ha_mono ha_tendsto
  rw [hsup_lintegral, hsup_eq_one]

end IntervalCharge

/-- Check of `equilibriumMeasure` and of the normalization of `greenFunction`: in dimension `1`,
for `D = (-1, 1)` and `K = {0}`, where `g^D(x, 0) = 1 - |x|`, the equilibrium measure is the unit
mass at `0`, and the capacity is `1`. -/
theorem equilibriumMeasure_singleton_zero {Q : Kernel (EuclideanSpace ℝ (Fin 1)) (ContinuousPath (EuclideanSpace ℝ (Fin 1)))}
    (hQ : IsBrownianFamily Q) :
    equilibriumMeasure Q (Metric.ball 0 1) {0} = Measure.dirac 0 ∧ greenCapacity Q (Metric.ball 0 1) {0} = 1 := by
  let D : Set E1 := Metric.ball (0:E1) 1
  let K : Set E1 := {0}
  let μ : Measure E1 := equilibriumMeasure Q D K
  have hD : IsOpen D := Metric.isOpen_ball
  have hK : IsCompact K := isCompact_singleton
  have hKD : K ⊆ D := by
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    exact Metric.mem_ball_self one_pos
  obtain ⟨hG, hhit⟩ := IntervalHit.interval hQ
  have hμequil : IsEquilibriumMeasure Q D K μ :=
    isEquilibriumMeasure_equilibriumMeasure hQ hD hG hK hKD
  have hfront : frontier K = K := by
    dsimp [K]
    rw [isClosed_singleton.frontier_eq]
    simp
  have hμKc : μ Kᶜ = 0 := by
    simpa [hfront] using hμequil.measure_compl_frontier
  have hμK : μ K = μ Set.univ := by
    have hcompl := measure_add_measure_compl (μ := μ) (s := K)
      (by change MeasurableSet ({0} : Set E1); exact measurableSet_singleton 0)
    simpa [hμKc] using hcompl
  have haeK : ∀ᵐ y ∂μ, y ∈ K := by
    rw [ae_iff]
    exact hμKc
  have hrestrict : μ.restrict K = μ := Measure.restrict_eq_self_of_ae_mem haeK
  have hμeq : μ = (μ Set.univ) • Measure.dirac (0:E1) := by
    calc
      μ = μ.restrict K := hrestrict.symm
      _ = μ {0} • Measure.dirac (0:E1) := by
        dsimp [K]
        exact Measure.restrict_singleton μ 0
      _ = (μ Set.univ) • Measure.dirac (0:E1) := by
        rw [hμK]
  have hpot : ∀ x : E1, greenPotential Q D μ x = ENNReal.ofReal (max (1 - ‖x‖) 0) := by
    intro x
    by_cases hxD : x ∈ D
    · have h1 := greenPotential_equilibriumMeasure hQ hD hG hK hKD hxD
      have h2 := hhit x hxD
      rw [h1, h2]
      congr 1
      have hxnorm : ‖x‖ < 1 := by
        simpa [D, Metric.mem_ball, dist_eq_norm] using hxD
      rw [max_eq_left (by linarith)]
    · have hzero : greenPotential Q D μ x = 0 := by
        unfold greenPotential
        have hgf : (fun y => greenFunction Q D x y) = fun _ => 0 := by
          funext y
          exact GreenSymmetry.greenFunction_eq_zero_of_notMem Q D x y (Or.inl hxD)
        rw [hgf]
        simp
      have hxnorm : 1 ≤ ‖x‖ := by
        refine le_of_not_gt ?_
        intro hlt
        exact hxD (by simpa [D, Metric.mem_ball, dist_eq_norm] using hlt)
      rw [hzero]
      have hmax0 : max (1 - ‖x‖) 0 = 0 := max_eq_right (by linarith)
      rw [hmax0, ENNReal.ofReal_zero]
  have hvol : ∫⁻ x : E1, greenPotential Q D μ x ∂volume = 1 := by
    calc
      ∫⁻ x : E1, greenPotential Q D μ x ∂volume =
          ∫⁻ x : E1, ENNReal.ofReal (max (1 - ‖x‖) 0) ∂volume := by
        apply lintegral_congr
        intro x
        exact hpot x
      _ = 1 := IntervalCharge.lintegral_ofReal_max_sub_norm
  let m : ℝ≥0∞ := μ Set.univ
  have hpot_m (x : E1) :
      greenPotential Q D μ x = m * greenFunction Q D x (0:E1) := by
    unfold greenPotential
    rw [hμeq]
    simp [m, smul_eq_mul]
  have hmeas_green : Measurable fun x : E1 => greenFunction Q D x (0:E1) :=
    IntervalCharge.measurable_greenFunction_right hQ hD 0
  have hvol_m : ∫⁻ x : E1, greenPotential Q D μ x ∂volume =
      m * ∫⁻ x : E1, greenFunction Q D x (0:E1) ∂volume := by
    calc
      ∫⁻ x : E1, greenPotential Q D μ x ∂volume =
          ∫⁻ x : E1, m * greenFunction Q D x (0:E1) ∂volume := by
        apply lintegral_congr
        intro x
        exact hpot_m x
      _ = m * ∫⁻ x : E1, greenFunction Q D x (0:E1) ∂volume := by
        exact lintegral_const_mul m hmeas_green
  have hsymm : (fun x : E1 => greenFunction Q D x (0:E1)) =
      (fun x : E1 => greenFunction Q D (0:E1) x) := by
    funext x
    exact greenFunction_comm hQ hD x 0
  have hint_green : ∫⁻ x : E1, greenFunction Q D x (0:E1) ∂volume = 1 := by
    rw [hsymm]
    have hC34 := (lintegral_lintegral_lt_domainExitTime_eq_greenPotential hQ hD
      (f := fun _ : E1 => (1:ℝ≥0∞)) measurable_const (x := (0:E1))
      (by exact Metric.mem_ball_self one_pos)).1
    have hmain : ∫⁻ ω : ContinuousPath E1, timeToENNReal (domainExitTime D ω) ∂Q 0 =
        ∫⁻ y : E1, greenFunction Q D (0:E1) y ∂volume := by
      calc
        ∫⁻ ω : ContinuousPath E1, timeToENNReal (domainExitTime D ω) ∂Q 0
            = ∫⁻ ω : ContinuousPath E1,
                ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω},
                  (1:ℝ≥0∞) ∂lebesgueNNReal ∂Q 0 := by
              apply lintegral_congr
              intro ω
              rw [setLIntegral_one, Kallenberg.Internal.Feller.lebesgueNNReal_coe_lt]
        _ = ∫⁻ y : E1, greenFunction Q D (0:E1) y * (1:ℝ≥0∞) ∂volume := hC34
        _ = ∫⁻ y : E1, greenFunction Q D (0:E1) y ∂volume := by simp
    rw [← hmain]
    simpa [D] using IntervalCharge.lintegral_timeToENNReal_domainExitTime_ball_one hQ
  have hm : m = 1 := by
    have h1 : m * 1 = 1 := by
      calc
        m * 1 = m * ∫⁻ x : E1, greenFunction Q D x (0:E1) ∂volume := by rw [hint_green]
        _ = ∫⁻ x : E1, greenPotential Q D μ x ∂volume := hvol_m.symm
        _ = 1 := hvol
    simpa using h1
  have hμ_dirac : μ = Measure.dirac (0:E1) := by
    rw [hμeq]
    change m • Measure.dirac (0:E1) = Measure.dirac (0:E1)
    rw [hm, one_smul]
  have hcap : greenCapacity Q D K = 1 := by
    change μ Set.univ = 1
    exact hm
  constructor
  · simpa [D, K, μ] using hμ_dirac
  · simpa [D, K, μ] using hcap

end Kallenberg.Internal.PotentialTheory
