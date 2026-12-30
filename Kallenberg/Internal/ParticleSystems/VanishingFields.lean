/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.StationaryLaws
public import Kallenberg.Internal.ParticleSystems.HitDecay
import Kallenberg.Internal.ParticleSystems.SpatialShift
import Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria
import Kallenberg.Internal.VagueConvergence.VagueTopologyCharacterization
import Kallenberg.Internal.VagueConvergence.MeasureVersion
import Kallenberg.Internal.PointProcesses.ExpNeg
import Kallenberg.ErgodicTheory.ShiftInvariance
import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Bounded

/-! # Auxiliary results: Vanishing from the hit bound

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ClusterStability`: vanishing,
and the exclusion of stability and of a fixed stationary law. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Kallenberg.Internal.ParticleSystems.VanishingFields

variable {d : ℕ} {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}

local instance vanishingFieldsMetrizableSpace :
    TopologicalSpace.MetrizableSpace (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :=
  Kallenberg.Internal.VagueConvergence.metrizableSpace_boundedlyFiniteMeasure

local instance vanishingFieldsSecondCountableTopology :
    SecondCountableTopology (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :=
  Kallenberg.Internal.VagueConvergence.secondCountableTopology_boundedlyFiniteMeasure

local instance vanishingFieldsBorelSpace :
    BorelSpace (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :=
  Kallenberg.Internal.VagueConvergence.borelSpace_boundedlyFiniteMeasure

private lemma lintegral_clusterIterate_hit_ball [IsMarkovKernel ν]
    (hi : IsShiftInvariantCluster ν) (n : ℕ) (r : ℝ) :
    ∫⁻ x, clusterIterate ν n x {μ : Measure (EuclideanSpace ℝ (Fin d)) |
        0 < μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)} = clusterHitIntegral ν n r := by
  let k := clusterIterate ν n
  have hkshift : IsShiftInvariantCluster k := SpatialShift.age hi n
  let F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun u =>
    k 0 {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball u r)}
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      k x {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)} =
        F (-x) := by
    intro x
    have hkx : k x = (k 0).map (Measure.translate x) := by simpa using hkshift 0 x
    have hAset : MeasurableSet {μ : Measure (EuclideanSpace ℝ (Fin d)) |
        0 < μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)} :=
      measurableSet_lt measurable_const (Measure.measurable_coe Metric.isOpen_ball.measurableSet)
    rw [hkx, Measure.map_apply (Internal.ErgodicTheory.measurable_translate (E := EuclideanSpace ℝ (Fin d)) x) hAset]
    congr 1
    ext μ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hpre : (fun z : EuclideanSpace ℝ (Fin d) => z + x) ⁻¹'
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r = Metric.ball (-x) r := by
      ext z
      simp only [Set.mem_preimage, Metric.mem_ball]
      have h : z + x - 0 = z - (-x) := by abel
      rw [dist_eq_norm, dist_eq_norm, h]
    rw [Measure.translate, Measure.map_apply (measurable_add_const x) Metric.isOpen_ball.measurableSet, hpre]
  calc ∫⁻ x, k x {μ : Measure (EuclideanSpace ℝ (Fin d)) |
        0 < μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)}
      = ∫⁻ x, F (-x) := lintegral_congr hpt
    _ = ∫⁻ x, F (Neg.neg x) := rfl
    _ = ∫⁻ y, F y :=
          MeasurePreserving.lintegral_comp_emb (Measure.measurePreserving_neg volume)
            measurableEmbedding_neg F
    _ = clusterHitIntegral ν n r := rfl

private lemma hit_ball_le_hit_integral
    (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν) (hi : IsShiftInvariantCluster ν)
    {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hQ : IsStationaryPointLaw Q)
    (hQfin : Q.join (euclideanCube 1) < ∞) (n : ℕ) {r : ℝ} :
    clusterLaw ν Q n {μ : Measure (EuclideanSpace ℝ (Fin d)) |
        0 < μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)} ≤
      Q.join (euclideanCube 1) * clusterHitIntegral ν n r := by
  let E := EuclideanSpace ℝ (Fin d)
  let k := clusterIterate ν n
  have hclusters : IsClusterKernel k := ((clusterIterate_add hν hc).1 n).1
  have hk_markov : IsMarkovKernel k := hclusters.isMarkovKernel
  have hν_markov : IsMarkovKernel ν := hν.isMarkovKernel
  have hQ_prob : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  let U := Metric.ball (0 : E) r
  have hUmeas : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have hAset : MeasurableSet {μ : Measure E | (0 : ℝ≥0∞) < μ U} :=
    measurableSet_lt measurable_const (Measure.measurable_coe hUmeas)
  have hk_meas : Measurable fun x : E => k x {μ : Measure E | (0 : ℝ≥0∞) < μ U} :=
    (Measure.measurable_coe hAset).comp (Kernel.measurable k)
  have hbind : clusterLaw ν Q n = Q.bind (clusterStepKernel k) :=
    (clusterLaw_eq_bind_clusterStepKernel_clusterIterate hν hc hi hQ hQfin n).2
  have hQpt : ∀ᵐ μ₀ ∂Q, μ₀.IsPointMeasure := hQ.isPointProcess.ae_isPointMeasure
  calc clusterLaw ν Q n {μ : Measure E | (0 : ℝ≥0∞) < μ U}
      = (Q.bind (clusterStepKernel k)) {μ : Measure E | (0 : ℝ≥0∞) < μ U} := by rw [hbind]
    _ = ∫⁻ μ₀, clusterStepKernel k μ₀ {μ : Measure E | (0 : ℝ≥0∞) < μ U} ∂Q :=
          Measure.bind_apply hAset (Kernel.measurable (clusterStepKernel k)).aemeasurable
    _ ≤ ∫⁻ μ₀, ∫⁻ x, k x {μ : Measure E | (0 : ℝ≥0∞) < μ U} ∂μ₀ ∂Q := by
          refine lintegral_mono_ae ?_
          filter_upwards [hQpt] with μ₀ hμ₀
          exact HitDecay.bound (ν := k) (μ := μ₀) hμ₀ hUmeas
    _ = ∫⁻ x, k x {μ : Measure E | (0 : ℝ≥0∞) < μ U} ∂(Measure.join Q) := by
          rw [Measure.lintegral_join hk_meas.aemeasurable]
    _ = ∫⁻ x, k x {μ : Measure E | (0 : ℝ≥0∞) < μ U} ∂(Q.join (euclideanCube 1) • volume) := by
          have hQjoin : Measure.join Q = Q.join (euclideanCube 1) • (volume : Measure E) := by
            have h := bind_eq_smul_volume_of_isStationaryRandomMeasure hQ.isStationaryRandomMeasure
            simp only [Measure.join_eq_bind] at h ⊢
            exact h
          exact congrArg (fun η : Measure E =>
            ∫⁻ x, k x {μ : Measure E | (0 : ℝ≥0∞) < μ U} ∂η) hQjoin
    _ = Q.join (euclideanCube 1) * ∫⁻ x, k x {μ : Measure E | (0 : ℝ≥0∞) < μ U} ∂volume := by
          rw [lintegral_smul_measure, smul_eq_mul]
    _ = Q.join (euclideanCube 1) * clusterHitIntegral ν n r := by
          congr 1
          exact lintegral_clusterIterate_hit_ball hi n r

/-- [kallenberg2021], proof of Theorem 30.20 (ii): a critical, shift-invariant cluster kernel whose
hitting limit vanishes for every positive radius is vanishing. -/
theorem vanish (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν) (hi : IsShiftInvariantCluster ν)
    (hz : ∀ r : ℝ, 0 < r → clusterHitLimit ν r = 0) : IsVanishingCluster ν := by
  intro Q hQ hQfin
  have hν_markov : IsMarkovKernel ν := hν.isMarkovKernel
  have hstat := join_clusterLaw_eq_and_isVaguelyTight hν hc hi hQ hQfin
  have hstat_prob : ∀ n, IsProbabilityMeasure (clusterLaw ν Q n) :=
    fun n => (hstat.1 n).1.isProbabilityMeasure
  have htight : IsVaguelyTight (fun (_ : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) => μ) (clusterLaw ν Q) :=
    hstat.2
  have hξ : ∀ n, IsRandomMeasure (fun (μ : Measure (EuclideanSpace ℝ (Fin d))) => μ) (clusterLaw ν Q n) :=
    fun n => (hstat.1 n).1.isPointProcess.toIsRandomMeasure
  have hζ : IsRandomMeasure (fun _ : Unit => (0 : Measure (EuclideanSpace ℝ (Fin d)))) (Measure.dirac ()) :=
    ⟨measurable_const, Filter.Eventually.of_forall fun _ => inferInstance⟩
  refine Kallenberg.Internal.VagueConvergence.tendstoInLawVague_of_laplace_of_tight (S := EuclideanSpace ℝ (Fin d))
    (ξ := fun (_ : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) => μ) (ζ := fun _ : Unit => (0 : Measure (EuclideanSpace ℝ (Fin d))))
    (P := fun n => clusterLaw ν Q n) (P' := Measure.dirac ()) hξ hζ (1 : ℝ≥0) one_pos htight ?_
  intro f hf hf1
  have hf_meas : Measurable fun μ : Measure (EuclideanSpace ℝ (Fin d)) =>
      ∫⁻ s, (f s : ℝ≥0∞) ∂μ :=
    Measure.measurable_lintegral hf.continuous.measurable.coe_nnreal_ennreal
  obtain ⟨r, hr, hsupp⟩ := hf.isBounded_support.subset_ball_lt 0 0
  let U := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r
  have hA : MeasurableSet {μ : Measure (EuclideanSpace ℝ (Fin d)) | (0 : ℝ≥0∞) < μ U} :=
    measurableSet_lt measurable_const (Measure.measurable_coe Metric.isOpen_ball.measurableSet)
  have hpoint : ∀ μ : Measure (EuclideanSpace ℝ (Fin d)),
      (1 : ℝ) - (if (0 : ℝ≥0∞) < μ U then (1 : ℝ) else 0) ≤
        ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂μ) := by
    intro μ
    by_cases hμ : (0 : ℝ≥0∞) < μ U
    · simp only [hμ, ↓reduceIte, sub_self]
      exact Kallenberg.Internal.PointProcesses.expNeg_nonneg _
    · simp only [hμ, ↓reduceIte, sub_zero]
      have hμ0 : μ U = 0 := le_antisymm (not_lt.mp hμ) bot_le
      have h_int0 : ∫⁻ s, (f s : ℝ≥0∞) ∂μ = 0 := by
        refine le_antisymm ?_ bot_le
        have hle : ∀ s, (f s : ℝ≥0∞) ≤ U.indicator (fun _ => (1 : ℝ≥0∞)) s := by
          intro s
          by_cases hs : s ∈ U
          · rw [Set.indicator_of_mem hs]
            exact_mod_cast hf1 s
          · rw [Set.indicator_of_notMem hs]
            have hfs : f s = 0 := by
              by_contra hne
              exact hs (hsupp (by simpa [Function.mem_support] using hne))
            simp [hfs]
        calc ∫⁻ s, (f s : ℝ≥0∞) ∂μ ≤ ∫⁻ s, U.indicator (fun _ => (1 : ℝ≥0∞)) s ∂μ :=
              lintegral_mono hle
          _ = μ U := by
                rw [lintegral_indicator Metric.isOpen_ball.measurableSet]
                simp [U]
          _ = 0 := hμ0
      rw [h_int0, Kallenberg.Internal.PointProcesses.expNeg_zero]
  have h_exp_int : ∀ n, Integrable (fun μ : Measure (EuclideanSpace ℝ (Fin d)) =>
      ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂μ)) (clusterLaw ν Q n) :=
    fun n => Kallenberg.Internal.LimitTheorems.Lind.integrable_expNeg_comp hf_meas
  have h_ind_int : ∀ n, Integrable (fun μ : Measure (EuclideanSpace ℝ (Fin d)) =>
      (1 : ℝ) - (if (0 : ℝ≥0∞) < μ U then (1 : ℝ) else 0)) (clusterLaw ν Q n) := by
    intro n
    have hEq : (fun μ : Measure (EuclideanSpace ℝ (Fin d)) => (1 : ℝ) - (if (0 : ℝ≥0∞) < μ U then (1 : ℝ) else 0)) =
        fun μ : Measure (EuclideanSpace ℝ (Fin d)) => (1 : ℝ) - ({μ : Measure (EuclideanSpace ℝ (Fin d)) | (0 : ℝ≥0∞) < μ U}.indicator
          (1 : Measure (EuclideanSpace ℝ (Fin d)) → ℝ) μ) := by
      funext μ
      by_cases hμ : (0 : ℝ≥0∞) < μ U <;> simp [hμ]
    rw [hEq]
    exact (integrable_const (1 : ℝ)).sub ((integrable_const (1 : ℝ)).indicator hA)
  have h_prob_int : ∀ n, Integrable (fun _ : Measure (EuclideanSpace ℝ (Fin d)) => (1 : ℝ)) (clusterLaw ν Q n) := by
    intro n
    have hprob : IsProbabilityMeasure (clusterLaw ν Q n) := (hstat.1 n).1.isProbabilityMeasure
    exact integrable_const (1 : ℝ)
  have h_lower : ∀ n, (1 : ℝ) - (clusterLaw ν Q n).real {μ : Measure (EuclideanSpace ℝ (Fin d)) | (0 : ℝ≥0∞) < μ U} ≤
      ∫ μ : Measure (EuclideanSpace ℝ (Fin d)), ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂μ) ∂clusterLaw ν Q n := by
    intro n
    have hprob : IsProbabilityMeasure (clusterLaw ν Q n) := (hstat.1 n).1.isProbabilityMeasure
    have h_int_ind : ∫ μ : Measure (EuclideanSpace ℝ (Fin d)),
        ((1 : ℝ) - (if (0 : ℝ≥0∞) < μ U then (1 : ℝ) else 0)) ∂clusterLaw ν Q n =
        1 - (clusterLaw ν Q n).real {μ : Measure (EuclideanSpace ℝ (Fin d)) | (0 : ℝ≥0∞) < μ U} := by
      have hEq : (fun μ : Measure (EuclideanSpace ℝ (Fin d)) => (1 : ℝ) - (if (0 : ℝ≥0∞) < μ U then (1 : ℝ) else 0)) =
          fun μ : Measure (EuclideanSpace ℝ (Fin d)) => (1 : ℝ) - ({μ : Measure (EuclideanSpace ℝ (Fin d)) | (0 : ℝ≥0∞) < μ U}.indicator
            (fun _ => (1 : ℝ)) μ) := by
        funext μ
        by_cases hμ : (0 : ℝ≥0∞) < μ U <;> simp [hμ]
      rw [hEq, integral_sub (h_prob_int n) ((integrable_const (1 : ℝ)).indicator hA)]
      have h1 : ∫ μ : Measure (EuclideanSpace ℝ (Fin d)), (1 : ℝ) ∂clusterLaw ν Q n = 1 := by
        rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
      rw [h1]
      exact congrArg (fun z : ℝ => (1 : ℝ) - z) (integral_indicator_one (μ := clusterLaw ν Q n) hA)
    rw [← h_int_ind]
    exact integral_mono_ae (h_ind_int n) (h_exp_int n) (Filter.Eventually.of_forall hpoint)
  have h_upper : ∀ n, ∫ μ : Measure (EuclideanSpace ℝ (Fin d)), ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂μ) ∂clusterLaw ν Q n ≤ 1 := by
    intro n
    have hprob : IsProbabilityMeasure (clusterLaw ν Q n) := (hstat.1 n).1.isProbabilityMeasure
    calc ∫ μ : Measure (EuclideanSpace ℝ (Fin d)), ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂μ) ∂clusterLaw ν Q n
        ≤ ∫ _ : Measure (EuclideanSpace ℝ (Fin d)), (1 : ℝ) ∂clusterLaw ν Q n :=
            integral_mono_ae (h_exp_int n) (integrable_const 1)
              (Filter.Eventually.of_forall fun μ => Kallenberg.Internal.PointProcesses.expNeg_le_one _)
      _ = 1 := by
            rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
  let C := Q.join (euclideanCube 1)
  have hC_ne_top : C ≠ ∞ := hQfin.ne
  have hlim_hit : Tendsto (fun n => clusterHitIntegral ν n r) atTop (𝓝 0) := by
    have h := tendsto_clusterHitIntegral hν hc hi r
    simpa [hz r hr] using h
  have hlim_mul : Tendsto (fun n => C * clusterHitIntegral ν n r) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := C) hlim_hit (Or.inr hC_ne_top)
    simpa using h
  have hP_le : ∀ n, clusterLaw ν Q n {μ : Measure (EuclideanSpace ℝ (Fin d)) | (0 : ℝ≥0∞) < μ U} ≤
      min 1 (C * clusterHitIntegral ν n r) := by
    intro n
    have hprob : IsProbabilityMeasure (clusterLaw ν Q n) := (hstat.1 n).1.isProbabilityMeasure
    refine le_min ?_ ?_
    · calc clusterLaw ν Q n {μ : Measure (EuclideanSpace ℝ (Fin d)) | (0 : ℝ≥0∞) < μ U}
          ≤ clusterLaw ν Q n Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    · exact hit_ball_le_hit_integral hν hc hi hQ hQfin n
  have hP_real_le : ∀ n, (clusterLaw ν Q n).real {μ : Measure (EuclideanSpace ℝ (Fin d)) | (0 : ℝ≥0∞) < μ U} ≤
      (min 1 (C * clusterHitIntegral ν n r)).toReal := by
    intro n
    rw [measureReal_def]
    refine ENNReal.toReal_mono ?_ (hP_le n)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  have hmin_lim : Tendsto (fun n => min (1 : ℝ≥0∞) (C * clusterHitIntegral ν n r)) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ≥0∞)) atTop (𝓝 1) := tendsto_const_nhds
    have h := hconst.min hlim_mul
    simpa using h
  have hmin_real_lim : Tendsto (fun n => (min (1 : ℝ≥0∞) (C * clusterHitIntegral ν n r)).toReal)
      atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal (show (0 : ℝ≥0∞) ≠ ∞ by simp)).comp hmin_lim
    exact h
  have hP_real_lim : Tendsto (fun n => (clusterLaw ν Q n).real {μ : Measure (EuclideanSpace ℝ (Fin d)) | (0 : ℝ≥0∞) < μ U})
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmin_real_lim
      (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg) (Filter.Eventually.of_forall hP_real_le)
  have hlower_lim : Tendsto (fun n => (1 : ℝ) -
      (clusterLaw ν Q n).real {μ : Measure (EuclideanSpace ℝ (Fin d)) | (0 : ℝ≥0∞) < μ U}) atTop (𝓝 1) := by
    have hconst1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := hconst1.sub hP_real_lim
    simpa using h
  have hLap : Tendsto (fun n => ∫ μ : Measure (EuclideanSpace ℝ (Fin d)),
      ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂μ) ∂clusterLaw ν Q n) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim tendsto_const_nhds
      (Filter.Eventually.of_forall h_lower) (Filter.Eventually.of_forall h_upper)
  have hRHS : ∫ (ω : Unit), ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂(0 : Measure (EuclideanSpace ℝ (Fin d))))
      ∂(Measure.dirac ()) = 1 := by
    simp [Kallenberg.Internal.PointProcesses.expNeg_zero]
  simpa only [hRHS] using hLap

private lemma tendstoInLawVague_dirac_zero_of_zero
    {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hvan : TendstoInLawVague (fun (_ : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) => μ) atTop
      (fun _ : Unit => (0 : Measure (EuclideanSpace ℝ (Fin d))))
      (clusterLaw ν Q) (Measure.dirac ())) :
    TendstoInLawVague (fun (_ : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) => μ) atTop
      (fun (μ : Measure (EuclideanSpace ℝ (Fin d))) => μ)
      (clusterLaw ν Q) (Measure.dirac (0 : Measure (EuclideanSpace ℝ (Fin d)))) := by
  unfold TendstoInLawVague at hvan ⊢
  have hZ : AEMeasurable
      (fun _ : Unit => (0 : Measure (EuclideanSpace ℝ (Fin d))).boundedlyFiniteVersion)
      (Measure.dirac ()) :=
    measurable_const.aemeasurable
  have hW : AEMeasurable
      (fun (μ : Measure (EuclideanSpace ℝ (Fin d))) => μ.boundedlyFiniteVersion)
      (Measure.dirac (0 : Measure (EuclideanSpace ℝ (Fin d)))) :=
    Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.aemeasurable
  have hlaw : (Measure.dirac ()).map
        (fun _ : Unit => (0 : Measure (EuclideanSpace ℝ (Fin d))).boundedlyFiniteVersion) =
      (Measure.dirac (0 : Measure (EuclideanSpace ℝ (Fin d)))).map
        (fun (μ : Measure (EuclideanSpace ℝ (Fin d))) => μ.boundedlyFiniteVersion) := by
    rw [Measure.map_dirac' measurable_const,
      Measure.map_dirac' Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion]
  have heq := Kallenberg.Internal.VagueConvergence.tendstoInLaw_of_map_eq
    (E := BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)))
    (X := fun (_ : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) => μ.boundedlyFiniteVersion)
    (P := clusterLaw ν Q) (l := atTop)
    (Z := fun _ : Unit => (0 : Measure (EuclideanSpace ℝ (Fin d))).boundedlyFiniteVersion)
    (W := fun (μ : Measure (EuclideanSpace ℝ (Fin d))) => μ.boundedlyFiniteVersion)
    (P' := Measure.dirac ())
    (P'' := Measure.dirac (0 : Measure (EuclideanSpace ℝ (Fin d)))) hZ hW hlaw
  exact heq.mp hvan

/-- [kallenberg2021], proof of Theorem 30.20: a vanishing cluster kernel is not
stable, and a stationary point law of positive finite intensity is not fixed by one generation. -/
theorem exclude
    {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hQ : IsStationaryPointLaw Q)
    (hf : Q.join (euclideanCube 1) < ∞) (hp : 0 < Q.join (euclideanCube 1))
    (hv : IsVanishingCluster ν) :
    ¬ IsStableCluster ν ∧ clusterLaw ν Q 1 ≠ Q := by
  have hQ_prob : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  have hvan : TendstoInLawVague (fun (_ : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) => μ) atTop
      (fun _ : Unit => (0 : Measure (EuclideanSpace ℝ (Fin d))))
      (clusterLaw ν Q) (Measure.dirac ()) := hv Q hQ hf
  have hlim_dirac := tendstoInLawVague_dirac_zero_of_zero hvan
  have hnotStable : ¬ IsStableCluster ν := by
    intro hstable
    have hQ'rand : IsRandomMeasure (fun (μ : Measure (EuclideanSpace ℝ (Fin d))) => μ)
        (Measure.dirac (0 : Measure (EuclideanSpace ℝ (Fin d)))) := by
      refine ⟨measurable_id, ?_⟩
      rw [ae_dirac_iff (BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite (S := EuclideanSpace ℝ (Fin d)))]
      exact inferInstance
    have hres := hstable Q hQ hf id (Measure.dirac (0 : Measure (EuclideanSpace ℝ (Fin d))))
      strictMono_id inferInstance hQ'rand (by simpa using hlim_dirac)
    have hB : MeasurableSet (euclideanCube (d := d) 1) :=
      Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
    have hjoin0 : (Measure.dirac (0 : Measure (EuclideanSpace ℝ (Fin d)))).join (euclideanCube 1) = 0 := by
      have hmeas_f : Measurable fun μ : Measure (EuclideanSpace ℝ (Fin d)) =>
          μ (euclideanCube (d := d) 1) :=
        Measure.measurable_coe hB
      rw [Measure.join_apply hB, lintegral_dirac' _ hmeas_f]
      simp
    have hzero : Q.join (euclideanCube 1) = 0 := by
      rw [← hres, hjoin0]
    exact (ne_of_gt hp) hzero
  have hnotFix : clusterLaw ν Q 1 ≠ Q := by
    intro hfix
    have hfix' : Q.bind (clusterStepKernel ν) = Q := by
      simpa [clusterLaw, pow_one] using hfix
    have hfix_all : ∀ n, clusterLaw ν Q n = Q := by
      intro n
      induction n with
      | zero =>
          simp only [clusterLaw, pow_zero]
          exact Measure.bind_dirac
      | succ n ih =>
          have hpow : clusterStepKernel ν ^ (n + 1) =
              (clusterStepKernel ν ^ n) ∘ₖ clusterStepKernel ν := by
            rw [pow_succ]
            rfl
          calc clusterLaw ν Q (n + 1)
              = Q.bind (clusterStepKernel ν ^ (n + 1)) := rfl
            _ = Q.bind ((clusterStepKernel ν ^ n) ∘ₖ clusterStepKernel ν) := by rw [hpow]
            _ = Q.bind (fun μ => (clusterStepKernel ν μ).bind (clusterStepKernel ν ^ n)) := by
                  congr 1
            _ = (Q.bind (clusterStepKernel ν)).bind (clusterStepKernel ν ^ n) := by
                  exact (Measure.bind_bind
                    (Kernel.measurable (clusterStepKernel ν)).aemeasurable
                    (Kernel.measurable (clusterStepKernel ν ^ n)).aemeasurable).symm
            _ = Q := by
                  rw [hfix']
                  exact ih
    have hseq : clusterLaw ν Q = fun _ : ℕ => Q := funext hfix_all
    have hvan' : TendstoInLawVague (fun (_ : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) => μ) atTop
        (fun _ : Unit => (0 : Measure (EuclideanSpace ℝ (Fin d)))) (fun _ : ℕ => Q) (Measure.dirac ()) := by
      simpa [hseq] using hvan
    have hvan'' : TendstoInLaw (fun (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) => μ.boundedlyFiniteVersion)
        atTop (fun _ : Unit => (0 : Measure (EuclideanSpace ℝ (Fin d))).boundedlyFiniteVersion)
        (fun _ : ℕ => Q) (Measure.dirac ()) := hvan'
    have h2 : TendstoInLaw (fun (_ : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) => μ.boundedlyFiniteVersion)
        atTop (fun (μ : Measure (EuclideanSpace ℝ (Fin d))) => μ.boundedlyFiniteVersion)
        (fun _ : ℕ => Q) Q := by
      intro F
      exact tendsto_const_nhds
    have hid : IdentDistrib
        (fun _ : Unit => (0 : Measure (EuclideanSpace ℝ (Fin d))).boundedlyFiniteVersion)
        (fun (μ : Measure (EuclideanSpace ℝ (Fin d))) => μ.boundedlyFiniteVersion)
        (Measure.dirac ()) Q :=
      Kallenberg.Internal.VagueConvergence.identDistrib_of_tendstoInLaw_of_neBot
        (E := BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)))
        (X := fun (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) => μ.boundedlyFiniteVersion)
        (P := fun _ : ℕ => Q)
        (Z := fun _ : Unit => (0 : Measure (EuclideanSpace ℝ (Fin d))).boundedlyFiniteVersion)
        (W := fun (μ : Measure (EuclideanSpace ℝ (Fin d))) => μ.boundedlyFiniteVersion)
        measurable_const.aemeasurable
        Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.aemeasurable
        hvan'' h2
    have hQ_rand : IsRandomMeasure (fun (μ : Measure (EuclideanSpace ℝ (Fin d))) => μ) Q :=
      hQ.isPointProcess.toIsRandomMeasure
    have hZ_rand : IsRandomMeasure (fun _ : Unit => (0 : Measure (EuclideanSpace ℝ (Fin d))))
        (Measure.dirac ()) :=
      ⟨measurable_const, Filter.Eventually.of_forall fun _ => inferInstance⟩
    have hid' : IdentDistrib (fun (μ : Measure (EuclideanSpace ℝ (Fin d))) => μ)
        (fun _ : Unit => (0 : Measure (EuclideanSpace ℝ (Fin d)))) Q (Measure.dirac ()) :=
      (Kallenberg.Internal.VagueConvergence.identDistrib_boundedlyFiniteVersion_iff_of_isRandomMeasure
        hQ_rand hZ_rand).mp hid.symm
    have hQeq : Q = Measure.dirac (0 : Measure (EuclideanSpace ℝ (Fin d))) := by
      have h := hid'.map_eq
      have hL : Q.map (fun (μ : Measure (EuclideanSpace ℝ (Fin d))) => μ) = Q := Measure.map_id
      have hR : (Measure.dirac ()).map
          (fun _ : Unit => (0 : Measure (EuclideanSpace ℝ (Fin d)))) =
          Measure.dirac (0 : Measure (EuclideanSpace ℝ (Fin d))) :=
        Measure.map_dirac' measurable_const ()
      rw [hL, hR] at h
      exact h
    have hB : MeasurableSet (euclideanCube (d := d) 1) :=
      Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
    have hjoin_zero : Q.join (euclideanCube 1) = 0 := by
      have hmeas_f : Measurable fun μ : Measure (EuclideanSpace ℝ (Fin d)) =>
          μ (euclideanCube (d := d) 1) :=
        Measure.measurable_coe hB
      rw [hQeq, Measure.join_apply hB, lintegral_dirac' _ hmeas_f]
      simp
    exact (ne_of_gt hp) hjoin_zero
  exact ⟨hnotStable, hnotFix⟩

end Kallenberg.Internal.ParticleSystems.VanishingFields
