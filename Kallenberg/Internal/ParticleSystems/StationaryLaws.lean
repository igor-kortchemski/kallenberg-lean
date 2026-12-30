/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.LocalPopulations
public import Kallenberg.Internal.ParticleSystems.RegroupFamilies
public import Kallenberg.Internal.ParticleSystems.SpatialShift
import Kallenberg.Internal.PointProcesses.PointMeasure
import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
import Kallenberg.ErgodicTheory.ShiftInvariance
import Kallenberg.VagueConvergence.VagueCompactness
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Basic

/-! # Auxiliary results: Conditional regrouping and tightness

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.StationaryClusters`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

variable {d : ℕ} {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}

/-- Check of `clusterLaw`, for populations that can be infinite: in the same situation, the
generation `n` consists of independent clusters of age `n`, rooted at the points of the initial
population. This holds for almost every initial population, and so for the laws. -/
theorem clusterLaw_eq_bind_clusterStepKernel_clusterIterate
    (hν : IsClusterKernel ν) (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν)
    {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hQ : IsStationaryPointLaw Q)
    (hfin : Q.join (euclideanCube 1) < ∞) (n : ℕ) :
    (∀ᵐ μ ∂Q, (clusterStepKernel ν ^ n) μ = clusterStepKernel (clusterIterate ν n) μ) ∧
      clusterLaw ν Q n = Q.bind (clusterStepKernel (clusterIterate ν n)) := by
  have hgood := LocalPopulations.ae_generations_isBoundedlyFinite_and_isPointMeasure hν hcrit hinv hQ hfin
  have hapt := hQ.isPointProcess.ae_isPointMeasure
  have hae : ∀ᵐ μ ∂Q,
      (clusterStepKernel ν ^ n) μ = clusterStepKernel (clusterIterate ν n) μ := by
    filter_upwards [hgood, hapt] with μ hμ hμpt
    exact RegroupFamilies.regroup hν hcrit hμpt (fun j ↦ (hμ j).1) n
  refine ⟨hae, ?_⟩
  rw [clusterLaw]
  exact Measure.bind_congr_right hae

/-- A likelihood bound for a generation of clusters: for a positive threshold `r`, the probability
that a generation `n` has more than `r` points in a measurable set `B` is at most `Q.join B / r`. -/
private lemma measure_clusterLaw_gt_le
    (hν : IsClusterKernel ν) (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν)
    {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hQ : IsStationaryPointLaw Q)
    (hfin : Q.join (euclideanCube 1) < ∞) (n : ℕ) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : MeasurableSet B) {r : ℝ≥0} (hr : 0 < r) :
    clusterLaw ν Q n {μ | (r : ℝ≥0∞) < μ B} ≤ Q.join B / (r : ℝ≥0∞) := by
  let K : Kernel (Measure (EuclideanSpace ℝ (Fin d))) (Measure (EuclideanSpace ℝ (Fin d))) :=
    clusterStepKernel (clusterIterate ν n)
  have hK_meas : AEMeasurable K Q := (Kernel.measurable K).aemeasurable
  have hbind : clusterLaw ν Q n = Q.bind K :=
    (clusterLaw_eq_bind_clusterStepKernel_clusterIterate hν hcrit hinv hQ hfin n).2
  have hset : MeasurableSet {μ : Measure (EuclideanSpace ℝ (Fin d)) | (r : ℝ≥0∞) < μ B} :=
    (Measure.measurable_coe hB) measurableSet_Ioi
  have hr_ne0 : (r : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hr.ne'
  have hr_ne_top : (r : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hmeas_join : Measurable fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ (K μ).join B :=
    (Measure.measurable_coe hB).comp (Measure.measurable_join.comp (Kernel.measurable K))
  have hjoin_n : (Q.bind K).join B = Q.join B := by
    simpa [K] using congrArg (fun η : Measure (EuclideanSpace ℝ (Fin d)) ↦ η B)
      (LocalPopulations.join hν hcrit hinv hQ n)
  calc
    clusterLaw ν Q n {μ | (r : ℝ≥0∞) < μ B}
        = (Q.bind K) {μ | (r : ℝ≥0∞) < μ B} := by rw [hbind]
    _ = ∫⁻ μ₀, K μ₀ {μ | (r : ℝ≥0∞) < μ B} ∂Q :=
          Measure.bind_apply hset hK_meas
    _ ≤ ∫⁻ μ₀, (K μ₀).join B / (r : ℝ≥0∞) ∂Q := by
          refine lintegral_mono fun μ₀ ↦ ?_
          calc
            K μ₀ {μ | (r : ℝ≥0∞) < μ B}
                ≤ K μ₀ {μ | (r : ℝ≥0∞) ≤ μ B} :=
                  measure_mono fun μ hμ ↦ show (r : ℝ≥0∞) ≤ μ B from le_of_lt hμ
            _ ≤ (∫⁻ μ, μ B ∂K μ₀) / (r : ℝ≥0∞) :=
                  meas_ge_le_lintegral_div (μ := K μ₀) (f := fun μ ↦ μ B)
                    (Measure.measurable_coe hB).aemeasurable hr_ne0 hr_ne_top
            _ = (K μ₀).join B / (r : ℝ≥0∞) := by
                  rw [Measure.join_apply hB]
    _ = ∫⁻ μ₀, (K μ₀).join B * (r : ℝ≥0∞)⁻¹ ∂Q := by
          refine lintegral_congr fun μ₀ ↦ ?_
          rw [div_eq_mul_inv]
    _ = (∫⁻ μ₀, (K μ₀).join B ∂Q) * (r : ℝ≥0∞)⁻¹ :=
          lintegral_mul_const _ hmeas_join
    _ = (Q.join B) * (r : ℝ≥0∞)⁻¹ := by
          congr 1
          calc
            ∫⁻ μ₀, (K μ₀).join B ∂Q
                = ∫⁻ μ₀, ∫⁻ μ, μ B ∂K μ₀ ∂Q := by
                    refine lintegral_congr fun μ₀ ↦ ?_
                    exact Measure.join_apply hB
            _ = ∫⁻ μ, μ B ∂(Q.bind K) :=
                  (Measure.lintegral_bind hK_meas (Measure.measurable_coe hB).aemeasurable).symm
            _ = (Q.bind K).join B := (Measure.join_apply hB).symm
            _ = Q.join B := hjoin_n
    _ = Q.join B / (r : ℝ≥0∞) := by rw [div_eq_mul_inv]

/-- [kallenberg2021], before Theorem 30.20: for a critical, invariant cluster kernel and a
stationary point process with finite intensity, every generation is a stationary point process,
with the same intensity, and the sequence of the generations is vaguely tight. So limits along
subsequences exist in `IsStableCluster`. -/
theorem join_clusterLaw_eq_and_isVaguelyTight
    (hν : IsClusterKernel ν) (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν)
    {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hQ : IsStationaryPointLaw Q)
    (hfin : Q.join (euclideanCube 1) < ∞) :
    (∀ n, IsStationaryPointLaw (clusterLaw ν Q n) ∧ (clusterLaw ν Q n).join = Q.join) ∧
      IsVaguelyTight (fun _ μ ↦ μ) (clusterLaw ν Q) := by
  let stationaryLawsMarkovν : IsMarkovKernel ν := hν.isMarkovKernel
  let stationaryLawsProbQ : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  have hbind : ∀ n, clusterLaw ν Q n = Q.bind (clusterStepKernel (clusterIterate ν n)) :=
    fun n => (clusterLaw_eq_bind_clusterStepKernel_clusterIterate hν hcrit hinv hQ hfin n).2
  have hjoin : ∀ n, (clusterLaw ν Q n).join = Q.join := by
    intro n
    rw [hbind n]
    exact LocalPopulations.join hν hcrit hinv hQ n
  have hgood := LocalPopulations.ae_generations_isBoundedlyFinite_and_isPointMeasure hν hcrit hinv hQ hfin
  have hstat : ∀ n, IsStationaryPointLaw (clusterLaw ν Q n) := by
    intro n
    let K : Kernel (Measure (EuclideanSpace ℝ (Fin d))) (Measure (EuclideanSpace ℝ (Fin d))) :=
      clusterStepKernel (clusterIterate ν n)
    have hiterK : IsClusterKernel (clusterIterate ν n) :=
      ((clusterIterate_add hν hcrit).1 n).1
    let stationaryLawsMarkovIter : IsMarkovKernel (clusterIterate ν n) := hiterK.isMarkovKernel
    let stationaryLawsMarkovK : IsMarkovKernel K :=
      (isMarkovKernel_clusterStepKernel (clusterIterate ν n)).1
    have hprob : IsProbabilityMeasure (Q.bind K) :=
      isProbabilityMeasure_bind (Kernel.measurable K).aemeasurable
        (Eventually.of_forall fun μ ↦ stationaryLawsMarkovK.isProbabilityMeasure μ)
    have hae_pt : ∀ᵐ m ∂Q.bind K, m.IsPointMeasure := by
      have h := Measure.ae_comp_of_ae_ae (μ := Q) (κ := K)
        (p := fun m : Measure (EuclideanSpace ℝ (Fin d)) ↦ m.IsPointMeasure)
        Kallenberg.Internal.PointProcesses.measurableSet_isPointMeasure
        (hgood.mono fun μ hμ ↦ (hμ n).2)
      exact h
    have hae_bf : ∀ᵐ m ∂Q.bind K, m.IsBoundedlyFinite :=
      hae_pt.mono fun m hm ↦ Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hm
    have hae_shift : ∀ x : EuclideanSpace ℝ (Fin d),
        IdentDistrib (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ.translate x)
          (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ) (Q.bind K) (Q.bind K) := by
      intro x
      have hT : Measurable fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ.translate x :=
        (Kallenberg.Internal.ErgodicTheory.measurable_translate x)
      have hstep : ∀ μ : Measure (EuclideanSpace ℝ (Fin d)),
          K (μ.translate x) = (K μ).map (Measure.translate x) := by
        intro μ
        simpa [K] using SpatialShift.step (SpatialShift.age hinv n) x μ
      have hmap : (Q.bind K).map (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ.translate x) =
          Q.bind K := by
        calc
          (Q.bind K).map (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ.translate x)
              = Q.bind (fun μ ↦ (K μ).map (Measure.translate x)) :=
                Measure.map_bind (Kernel.measurable K).aemeasurable hT.aemeasurable
          _ = Q.bind (fun μ ↦ K (μ.translate x)) := by
                congr 1
                funext μ
                exact (hstep μ).symm
          _ = (Q.map (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ.translate x)).bind K :=
                (Measure.bind_map hT.aemeasurable (Kernel.measurable K).aemeasurable).symm
          _ = Q.bind K := by
                have hQmap := (hQ.isStationaryRandomMeasure.identDistrib_translate x).map_eq
                have hQmap' : Q.map (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ.translate x) = Q := by
                  simpa using hQmap
                rw [hQmap']
      refine ⟨hT.aemeasurable, measurable_id.aemeasurable, ?_⟩
      calc
        (Q.bind K).map (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ.translate x)
            = Q.bind K := hmap
        _ = (Q.bind K).map id := by rw [Measure.map_id]
    have hpoint : IsPointProcess (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ) (Q.bind K) :=
      { measurable := measurable_id
        ae_isBoundedlyFinite := hae_bf
        ae_isPointMeasure := hae_pt }
    have hstationary :
        IsStationaryRandomMeasure (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ) (Q.bind K) :=
      { measurable := measurable_id
        ae_isBoundedlyFinite := hae_bf
        identDistrib_translate := hae_shift }
    rw [hbind n]
    exact ⟨hprob, hpoint, hstationary⟩
  refine ⟨fun n ↦ ⟨hstat n, hjoin n⟩, ?_⟩
  let stationaryLawsClusterProb : ∀ n, IsProbabilityMeasure (clusterLaw ν Q n) :=
    fun n ↦ (hstat n).isProbabilityMeasure
  have hξ : ∀ n : ℕ,
      IsRandomMeasure (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ) (clusterLaw ν Q n) :=
    fun n ↦ (hstat n).isPointProcess.toIsRandomMeasure
  rw [Kallenberg.isVaguelyTight_iff_tendsto_measure_and_iInf_lintegral hξ]
  have hQjoin_eq : Q.join =
      (Q.join (euclideanCube 1)) • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have h := Kallenberg.bind_eq_smul_volume_of_isStationaryRandomMeasure hQ.isStationaryRandomMeasure
    simp only [Measure.join_eq_bind] at h ⊢
    exact h
  have hQB_lt : ∀ {B : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded B →
      Q.join B < ∞ := by
    intro B hB
    rw [hQjoin_eq, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hfin hB.measure_lt_top
  constructor
  · intro B hB hBb
    have hbound : ∀ᶠ r : ℝ≥0 in atTop,
        (⨆ n : ℕ, clusterLaw ν Q n {μ | (r : ℝ≥0∞) < μ B}) ≤
          Q.join B / (r : ℝ≥0∞) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with r hr
      exact iSup_le fun n ↦ measure_clusterLaw_gt_le hν hcrit hinv hQ hfin n hB hr
    have hlim : Tendsto (fun r : ℝ≥0 ↦ Q.join B / (r : ℝ≥0∞)) atTop (𝓝 0) := by
      have hC : Q.join B ≠ ∞ := (hQB_lt hBb).ne
      have hr : Tendsto (fun r : ℝ≥0 ↦ (r : ℝ≥0∞)) atTop (𝓝 ∞) :=
        ENNReal.tendsto_coe_nhds_top.2 tendsto_id
      have hdiv := ENNReal.Tendsto.const_div (a := Q.join B) (b := ∞) hr (Or.inr hC)
      simpa using hdiv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ zero_le) hbound
  · intro B _ hBb
    refine le_antisymm ?_ zero_le
    refine iInf_le_of_le (closure B) ?_
    refine iInf_le_of_le hBb.isCompact_closure ?_
    have hdiff : B \ closure B = ∅ := Set.sdiff_eq_empty.mpr subset_closure
    simp [hdiff]

end Kallenberg.Internal.ParticleSystems
