/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.HitDecay
-- `import all` for the private `measurableSet_hitBall`, `measure_translate_ball`, `measurable_measureTranslate`
import all Kallenberg.Internal.ParticleSystems.HitDecay
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.Internal.PointProcesses.PointMeasure
import Kallenberg.ErgodicTheory.ShiftInvariance
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.ProductMeasure

/-! # Auxiliary results: Hitting counts under conditional marking

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ClusterStability`: the mean
number of hitting clusters, its monotonicity and the dichotomy for its limit. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

section HitCounts

variable {d : ℕ}
  {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}

/-- A transform kernel evaluates the mass of the hitting set, averaged over the parent point
measure, as the integral of the one-particle hit probability. -/
private lemma transformKernel_lintegral_hitBall {κ : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}
    [IsMarkovKernel κ] {x : Measure (EuclideanSpace ℝ (Fin d))}
    (hbf : x.IsBoundedlyFinite) (hpt : x.IsPointMeasure) (r : ℝ) :
    ∫⁻ z, z {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball 0 r)}
        ∂(transformKernel κ x) =
      ∫⁻ y, κ y {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball 0 r)} ∂x := by
  classical
  let B : Set (Measure (EuclideanSpace ℝ (Fin d))) :=
    {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball 0 r)}
  have hB : MeasurableSet B := measurableSet_hitBall 0 r
  obtain ⟨ι, hι, s, hs⟩ :=
    Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hbf hpt
  have hcount : Countable ι := hι
  have hbf_sum : (Measure.sum fun i ↦ Measure.dirac (s i)).IsBoundedlyFinite := by
    rw [hs]; exact hbf
  have hTK : transformKernel κ (Measure.sum fun i ↦ Measure.dirac (s i)) = transformLaw s κ :=
    (isTransformKernel_transformKernel κ).1.apply_sum_dirac ι s hbf_sum
  have hmeas_dirac : Measurable fun μ : Measure (EuclideanSpace ℝ (Fin d)) =>
      (Measure.dirac μ) B :=
    (Measure.measurable_coe hB).comp Measure.measurable_dirac
  have hmeas_sum : Measurable fun t : ι → Measure (EuclideanSpace ℝ (Fin d)) =>
      Measure.sum fun i ↦ Measure.dirac (t i) :=
    Kallenberg.Internal.PointProcesses.measurable_sum_dirac
  have hstep (i : ι) :
      ∫⁻ t : ι → Measure (EuclideanSpace ℝ (Fin d)), (Measure.dirac (t i)) B
          ∂(Measure.infinitePi fun j ↦ κ (s j)) = κ (s i) B := by
    calc ∫⁻ t : ι → Measure (EuclideanSpace ℝ (Fin d)), (Measure.dirac (t i)) B
            ∂(Measure.infinitePi fun j ↦ κ (s j))
        = ∫⁻ μ : Measure (EuclideanSpace ℝ (Fin d)), (Measure.dirac μ) B
            ∂((Measure.infinitePi fun j ↦ κ (s j)).map fun t => t i) :=
            (lintegral_map hmeas_dirac (measurable_pi_apply i)).symm
      _ = ∫⁻ μ : Measure (EuclideanSpace ℝ (Fin d)), (Measure.dirac μ) B ∂(κ (s i)) := by
            rw [Measure.infinitePi_map_eval]
      _ = ∫⁻ μ : Measure (EuclideanSpace ℝ (Fin d)), B.indicator (1 : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) μ
            ∂(κ (s i)) := by
            refine lintegral_congr fun μ => ?_
            exact Measure.dirac_apply' μ hB
      _ = κ (s i) B := by
            exact lintegral_indicator_one (μ := κ (s i)) hB
  have hsum_eq : ∀ t : ι → Measure (EuclideanSpace ℝ (Fin d)),
      (Measure.sum fun i ↦ Measure.dirac (t i)) B = ∑' i, (Measure.dirac (t i)) B :=
    fun t => Measure.sum_apply _ hB
  have hmeas_eval (i : ι) : AEMeasurable
      (fun t : ι → Measure (EuclideanSpace ℝ (Fin d)) => (Measure.dirac (t i)) B)
      (Measure.infinitePi fun j ↦ κ (s j)) :=
    (hmeas_dirac.comp (measurable_pi_apply i)).aemeasurable
  rw [← hs]
  calc ∫⁻ z, z B ∂(transformKernel κ (Measure.sum fun i ↦ Measure.dirac (s i)))
      = ∫⁻ z, z B ∂(transformLaw s κ) := by rw [hTK]
    _ = ∫⁻ t : ι → Measure (EuclideanSpace ℝ (Fin d)),
          (Measure.sum fun i ↦ Measure.dirac (t i)) B
          ∂(Measure.infinitePi fun i ↦ κ (s i)) := by
          rw [transformLaw]
          exact lintegral_map (Measure.measurable_coe hB) hmeas_sum
    _ = ∫⁻ t : ι → Measure (EuclideanSpace ℝ (Fin d)),
          ∑' i, (Measure.dirac (t i)) B
          ∂(Measure.infinitePi fun i ↦ κ (s i)) := by
          simp_rw [hsum_eq]
    _ = ∑' i, ∫⁻ t : ι → Measure (EuclideanSpace ℝ (Fin d)),
          (Measure.dirac (t i)) B ∂(Measure.infinitePi fun j ↦ κ (s j)) :=
          lintegral_tsum hmeas_eval
    _ = ∑' i, κ (s i) B := by
          exact tsum_congr hstep
    _ = ∫⁻ y, κ y B ∂(Measure.sum fun i ↦ Measure.dirac (s i)) := by
          rw [lintegral_sum_measure]
          refine tsum_congr fun i => ?_
          exact (lintegral_dirac' (s i)
            ((Measure.measurable_coe hB).comp (Kernel.measurable κ))).symm

private lemma clusterIterate_zero_hitIntegral (hν : IsClusterKernel ν) (r : ℝ) :
    clusterHitIntegral ν 0 r = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := by
  have : IsMarkovKernel ν := hν.isMarkovKernel
  unfold clusterHitIntegral
  rw [(clusterIterate_zero_and_one ν).1 0]
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin d),
      (Measure.dirac (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))))
          {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball x r)} =
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) x := by
    intro x
    rw [Measure.dirac_apply' _ (measurableSet_hitBall x r)]
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r
    · have hmem : Measure.dirac (0 : EuclideanSpace ℝ (Fin d)) ∈
          {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball x r)} := by
        simp only [Set.mem_ofPred_eq]
        rw [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet]
        have h0x : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball x r := by
          rw [Metric.mem_ball, dist_comm]
          exact Metric.mem_ball.mp hx
        simp [h0x]
      simp [hmem, hx]
    · have hnot : Measure.dirac (0 : EuclideanSpace ℝ (Fin d)) ∉
          {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball x r)} := by
        simp only [Set.mem_ofPred_eq, not_lt]
        rw [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet]
        have h0x : (0 : EuclideanSpace ℝ (Fin d)) ∉ Metric.ball x r := by
          simpa [Metric.mem_ball, dist_comm] using hx
        simp [h0x]
      simp [hnot, hx]
  simp_rw [hpoint]
  exact lintegral_indicator_one Metric.isOpen_ball.measurableSet

/-- [kallenberg2021], formula (7) of Chapter 30: the mean number of clusters of age `n` charging
the ball `B_0^r` is the intensity times `clusterHitIntegral ν n r`, and the latter is finite. -/
theorem lintegral_hittingClusters_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (hν : IsClusterKernel ν)
    (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hξ : IsPointProcess ξ P)
    (hst : IsStationaryRandomMeasure ξ P) (hfin : P.bind ξ (euclideanCube 1) < ∞) {n : ℕ} {Z : Ω → Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hZ : HasCondDistrib Z ξ (transformKernel (clusterIterate ν n)) P) (r : ℝ) :
    ∫⁻ ω, Z ω {μ | 0 < μ (Metric.ball 0 r)} ∂P = P.bind ξ (euclideanCube 1) * clusterHitIntegral ν n r ∧ clusterHitIntegral ν n r < ∞ := by
  have _ : P.bind ξ (euclideanCube 1) < ∞ := hfin
  let B : Set (Measure (EuclideanSpace ℝ (Fin d))) :=
    {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball 0 r)}
  have hB : MeasurableSet B := measurableSet_hitBall 0 r
  let κ : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d))) := clusterIterate ν n
  have hκ : IsMarkovKernel κ := ((clusterIterate_add hν hcrit).1 n).1.isMarkovKernel
  have hTK : IsMarkovKernel (transformKernel κ) :=
    (isTransformKernel_transformKernel κ).1.isMarkovKernel
  have hf : Measurable fun p : Measure (EuclideanSpace ℝ (Fin d)) ×
      Measure (Measure (EuclideanSpace ℝ (Fin d))) => p.2 B :=
    (Measure.measurable_coe hB).comp measurable_snd
  have hξZ : AEMeasurable (fun ω => (ξ ω, Z ω)) P :=
    hξ.measurable.aemeasurable.prodMk hZ.aemeasurable_snd
  have hjoint : Measure.map (fun ω => (ξ ω, Z ω)) P =
      (P.map ξ) ⊗ₘ transformKernel κ := hZ.map_eq
  have hbf_ae : ∀ᵐ x ∂(P.map ξ), x.IsBoundedlyFinite :=
    (ae_map_iff hξ.measurable.aemeasurable
      BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite).2 hξ.ae_isBoundedlyFinite
  have hpt_ae : ∀ᵐ x ∂(P.map ξ), x.IsPointMeasure :=
    (ae_map_iff hξ.measurable.aemeasurable
      Kallenberg.Internal.PointProcesses.measurableSet_isPointMeasure).2 hξ.ae_isPointMeasure
  have hg : Measurable fun y : EuclideanSpace ℝ (Fin d) => κ y B :=
    (Measure.measurable_coe hB).comp (Kernel.measurable κ)
  have hglin : Measurable fun x : Measure (EuclideanSpace ℝ (Fin d)) => ∫⁻ y, κ y B ∂x :=
    Measure.measurable_lintegral hg
  have : IsMarkovKernel ν := hν.isMarkovKernel
  have hshift : IsShiftInvariantCluster κ := SpatialShift.age hinv n
  have hshift_int : ∫⁻ y, κ y B ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) =
      clusterHitIntegral ν n r := by
    have hpt_y : ∀ y : EuclideanSpace ℝ (Fin d),
        κ y B = (κ 0) {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball (-y) r)} := by
      intro y
      have hy : κ y = (κ 0).map (Measure.translate y) := by
        simpa using hshift 0 y
      rw [hy, Measure.map_apply (measurable_measureTranslate y) hB]
      congr 1
      ext μ
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, B]
      rw [measure_translate_ball, zero_sub]
    calc ∫⁻ y, κ y B ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))
        = ∫⁻ y, (κ 0) {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball (-y) r)}
            ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
            exact lintegral_congr hpt_y
      _ = ∫⁻ y, (κ 0) {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball y r)}
            ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
            exact lintegral_neg_eq_self
              (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
              (f := fun z : EuclideanSpace ℝ (Fin d) =>
                (κ 0) {μ : Measure (EuclideanSpace ℝ (Fin d)) | 0 < μ (Metric.ball z r)})
      _ = clusterHitIntegral ν n r := rfl
  have hmain : ∫⁻ ω, Z ω B ∂P =
      P.bind ξ (euclideanCube 1) * clusterHitIntegral ν n r := by
    calc ∫⁻ ω, Z ω B ∂P
        = ∫⁻ ω, (fun p : Measure (EuclideanSpace ℝ (Fin d)) ×
              Measure (Measure (EuclideanSpace ℝ (Fin d))) => p.2 B) (ξ ω, Z ω) ∂P := rfl
      _ = ∫⁻ p, p.2 B ∂(Measure.map (fun ω => (ξ ω, Z ω)) P) :=
            (lintegral_map' hf.aemeasurable hξZ).symm
      _ = ∫⁻ p, p.2 B ∂((P.map ξ) ⊗ₘ transformKernel κ) := by rw [hjoint]
      _ = ∫⁻ x, ∫⁻ z, z B ∂(transformKernel κ x) ∂(P.map ξ) :=
            Measure.lintegral_compProd (μ := P.map ξ) (κ := transformKernel κ) hf
      _ = ∫⁻ x, ∫⁻ y, κ y B ∂x ∂(P.map ξ) := by
            refine lintegral_congr_ae ?_
            filter_upwards [hbf_ae, hpt_ae] with x hbf hpt
            exact transformKernel_lintegral_hitBall hbf hpt r
      _ = ∫⁻ ω, ∫⁻ y, κ y B ∂(ξ ω) ∂P := by
            rw [lintegral_map hglin hξ.measurable]
      _ = ∫⁻ y, κ y B ∂(P.bind ξ) := by
            exact (Measure.lintegral_bind hξ.measurable.aemeasurable hg.aemeasurable).symm
      _ = P.bind ξ (euclideanCube 1) * clusterHitIntegral ν n r := by
            conv_lhs => rw [Kallenberg.bind_eq_smul_volume_of_isStationaryRandomMeasure hst]
            rw [lintegral_smul_measure, hshift_int, smul_eq_mul]
  refine ⟨hmain, ?_⟩
  have hanti : Antitone fun m ↦ clusterHitIntegral ν m r :=
    antitone_clusterHitIntegral hν hcrit hinv r
  have hle : clusterHitIntegral ν n r ≤ clusterHitIntegral ν 0 r := hanti (Nat.zero_le n)
  rw [clusterIterate_zero_hitIntegral hν r] at hle
  exact lt_of_le_of_lt hle measure_ball_lt_top

/-- [kallenberg2021], Lemma 30.21: the mean number of clusters of age `n` charging the ball `B_0^r`
is non-increasing in `n`, and its limit is zero for all `r > 0` or positive for all `r > 0`. -/
theorem antitone_lintegral_hittingClusters {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (hν : IsClusterKernel ν)
    (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hξ : IsPointProcess ξ P)
    (hst : IsStationaryRandomMeasure ξ P) (hfin : P.bind ξ (euclideanCube 1) < ∞) {Z : ℕ → Ω → Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hZ : ∀ n, HasCondDistrib (Z n) ξ (transformKernel (clusterIterate ν n)) P) :
    (∀ r : ℝ, Antitone fun n ↦ ∫⁻ ω, Z n ω {μ | 0 < μ (Metric.ball 0 r)} ∂P) ∧
      ((∀ r : ℝ, 0 < r → Tendsto (fun n ↦ ∫⁻ ω, Z n ω {μ | 0 < μ (Metric.ball 0 r)} ∂P) atTop (𝓝 0)) ∨
        ∀ r : ℝ, 0 < r → ∃ l : ℝ≥0∞, 0 < l ∧ Tendsto (fun n ↦ ∫⁻ ω, Z n ω {μ | 0 < μ (Metric.ball 0 r)} ∂P) atTop (𝓝 l)) := by
  have heq : ∀ (n : ℕ) (r : ℝ),
      ∫⁻ ω, Z n ω {μ | 0 < μ (Metric.ball 0 r)} ∂P =
        P.bind ξ (euclideanCube 1) * clusterHitIntegral ν n r :=
    fun n r => (lintegral_hittingClusters_eq hν hcrit hinv hξ hst hfin (hZ n) r).1
  let c : ℝ≥0∞ := P.bind ξ (euclideanCube 1)
  constructor
  · intro r a b hab
    dsimp only
    rw [heq b r, heq a r]
    gcongr
    exact antitone_clusterHitIntegral hν hcrit hinv r hab
  · by_cases hc0 : c = 0
    · left
      intro r _
      have hzero : ∀ n, ∫⁻ ω, Z n ω {μ | 0 < μ (Metric.ball 0 r)} ∂P = 0 := by
        intro n
        rw [heq n r]
        simp [c, hc0]
      simp_rw [hzero]
      exact tendsto_const_nhds
    · have hcfin : c ≠ ∞ := ne_of_lt hfin
      rcases clusterHitLimit_eq_zero_or_pos hν hcrit hinv with hzero | hpos
      · left
        intro r hr
        have ht := ENNReal.Tendsto.const_mul (a := c)
          (hm := tendsto_clusterHitIntegral hν hcrit hinv r) (Or.inr hcfin)
        rw [hzero r hr, mul_zero] at ht
        have heqfun : (fun n ↦ ∫⁻ ω, Z n ω {μ | 0 < μ (Metric.ball 0 r)} ∂P) =
            fun n => c * clusterHitIntegral ν n r := funext fun n => heq n r
        rw [heqfun] at *
        exact ht
      · right
        intro r hr
        refine ⟨c * clusterHitLimit ν r, ?_, ?_⟩
        · have hLne : clusterHitLimit ν r ≠ 0 := ne_of_gt (hpos r hr)
          exact pos_iff_ne_zero.mpr (mul_ne_zero hc0 hLne)
        · have ht := ENNReal.Tendsto.const_mul (a := c)
            (hm := tendsto_clusterHitIntegral hν hcrit hinv r) (Or.inr hcfin)
          have heqfun : (fun n ↦ ∫⁻ ω, Z n ω {μ | 0 < μ (Metric.ball 0 r)} ∂P) =
              fun n => c * clusterHitIntegral ν n r := funext fun n => heq n r
          rw [heqfun] at *
          exact ht

end HitCounts

end Kallenberg.Internal.ParticleSystems
