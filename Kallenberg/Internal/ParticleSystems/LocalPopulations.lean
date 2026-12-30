/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.RegroupFamilies
public import Kallenberg.Internal.ParticleSystems.SpatialShift
import Kallenberg.Internal.ParticleSystems.FamilyMoments
import Kallenberg.Internal.PalmMeasures.InvariantBit
-- `import all` for the private `volume_isBoundedlyFinite`
import all Kallenberg.Internal.PalmMeasures.InvariantBit
import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
import Kallenberg.ErgodicTheory.ShiftInvariance
import Kallenberg.Measure.Localized
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Measure

/-! # Auxiliary results: Simultaneous local finiteness of unrestricted sums

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.StationaryClusters`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems.LocalPopulations

variable {d : ℕ} {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}

/-- The mean measure of the cluster of age `n` rooted at the origin has total mass one. -/
private lemma join_clusterIterate_zero_univ
    (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν) (n : ℕ) :
    (clusterIterate ν n 0).join Set.univ = 1 := by
  rw [Measure.join_apply MeasurableSet.univ]
  exact ((Kallenberg.Internal.ParticleSystems.clusterIterate_add hν hc).1 n).2.1 0

/-- The mean measure of the cluster of age `n` rooted at the origin is a probability measure. -/
private lemma isProbabilityMeasure_join_clusterIterate_zero
    (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν) (n : ℕ) :
    IsProbabilityMeasure ((clusterIterate ν n 0).join) :=
  ⟨join_clusterIterate_zero_univ hν hc n⟩

/-- The average over an initial population of the mean mass of the age-`n` clusters in a set is
given by integrating the translated mass of the origin cluster. -/
theorem average (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν) (hi : IsShiftInvariantCluster ν)
    (n : ℕ) (B : Set (EuclideanSpace ℝ (Fin d))) (hm : MeasurableSet B)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (hb : μ.IsBoundedlyFinite) :
    (∫⁻ x, (clusterIterate ν n x).join B ∂μ) =
      ∫⁻ y, μ {x | y + x ∈ B} ∂(clusterIterate ν n 0).join := by
  have : IsProbabilityMeasure ((clusterIterate ν n 0).join) :=
    isProbabilityMeasure_join_clusterIterate_zero hν hc n
  have : SigmaFinite μ := Measure.sigmaFinite_of_isBoundedlyFinite μ
  have : IsMarkovKernel ν := hν.isMarkovKernel
  have hshift : ∀ x, (clusterIterate ν n x).join B =
      (clusterIterate ν n 0).join {y | y + x ∈ B} := by
    intro x
    have hx : clusterIterate ν n x =
        (clusterIterate ν n 0).map (Measure.translate x) := by
      simpa using Kallenberg.Internal.ParticleSystems.SpatialShift.age hi n 0 x
    have hmeas_set : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | y + x ∈ B} :=
      (measurable_add_const x) hm
    calc
      (clusterIterate ν n x).join B
          = ∫⁻ m, m B ∂(clusterIterate ν n x) := Measure.join_apply hm
      _ = ∫⁻ m, m B ∂((clusterIterate ν n 0).map (Measure.translate x)) := by rw [hx]
      _ = ∫⁻ m, (Measure.translate x m) B ∂clusterIterate ν n 0 :=
            lintegral_map (Measure.measurable_coe hm) (Kallenberg.Internal.ErgodicTheory.measurable_translate x)
      _ = ∫⁻ m, m {y | y + x ∈ B} ∂clusterIterate ν n 0 := by
            refine lintegral_congr fun m ↦ ?_
            unfold Measure.translate
            rw [Measure.map_apply (measurable_add_const x) hm]
            rfl
      _ = (clusterIterate ν n 0).join {y | y + x ∈ B} :=
            (Measure.join_apply hmeas_set).symm
  let ν₀ : Measure (EuclideanSpace ℝ (Fin d)) := (clusterIterate ν n 0).join
  calc
    (∫⁻ x, (clusterIterate ν n x).join B ∂μ)
        = ∫⁻ x, ν₀ {y | y + x ∈ B} ∂μ := lintegral_congr hshift
    _ = ∫⁻ x, ∫⁻ y, ({y | y + x ∈ B} : Set (EuclideanSpace ℝ (Fin d))).indicator
          (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) y ∂ν₀ ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          exact (lintegral_indicator_one (measurable_add_const x hm)).symm
    _ = ∫⁻ y, ∫⁻ x, ({y | y + x ∈ B} : Set (EuclideanSpace ℝ (Fin d))).indicator
          (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) y ∂μ ∂ν₀ := by
          refine lintegral_lintegral_swap ?_
          have hset : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
              p.2 + p.1 ∈ B} := (measurable_snd.add measurable_fst) hm
          have hfun : Function.uncurry (fun x y : EuclideanSpace ℝ (Fin d) ↦
              ({y | y + x ∈ B} : Set (EuclideanSpace ℝ (Fin d))).indicator
                (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) y) =
              ({p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.2 + p.1 ∈ B} :
                Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).indicator
                (1 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) := by
            funext p
            simp [Function.uncurry, Set.indicator]
          rw [hfun]
          exact (measurable_const.indicator hset).aemeasurable
    _ = ∫⁻ y, μ {x | y + x ∈ B} ∂(clusterIterate ν n 0).join := by
          refine lintegral_congr fun y ↦ ?_
          have hmeas_set : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | y + x ∈ B} :=
            (measurable_const_add y) hm
          have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦
              ({y | y + x ∈ B} : Set (EuclideanSpace ℝ (Fin d))).indicator
                (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) y) =
              ({x | y + x ∈ B} : Set (EuclideanSpace ℝ (Fin d))).indicator
                (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) := by
            funext x
            simp [Set.indicator]
          rw [hfun]
          exact lintegral_indicator_one hmeas_set

/-- For a stationary point process, one generation of age-`n` clusters
preserves the mean measure. -/
theorem join (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν) (hi : IsShiftInvariantCluster ν)
    {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hQ : IsStationaryPointLaw Q) (n : ℕ) :
    (Q.bind (clusterStepKernel (clusterIterate ν n))).join = Q.join := by
  have : IsMarkovKernel ν := hν.isMarkovKernel
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  have hiter : IsClusterKernel (clusterIterate ν n) :=
    ((Kallenberg.Internal.ParticleSystems.clusterIterate_add hν hc).1 n).1
  have : IsMarkovKernel (clusterIterate ν n) := hiter.isMarkovKernel
  have hQjoin : Q.join =
      (Q.join (Kallenberg.euclideanCube 1)) • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have h := Kallenberg.bind_eq_smul_volume_of_isStationaryRandomMeasure hQ.isStationaryRandomMeasure
    simp only [Measure.join_eq_bind] at h ⊢
    exact h
  ext B hm
  have hf_meas : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      (clusterIterate ν n x).join B :=
    (Measure.measurable_coe hm).comp
      (Measure.measurable_join.comp (Kernel.measurable (clusterIterate ν n)))
  calc
    ((Q.bind (clusterStepKernel (clusterIterate ν n))).join) B
        = ∫⁻ m, m B ∂(Q.bind (clusterStepKernel (clusterIterate ν n))) :=
            Measure.join_apply hm
    _ = ∫⁻ μ, ∫⁻ m, m B ∂clusterStepKernel (clusterIterate ν n) μ ∂Q :=
          Measure.lintegral_bind (Kernel.aemeasurable _) (Measure.measurable_coe hm).aemeasurable
    _ = ∫⁻ μ, (clusterStepKernel (clusterIterate ν n) μ).join B ∂Q := by
          refine lintegral_congr_ae ?_
          filter_upwards with μ
          exact (Measure.join_apply hm).symm
    _ = ∫⁻ μ, ∫⁻ x, (clusterIterate ν n x).join B ∂μ ∂Q := by
          refine lintegral_congr_ae ?_
          filter_upwards [hQ.isPointProcess.ae_isPointMeasure] with μ hμ
          exact FamilyMoments.mean (ν := clusterIterate ν n) hμ hm
    _ = ∫⁻ x, (clusterIterate ν n x).join B ∂Q.join :=
          (Measure.lintegral_join hf_meas.aemeasurable).symm
    _ = ∫⁻ x, (clusterIterate ν n x).join B
          ∂((Q.join (Kallenberg.euclideanCube 1)) •
            (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
          exact congrArg (fun η : Measure (EuclideanSpace ℝ (Fin d)) ↦
            ∫⁻ x, (clusterIterate ν n x).join B ∂η) hQjoin
    _ = (Q.join (Kallenberg.euclideanCube 1)) *
          ∫⁻ x, (clusterIterate ν n x).join B ∂volume := by
          rw [lintegral_smul_measure]
          rfl
    _ = (Q.join (Kallenberg.euclideanCube 1)) *
          ∫⁻ y, volume {x | y + x ∈ B} ∂(clusterIterate ν n 0).join := by
          rw [average hν hc hi n B hm volume (Kallenberg.Internal.PalmMeasures.InvariantBit.volume_isBoundedlyFinite d)]
    _ = (Q.join (Kallenberg.euclideanCube 1)) * volume B := by
          congr 1
          calc
            ∫⁻ y, volume {x | y + x ∈ B} ∂(clusterIterate ν n 0).join
                = ∫⁻ _ : EuclideanSpace ℝ (Fin d), volume B
                    ∂(clusterIterate ν n 0).join := by
                      refine lintegral_congr fun y ↦ ?_
                      have hmp : MeasurePreserving
                          (fun x : EuclideanSpace ℝ (Fin d) => x + y) volume volume :=
                        measurePreserving_add_right volume y
                      calc
                        volume {x : EuclideanSpace ℝ (Fin d) | y + x ∈ B}
                            = volume ((fun x : EuclideanSpace ℝ (Fin d) => x + y) ⁻¹' B) := by
                                congr 1
                                ext x
                                simp [add_comm]
                        _ = (volume.map (fun x : EuclideanSpace ℝ (Fin d) => x + y)) B :=
                              (Measure.map_apply (measurable_add_const y) hm).symm
                        _ = volume B := by rw [hmp.map_eq]
            _ = volume B * (clusterIterate ν n 0).join Set.univ := lintegral_const _
            _ = volume B := by
                  rw [join_clusterIterate_zero_univ hν hc n, mul_one]
    _ = ((Q.join (Kallenberg.euclideanCube 1)) •
            (volume : Measure (EuclideanSpace ℝ (Fin d)))) B := by
          rw [Measure.smul_apply, smul_eq_mul]
    _ = Q.join B := by rw [← hQjoin]

/-- Almost surely, every generation obtained by replacing the points of the initial population by
independent clusters of age `n` is boundedly finite and consists of point measures. -/
theorem ae_generations_isBoundedlyFinite_and_isPointMeasure (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν) (hi : IsShiftInvariantCluster ν)
    {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hQ : IsStationaryPointLaw Q)
    (hf : Q.join (Kallenberg.euclideanCube 1) < ∞) :
    ∀ᵐ μ ∂Q, ∀ n,
      ((clusterStepKernel (clusterIterate ν n) μ).join).IsBoundedlyFinite ∧
        ∀ᵐ m ∂clusterStepKernel (clusterIterate ν n) μ, m.IsPointMeasure := by
  have : IsMarkovKernel ν := hν.isMarkovKernel
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  have hiter := (Kallenberg.Internal.ParticleSystems.clusterIterate_add hν hc).1
  have hQjoin_eq : Q.join =
      (Q.join (Kallenberg.euclideanCube 1)) • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have h := Kallenberg.bind_eq_smul_volume_of_isStationaryRandomMeasure hQ.isStationaryRandomMeasure
    simp only [Measure.join_eq_bind] at h ⊢
    exact h
  have hQjoin_bf : Q.join.IsBoundedlyFinite := by
    refine ⟨fun B hB ↦ ?_⟩
    rw [hQjoin_eq, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hf
      ((Kallenberg.Internal.PalmMeasures.InvariantBit.volume_isBoundedlyFinite d).measure_lt_top_of_isBounded hB)
  have hbound_seq : ∀ᵐ μ ∂Q, ∀ n k,
      (clusterStepKernel (clusterIterate ν n) μ).join
        (LocalizedSpace.seq (EuclideanSpace ℝ (Fin d)) k) < ∞ := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro k
    have hK_meas : Measurable fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦
        (clusterStepKernel (clusterIterate ν n) μ).join
          (LocalizedSpace.seq (EuclideanSpace ℝ (Fin d)) k) :=
      (Measure.measurable_coe (LocalizedSpace.measurableSet_seq k)).comp
        (Measure.measurable_join.comp
          (Kernel.measurable (clusterStepKernel (clusterIterate ν n))))
    refine ae_lt_top hK_meas ?_
    have hlin : ((Q.bind (clusterStepKernel (clusterIterate ν n))).join)
        (LocalizedSpace.seq (EuclideanSpace ℝ (Fin d)) k) =
        ∫⁻ μ, (clusterStepKernel (clusterIterate ν n) μ).join
          (LocalizedSpace.seq (EuclideanSpace ℝ (Fin d)) k) ∂Q := by
      calc
        ((Q.bind (clusterStepKernel (clusterIterate ν n))).join)
              (LocalizedSpace.seq (EuclideanSpace ℝ (Fin d)) k)
            = ∫⁻ m, m (LocalizedSpace.seq (EuclideanSpace ℝ (Fin d)) k)
                ∂(Q.bind (clusterStepKernel (clusterIterate ν n))) :=
                  Measure.join_apply (LocalizedSpace.measurableSet_seq k)
        _ = ∫⁻ μ, ∫⁻ m, m (LocalizedSpace.seq (EuclideanSpace ℝ (Fin d)) k)
                ∂clusterStepKernel (clusterIterate ν n) μ ∂Q :=
              Measure.lintegral_bind (Kernel.aemeasurable _)
                (Measure.measurable_coe (LocalizedSpace.measurableSet_seq k)).aemeasurable
        _ = ∫⁻ μ, (clusterStepKernel (clusterIterate ν n) μ).join
                (LocalizedSpace.seq (EuclideanSpace ℝ (Fin d)) k) ∂Q := by
              refine lintegral_congr fun μ ↦ ?_
              exact (Measure.join_apply (LocalizedSpace.measurableSet_seq k)).symm
    rw [← hlin, join hν hc hi hQ n]
    exact (hQjoin_bf.measure_lt_top_of_isBounded (LocalizedSpace.isBounded_seq k)).ne
  filter_upwards [hbound_seq, hQ.isPointProcess.ae_isPointMeasure] with μ hbound hpt
  intro n
  have hjoin_bf : ((clusterStepKernel (clusterIterate ν n) μ).join).IsBoundedlyFinite :=
    Measure.isBoundedlyFinite_iff_seq.2 fun k ↦ hbound n k
  refine ⟨hjoin_bf, ?_⟩
  have hbf_ae : ∀ᵐ m ∂clusterStepKernel (clusterIterate ν n) μ, m.IsBoundedlyFinite := by
    have hseq : ∀ᵐ m ∂clusterStepKernel (clusterIterate ν n) μ, ∀ k,
        m (LocalizedSpace.seq (EuclideanSpace ℝ (Fin d)) k) < ∞ := by
      rw [ae_all_iff]
      intro k
      refine ae_lt_top (Measure.measurable_coe (LocalizedSpace.measurableSet_seq k)) ?_
      rw [← Measure.join_apply (LocalizedSpace.measurableSet_seq k)]
      exact (hbound n k).ne
    filter_upwards [hseq] with m hm
    exact Measure.isBoundedlyFinite_iff_seq.2 hm
  filter_upwards [hbf_ae, FamilyMoments.points ((hiter n).1) hpt] with m hmbf hmpt
  exact hmpt hmbf

end Kallenberg.Internal.ParticleSystems.LocalPopulations
