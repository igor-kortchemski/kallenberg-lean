/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.ClusterMarks
import Kallenberg.Internal.PointProcesses.PointMeasure
-- `import all` for the private `measurable_measure_sum`
import all Kallenberg.Internal.PointProcesses.AtomicMarkMeasure
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Auxiliary results: Mean measure and support of independent sums

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ClusterProcesses`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems.FamilyMoments

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
  {ν : Kernel S (Measure S)}

/-- The mean measure of one generation from a point measure is the integral of the offspring mean
measures. -/
theorem mean [IsMarkovKernel ν] {μ : Measure S} (hp : μ.IsPointMeasure) {B : Set S}
    (hB : MeasurableSet B) :
    (clusterStepKernel ν μ).join B = ∫⁻ s, (ν s).join B ∂μ := by
  obtain ⟨ι, hcnt, x, hx⟩ :=
    Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure
      (Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hp) hp
  let : Countable ι := hcnt
  have hbf : (Measure.sum fun i => Measure.dirac (x i)).IsBoundedlyFinite := by
    rw [hx]
    exact Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hp
  have hmeas_join : Measurable fun s : S => (ν s).join B := by
    simp_rw [Measure.join_apply hB]
    exact (Measure.measurable_lintegral (Measure.measurable_coe hB)).comp ν.measurable
  rw [← hx, Kallenberg.Internal.ParticleSystems.clusterStepKernel_sum_dirac ν hbf, Measure.join_apply hB,
    lintegral_map (Measure.measurable_coe hB)
      (Kallenberg.Internal.PointProcesses.measurable_measure_sum fun i => measurable_pi_apply i),
    lintegral_sum_measure]
  simp_rw [Measure.sum_apply _ hB]
  rw [lintegral_tsum (β := ι) (μ := Measure.infinitePi fun i => ν (x i))
    (f := fun i (a : ι → Measure S) => (a i) B)
    (fun i => ((Measure.measurable_coe hB).comp (measurable_pi_apply i)).aemeasurable)]
  refine tsum_congr fun i => ?_
  rw [← lintegral_map (Measure.measurable_coe hB) (measurable_pi_apply i),
    Measure.infinitePi_map_eval, ← Measure.join_apply hB, lintegral_dirac' (x i) hmeas_join]

/-- The points of one generation from a point measure are almost surely a point measure whenever
they are finite on bounded sets. -/
theorem points (hν : IsClusterKernel ν) {μ : Measure S} (hp : μ.IsPointMeasure) :
    ∀ᵐ m ∂clusterStepKernel ν μ, m.IsBoundedlyFinite → m.IsPointMeasure := by
  have : IsMarkovKernel ν := hν.isMarkovKernel
  obtain ⟨ι, hcnt, x, hx⟩ :=
    Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure
      (Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hp) hp
  let : Countable ι := hcnt
  have hbf : (Measure.sum fun i => Measure.dirac (x i)).IsBoundedlyFinite := by
    rw [hx]
    exact Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hp
  have himp : MeasurableSet {m : Measure S | m.IsBoundedlyFinite → m.IsPointMeasure} := by
    have hset : {m : Measure S | m.IsBoundedlyFinite → m.IsPointMeasure} =
        {m : Measure S | ¬ m.IsBoundedlyFinite} ∪ {m : Measure S | m.IsPointMeasure} := by
      ext m
      simp [imp_iff_not_or]
    rw [hset]
    exact BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.compl.union
      Kallenberg.Internal.PointProcesses.measurableSet_isPointMeasure
  rw [← hx, Kallenberg.Internal.ParticleSystems.clusterStepKernel_sum_dirac ν hbf,
    ae_map_iff (Kallenberg.Internal.PointProcesses.measurable_measure_sum fun i => measurable_pi_apply i).aemeasurable himp]
  have hbf_coord : ∀ᵐ χ ∂Measure.infinitePi (fun i => ν (x i)), ∀ i, (χ i).IsBoundedlyFinite := by
    rw [ae_all_iff]
    intro i
    have h := hν.ae_isBoundedlyFinite (x i)
    rw [← Measure.infinitePi_map_eval (μ := fun i => ν (x i)) i] at h
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable
      BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite).1 h
  have hpt_coord : ∀ᵐ χ ∂Measure.infinitePi (fun i => ν (x i)), ∀ i, (χ i).IsPointMeasure := by
    rw [ae_all_iff]
    intro i
    have h := hν.ae_isPointMeasure (x i)
    rw [← Measure.infinitePi_map_eval (μ := fun i => ν (x i)) i] at h
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable
      Kallenberg.Internal.PointProcesses.measurableSet_isPointMeasure).1 h
  filter_upwards [hbf_coord, hpt_coord] with χ hbf_i hpt_i hbf_sum
  choose κ hκ_cnt t ht using fun i =>
    Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure (hbf_i i) (hpt_i i)
  have : ∀ i, Countable (κ i) := hκ_cnt
  have hflat : Measure.sum χ =
      Measure.sum (fun p : Σ i, κ i => Measure.dirac (t p.1 p.2)) := by
    ext B hB
    rw [Measure.sum_apply _ hB]
    calc
      ∑' i, (χ i) B = ∑' i, (Measure.sum fun j => Measure.dirac (t i j)) B := by
        refine tsum_congr fun i => ?_
        rw [ht i]
      _ = ∑' i, ∑' j, (Measure.dirac (t i j)) B := by
        simp_rw [Measure.sum_apply _ hB]
      _ = ∑' p : Σ i, κ i, (Measure.dirac (t p.1 p.2)) B := by
        rw [← ENNReal.tsum_sigma (fun i j => (Measure.dirac (t i j)) B)]
      _ = (Measure.sum (fun p : Σ i, κ i => Measure.dirac (t p.1 p.2))) B := by
        rw [Measure.sum_apply _ hB]
  have hbf_flat :
      (Measure.sum (fun p : Σ i, κ i => Measure.dirac (t p.1 p.2))).IsBoundedlyFinite := by
    rw [← hflat]
    exact hbf_sum
  rw [hflat]
  exact Kallenberg.Internal.PointProcesses.isPointMeasure_sum_dirac (fun p : Σ i, κ i => t p.1 p.2) hbf_flat

/-- Starting from a finite point measure, one generation is almost surely a finite point measure
when the offspring is almost surely finite. -/
theorem finiteStep (hν : IsClusterKernel ν) (hf : ∀ s, ∀ᵐ m ∂ν s, IsFiniteMeasure m)
    {μ : Measure S} [IsFiniteMeasure μ] (hp : μ.IsPointMeasure) :
    ∀ᵐ m ∂clusterStepKernel ν μ, IsFiniteMeasure m ∧ m.IsPointMeasure := by
  have : IsMarkovKernel ν := hν.isMarkovKernel
  obtain ⟨ι, hcnt, x, hx⟩ :=
    Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure
      (Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hp) hp
  let : Countable ι := hcnt
  have hbf : (Measure.sum fun i => Measure.dirac (x i)).IsBoundedlyFinite := by
    rw [hx]
    exact Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hp
  have hfin_encard : ({i | x i ∈ (Set.univ : Set S)} : Set ι).encard < ⊤ := by
    rw [← ENat.toENNReal_lt_top,
      ← Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard x MeasurableSet.univ, hx]
    exact measure_lt_top μ Set.univ
  have hfin_univ : (Set.univ : Set ι).Finite := by
    simpa using Set.encard_lt_top_iff.mp hfin_encard
  have : Finite ι := Set.finite_univ_iff.mp hfin_univ
  let : Fintype ι := Fintype.ofFinite ι
  have hfin_sum : ∀ᵐ m ∂clusterStepKernel ν (Measure.sum fun i => Measure.dirac (x i)),
      IsFiniteMeasure m := by
    rw [Kallenberg.Internal.ParticleSystems.clusterStepKernel_sum_dirac ν hbf,
      ae_map_iff (Kallenberg.Internal.PointProcesses.measurable_measure_sum fun i => measurable_pi_apply i).aemeasurable
        FiniteMeasure.measurableSet_isFiniteMeasure]
    have hcoord : ∀ i, ∀ᵐ χ ∂Measure.infinitePi (fun i => ν (x i)),
        IsFiniteMeasure (χ i) := by
      intro i
      have h := hf (x i)
      rw [← Measure.infinitePi_map_eval (μ := fun i => ν (x i)) i] at h
      exact (ae_map_iff (measurable_pi_apply i).aemeasurable
        FiniteMeasure.measurableSet_isFiniteMeasure).1 h
    filter_upwards [ae_all_iff.2 hcoord] with χ hχ
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun i _ => (hχ i).measure_univ_lt_top
  rw [hx] at hfin_sum
  filter_upwards [hfin_sum, points hν hp] with m hmfin hmpt
  refine ⟨hmfin, hmpt ?_⟩
  have : IsFiniteMeasure m := hmfin
  exact inferInstance

end Kallenberg.Internal.ParticleSystems.FamilyMoments
