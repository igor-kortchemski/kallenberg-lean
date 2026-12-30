/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.Dichotomy
public import Kallenberg.Internal.ParticleSystems.PalmLimits

/-! # Auxiliary results: Criteria on arbitrary Palm trees

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.PalmTrees`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

variable {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- [kallenberg2021], Theorem 30.25 (i): let `ν` be a critical, invariant cluster kernel on `ℝ^d`
with a Palm tree `(η_n)`, and `r > 0`. Then `ν` is stable iff `sup_n η_n B_0^r < ∞` almost surely.
-/
theorem isStableCluster_iff_ae_iSup_lt_top {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))} (hν : IsClusterKernel ν)
    (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) {η : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))} (hη : IsPalmTree ν η P) {r : ℝ}
    (hr : 0 < r) : IsStableCluster ν ↔ ∀ᵐ ω ∂P, ⨆ n, η n ω (Metric.ball 0 r) < ∞ := by
  have hLimits := PalmLimits.limits hν hcrit hη r
  obtain ⟨hProb, -, hlim_sup⟩ := hLimits
  have hZ_meas : Measurable (fun ω => ⨆ n, η n ω (Metric.ball 0 r)) :=
    Measurable.iSup fun n => (Measure.measurable_coe measurableSet_ball).comp (hη.measurable n)
  have hZle_meas : ∀ k : ℕ, MeasurableSet {ω | (⨆ n, η n ω (Metric.ball 0 r)) ≤ (k : ℝ≥0∞)} :=
    fun k => measurableSet_le hZ_meas measurable_const
  have hZlt_meas : MeasurableSet {ω | (⨆ n, η n ω (Metric.ball 0 r)) < ∞} := by
    have hEq : {ω | (⨆ n, η n ω (Metric.ball 0 r)) < ∞} =
        ⋃ k : ℕ, {ω | (⨆ n, η n ω (Metric.ball 0 r)) ≤ (k : ℝ≥0∞)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hlt
        obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (ne_of_lt hlt)
        exact ⟨k, le_of_lt hk⟩
      · rintro ⟨k, hk⟩
        exact lt_of_le_of_lt hk (ENNReal.natCast_lt_top k)
    rw [hEq]
    exact MeasurableSet.iUnion hZle_meas
  have hlim_sup' : Tendsto (fun k : ℕ => ⨅ n : ℕ,
      ∫⁻ χ, χ.sparsePart r k Set.univ ∂clusterIterate ν (n + 1) 0) atTop
      (𝓝 (P {ω | (⨆ n, η n ω (Metric.ball 0 r)) < ∞})) := hlim_sup
  have hstable_iff_prob : IsStableCluster ν ↔
      P {ω | (⨆ n, η n ω (Metric.ball 0 r)) < ∞} = 1 := by
    rw [isStableCluster_iff_tendsto_iInf_sparsePart hν hcrit hinv hr]
    constructor
    · intro h
      exact (tendsto_nhds_unique h hlim_sup').symm
    · intro h
      rw [← h]
      exact hlim_sup'
  have hProbP : IsProbabilityMeasure P := hProb
  exact hstable_iff_prob.trans (mem_ae_iff_prob_eq_one hZlt_meas).symm

/-- [kallenberg2021], Theorem 30.25 (ii): in the situation of `isStableCluster_iff_ae_iSup_lt_top`,
`ν` is unstable iff `η_n B_0^r → ∞` almost surely. -/
theorem not_isStableCluster_iff_ae_tendsto_top {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))} (hν : IsClusterKernel ν)
    (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) {η : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))} (hη : IsPalmTree ν η P) {r : ℝ}
    (hr : 0 < r) : ¬ IsStableCluster ν ↔ ∀ᵐ ω ∂P, Tendsto (fun n ↦ η n ω (Metric.ball 0 r)) atTop (𝓝 ∞) := by
  have hLimits := PalmLimits.limits hν hcrit hη r
  have hlim_k := hLimits.2.1
  have hzero_iff : (∀ k : ℕ, P {ω | (⨆ n, η n ω (Metric.ball 0 r)) ≤ (k : ℝ≥0∞)} = 0) ↔
      ∀ᵐ ω ∂P, (⨆ n, η n ω (Metric.ball 0 r)) = ∞ := by
    constructor
    · intro hk
      rw [ae_iff]
      have hUnion : {ω | ¬ (⨆ n, η n ω (Metric.ball 0 r)) = ∞} =
          ⋃ k : ℕ, {ω | (⨆ n, η n ω (Metric.ball 0 r)) ≤ (k : ℝ≥0∞)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · intro hne
          obtain ⟨k, hk'⟩ := ENNReal.exists_nat_gt hne
          exact ⟨k, le_of_lt hk'⟩
        · rintro ⟨k, hk'⟩
          exact (lt_of_le_of_lt hk' (ENNReal.natCast_lt_top k)).ne
      rw [hUnion]
      exact measure_iUnion_null hk
    · intro hae
      rw [ae_iff] at hae
      intro k
      refine measure_mono_null ?_ hae
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact (lt_of_le_of_lt hω (ENNReal.natCast_lt_top k)).ne
  have hlim_k' : ∀ k : ℕ, Tendsto (fun n : ℕ =>
      ∫⁻ χ, χ.sparsePart r k Set.univ ∂clusterIterate ν n 0) atTop
      (𝓝 (P {ω | (⨆ n, η n ω (Metric.ball 0 r)) ≤ (k : ℝ≥0∞)})) := by
    intro k
    simpa only [PalmLimits.truncatedMean] using hlim_k k
  have hzero_equiv : (∀ k : ℕ, Tendsto (fun n : ℕ =>
      ∫⁻ χ, χ.sparsePart r k Set.univ ∂clusterIterate ν n 0) atTop (𝓝 0)) ↔
      ∀ k : ℕ, P {ω | (⨆ n, η n ω (Metric.ball 0 r)) ≤ (k : ℝ≥0∞)} = 0 := by
    constructor
    · intro h0 k
      exact (tendsto_nhds_unique (h0 k) (hlim_k' k)).symm
    · intro hp k
      rw [← hp k]
      exact hlim_k' k
  have hmono : ∀ᵐ ω ∂P, Monotone (fun n => η n ω (Metric.ball 0 r)) := by
    filter_upwards [hη.ae_monotone] with ω hmon m n hmn
    exact Measure.le_iff.1 (hmon hmn) (Metric.ball 0 r) measurableSet_ball
  have hZ_iff_tend : ∀ᵐ ω ∂P,
      ((⨆ n, η n ω (Metric.ball 0 r)) = ∞ ↔
        Tendsto (fun n => η n ω (Metric.ball 0 r)) atTop (𝓝 ∞)) := by
    filter_upwards [hmono] with ω hmonoω
    have hsup : Tendsto (fun n => η n ω (Metric.ball 0 r)) atTop
        (𝓝 (⨆ n, η n ω (Metric.ball 0 r))) := tendsto_atTop_iSup hmonoω
    constructor
    · intro hZ
      exact hZ ▸ hsup
    · intro ht
      exact tendsto_nhds_unique hsup ht
  rw [not_isStableCluster_iff_tendsto_sparsePart hν hcrit hinv hr, hzero_equiv, hzero_iff]
  constructor
  · intro hae
    filter_upwards [hae, hZ_iff_tend] with ω hω hiff
    exact hiff.1 hω
  · intro hae
    filter_upwards [hae, hZ_iff_tend] with ω hω hiff
    exact hiff.2 hω

end Kallenberg.Internal.ParticleSystems
