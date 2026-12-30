/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.ClusterVersions
public import Kallenberg.Internal.ParticleSystems.LocalPopulations
public import Kallenberg.Internal.ParticleSystems.SpatialShift
public import Kallenberg.Internal.ParticleSystems.StationaryLaws

/-! # Stationary cluster processes

[kallenberg2021], 30.20. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u

/-! ### Definitions: Palm laws of a cluster, Palm trees -/

namespace Kallenberg

/-! ### Checks: one generation, iterates, branching processes -/

section StationaryClusters

variable {d : ℕ} {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}

/-- [kallenberg2021], before Theorem 30.20: if the cluster kernel is shift invariant and the initial
population is stationary, the whole branching process is stationary under the shifts of the space.
-/
theorem identDistrib_translate_of_isClusterProcess {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [IsMarkovKernel ν]
    (hinv : IsShiftInvariantCluster ν) {ξ : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))} {𝓕 : Filtration ℕ m} (hξ : IsClusterProcess ν ξ 𝓕 P)
    (h0 : IsStationaryRandomMeasure (ξ 0) P) (x : EuclideanSpace ℝ (Fin d)) :
    IdentDistrib (fun ω n ↦ (ξ n ω).translate x) (fun ω n ↦ ξ n ω) P P := by
  exact Kallenberg.Internal.ParticleSystems.identDistrib_translate_of_isClusterProcess hinv hξ h0 x

/-- [kallenberg2021], before Theorem 30.20: for a critical, invariant cluster kernel and a
stationary point process with finite intensity, every generation is a stationary point process, with
the same intensity, and the sequence of the generations is vaguely tight. So limits along
subsequences exist in `IsStableCluster`. -/
theorem join_clusterLaw_eq_and_isVaguelyTight (hν : IsClusterKernel ν) (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν)
    {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hQ : IsStationaryPointLaw Q) (hfin : Q.join (euclideanCube 1) < ∞) :
    (∀ n, IsStationaryPointLaw (clusterLaw ν Q n) ∧ (clusterLaw ν Q n).join = Q.join) ∧ IsVaguelyTight (fun _ μ ↦ μ) (clusterLaw ν Q) := by
  exact Kallenberg.Internal.ParticleSystems.join_clusterLaw_eq_and_isVaguelyTight hν hcrit hinv hQ hfin

/-- Check of `clusterLaw`, for populations that can be infinite: in the same situation, the
generation `n` consists of independent clusters of age `n`, rooted at the points of the initial
population. This holds for almost every initial population, and so for the laws. -/
theorem clusterLaw_eq_bind_clusterStepKernel_clusterIterate (hν : IsClusterKernel ν) (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν)
    {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hQ : IsStationaryPointLaw Q) (hfin : Q.join (euclideanCube 1) < ∞) (n : ℕ) :
    (∀ᵐ μ ∂Q, (clusterStepKernel ν ^ n) μ = clusterStepKernel (clusterIterate ν n) μ) ∧
      clusterLaw ν Q n = Q.bind (clusterStepKernel (clusterIterate ν n)) := by
  exact Kallenberg.Internal.ParticleSystems.clusterLaw_eq_bind_clusterStepKernel_clusterIterate hν hcrit hinv hQ hfin n

/-- Check of the intensity `P.bind ξ [0, 1)^d` used below: it is the mean of the sample intensity,
`E ξ̄`. -/
theorem lintegral_sampleIntensity_eq_bind {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hξ : IsStationaryRandomMeasure ξ P) :
    ∫⁻ ω, sampleIntensity ξ P ω ∂P = P.bind ξ (euclideanCube 1) := by
  exact Kallenberg.Internal.ParticleSystems.lintegral_sampleIntensity_eq_bind hξ

/-! ### 30.20: persistence or extinction -/

/-- Check of `IsStableCluster`: it is property (i) of Theorem 30.20 for the branching processes on
arbitrary probability spaces. -/
theorem isStableCluster_iff_forall_process [IsMarkovKernel ν] :
    IsStableCluster ν ↔ ∀ (Ω Ω' : Type u) [m : MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P]
      [IsProbabilityMeasure P'] (ξ : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))) (𝓕 : Filtration ℕ m), IsClusterProcess ν ξ 𝓕 P →
        IsStationaryRandomMeasure (ξ 0) P → ∫⁻ ω, sampleIntensity (ξ 0) P ω ∂P < ∞ → ∀ (φ : ℕ → ℕ) (η : Ω' → Measure (EuclideanSpace ℝ (Fin d))),
          StrictMono φ → IsRandomMeasure η P' → TendstoInLawVague (fun j ↦ ξ (φ j)) atTop η (fun _ ↦ P) P' → P'.bind η = P.bind (ξ 0) := by
  exact Kallenberg.Internal.ParticleSystems.isStableCluster_iff_forall_process

/-- Check of `IsVanishingCluster`: it is property (ii) of Theorem 30.20 for the branching processes
on arbitrary probability spaces. -/
theorem isVanishingCluster_iff_forall_process [IsMarkovKernel ν] :
    IsVanishingCluster ν ↔ ∀ (Ω : Type u) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d)))
      (𝓕 : Filtration ℕ m), IsClusterProcess ν ξ 𝓕 P → IsStationaryRandomMeasure (ξ 0) P → ∫⁻ ω, sampleIntensity (ξ 0) P ω ∂P < ∞ →
        TendstoInLawVague ξ atTop (fun _ : Ω ↦ 0) (fun _ ↦ P) P := by
  exact Kallenberg.Internal.ParticleSystems.isVanishingCluster_iff_forall_process

end StationaryClusters

end Kallenberg
