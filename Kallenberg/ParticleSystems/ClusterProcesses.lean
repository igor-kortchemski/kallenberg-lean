/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.ChainLaws
public import Kallenberg.Internal.ParticleSystems.ClusterMarks
public import Kallenberg.Internal.ParticleSystems.FamilyMoments
public import Kallenberg.Internal.ParticleSystems.OffspringCount
public import Kallenberg.Internal.ParticleSystems.RegroupFamilies
public import Kallenberg.Internal.ParticleSystems.SizeChain

/-! # Branching cluster processes

[kallenberg2021], 30.20. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u

/-! ### Definitions: Palm laws of a cluster, Palm trees -/

namespace Kallenberg

/-! ### Checks: one generation, iterates, branching processes -/

section ClusterChecks

/-- Check of `clusterStepKernel`: started from the points `s_i`, finitely many in every bounded set,
the next generation is the sum of independent clusters `χ_i` with laws `ν (s i)`. -/
theorem clusterStepKernel_sum_dirac {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] (ν : Kernel S (Measure S))
    [IsMarkovKernel ν] {ι : Type} [Countable ι] {s : ι → S} (hs : (Measure.sum fun i ↦ Measure.dirac (s i)).IsBoundedlyFinite) :
    clusterStepKernel ν (Measure.sum fun i ↦ Measure.dirac (s i)) = (Measure.infinitePi fun i ↦ ν (s i)).map fun χ : ι → Measure S ↦ Measure.sum χ := by
  exact Kallenberg.Internal.ParticleSystems.clusterStepKernel_sum_dirac ν hs

/-- Check of `clusterStepKernel`: it is a probability kernel, and `0` has no offspring. -/
theorem isMarkovKernel_clusterStepKernel {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] (ν : Kernel S (Measure S))
    [IsMarkovKernel ν] : IsMarkovKernel (clusterStepKernel ν) ∧ clusterStepKernel ν 0 = Measure.dirac 0 := by
  exact Kallenberg.Internal.ParticleSystems.isMarkovKernel_clusterStepKernel ν

/-- Check of `clusterIterate`: a cluster of age `0` is its root, and a cluster of age `1` has law
`ν s`. -/
theorem clusterIterate_zero_and_one {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] (ν : Kernel S (Measure S))
    [IsMarkovKernel ν] : (∀ s, clusterIterate ν 0 s = Measure.dirac (Measure.dirac s)) ∧ clusterIterate ν 1 = ν := by
  exact Kallenberg.Internal.ParticleSystems.clusterIterate_zero_and_one ν

/-- In the setting before Lemma 30.24 of [kallenberg2021], the iterates of a critical cluster kernel
are critical cluster kernels with almost surely finite clusters. A cluster of age `m + n` is
obtained from a cluster of age `m` by replacing its points by independent clusters of age `n`. This
applies in particular to invariant kernels on `ℝ^d`. For a finite initial population, every
generation is almost surely finite. -/
theorem clusterIterate_add {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {ν : Kernel S (Measure S)}
    (hν : IsClusterKernel ν) (hcrit : IsCriticalCluster ν) :
    (∀ n, IsClusterKernel (clusterIterate ν n) ∧ IsCriticalCluster (clusterIterate ν n) ∧ ∀ s, ∀ᵐ μ ∂clusterIterate ν n s, IsFiniteMeasure μ) ∧
      ∀ m n, clusterIterate ν (m + n) = clusterStepKernel (clusterIterate ν n) ∘ₖ clusterIterate ν m := by
  exact Kallenberg.Internal.ParticleSystems.clusterIterate_add hν hcrit

/-- Check of `IsClusterProcess` and `clusterLaw`: the generation `n` of a branching process with
initial law `Q` has law `clusterLaw ν Q n`. -/
theorem map_eq_clusterLaw_of_isClusterProcess {S Ω : Type*} [MeasurableSpace S] [Bornology S] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Kernel S (Measure S)} {ξ : ℕ → Ω → Measure S} {𝓕 : Filtration ℕ m} (hξ : IsClusterProcess ν ξ 𝓕 P) (n : ℕ) :
    P.map (ξ n) = clusterLaw ν (P.map (ξ 0)) n := by
  exact Kallenberg.Internal.ParticleSystems.map_eq_clusterLaw_of_isClusterProcess hξ n

/-- Check of `IsClusterProcess`: for every cluster kernel and every law of a point process there is
a branching process with this initial law. -/
theorem exists_isClusterProcess {S : Type u} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] (ν : Kernel S (Measure S))
    [IsMarkovKernel ν] {Q : Measure (Measure S)} [IsProbabilityMeasure Q] (hQ : IsPointProcess (fun μ ↦ μ) Q) :
    ∃ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (ξ : ℕ → Ω → Measure S) (𝓕 : Filtration ℕ m),
      IsProbabilityMeasure P ∧ IsClusterProcess ν ξ 𝓕 P ∧ P.map (ξ 0) = Q := by
  exact Kallenberg.Internal.ParticleSystems.exists_isClusterProcess ν hQ

/-- [kallenberg2021], before Theorem 30.20: if the law `β` of the size of the clusters does not
depend on the position of the parent, for instance if `ν` is shift invariant, and if the clusters
are almost surely finite, then the sizes `X_n = ‖ξ_n‖` of the generations started from one particle
form a Bienaymé process with offspring law `β`. -/
theorem isBienaymeProcess_of_isClusterProcess {S Ω : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Kernel S (Measure S)} (hν : IsClusterKernel ν) {β : Measure ℕ}
    (hβ : ∀ s, (ν s).map (fun μ ↦ μ Set.univ) = β.map fun k : ℕ ↦ (k : ℝ≥0∞)) {ξ : ℕ → Ω → Measure S} {𝓕 : Filtration ℕ m} (hξ : IsClusterProcess ν ξ 𝓕 P)
    (h0 : ∀ᵐ ω ∂P, ξ 0 ω Set.univ = 1) {X : ℕ → Ω → ℕ} (hX : ∀ n, Measurable (X n)) (hξX : ∀ n, ∀ᵐ ω ∂P, ξ n ω Set.univ = X n ω) :
    IsBienaymeProcess X β (Filtration.induced X hX) P := by
  exact Kallenberg.Internal.ParticleSystems.isBienaymeProcess_of_isClusterProcess hν hβ hξ h0 hX hξX

/-- Check of `clusterStepKernel`, the same identification for the kernels: from a point measure with
`k` points, the size of the next generation has the law `bienaymeKernel β k`. -/
theorem map_clusterStepKernel_eq_bienaymeKernel {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {ν : Kernel S (Measure S)}
    [IsMarkovKernel ν] {β : Measure ℕ} (hβ : ∀ s, (ν s).map (fun μ ↦ μ Set.univ) = β.map fun k : ℕ ↦ (k : ℝ≥0∞)) {μ : Measure S} (hμ : μ.IsPointMeasure)
    {k : ℕ} (hk : μ Set.univ = k) :
    (clusterStepKernel ν μ).map (fun μ' ↦ μ' Set.univ) = (bienaymeKernel β k).map fun j : ℕ ↦ (j : ℝ≥0∞) := by
  exact Kallenberg.Internal.ParticleSystems.map_clusterStepKernel_eq_bienaymeKernel hβ hμ hk

/-- [kallenberg2021], before Theorem 30.20: cluster invariance: the branching process is stationary
in time iff `ξ_1` has the law of `ξ_0`. In terms of the initial law `Q` the condition is
`clusterLaw ν Q 1 = Q`. -/
theorem isStationaryProcess_iff_map_one_eq_map_zero {S Ω : Type*} [MeasurableSpace S] [Bornology S] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Kernel S (Measure S)} {ξ : ℕ → Ω → Measure S} {𝓕 : Filtration ℕ m} (hξ : IsClusterProcess ν ξ 𝓕 P) :
    IsStationaryProcess ξ P ↔ P.map (ξ 1) = P.map (ξ 0) := by
  exact Kallenberg.Internal.ParticleSystems.isStationaryProcess_iff_map_one_eq_map_zero hξ

end ClusterChecks

end Kallenberg
