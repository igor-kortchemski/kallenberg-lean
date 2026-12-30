/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
import Kallenberg.Markov.ProcessLaws
import Kallenberg.Internal.Markov.PathKernel
import Kallenberg.Internal.PointProcesses.PointMeasure
import Kallenberg.Internal.PointProcesses.TransformKernelConstruction
import Kallenberg.Internal.ParticleSystems.ClusterMarks
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Auxiliary results: Canonical paths and temporal stationarity

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ClusterProcesses`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u

namespace Kallenberg.Internal.ParticleSystems

/-- Check of `IsClusterProcess` and `clusterLaw`: the generation `n` of a branching process with
initial law `Q` has law `clusterLaw ν Q n`. -/
theorem map_eq_clusterLaw_of_isClusterProcess {S Ω : Type*} [MeasurableSpace S] [Bornology S] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Kernel S (Measure S)} {ξ : ℕ → Ω → Measure S} {𝓕 : Filtration ℕ m} (hξ : IsClusterProcess ν ξ 𝓕 P) (n : ℕ) :
    P.map (ξ n) = clusterLaw ν (P.map (ξ 0)) n := by
  exact Kallenberg.map_eq_bind_initial hξ.hasTransitionKernels n

/-- Check of `IsClusterProcess`: for every cluster kernel and every law of a point process there is
a branching process with this initial law. -/
theorem exists_isClusterProcess {S : Type u} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] (ν : Kernel S (Measure S))
    [IsMarkovKernel ν] {Q : Measure (Measure S)} [IsProbabilityMeasure Q] (hQ : IsPointProcess (fun μ ↦ μ) Q) :
    ∃ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (ξ : ℕ → Ω → Measure S) (𝓕 : Filtration ℕ m),
      IsProbabilityMeasure P ∧ IsClusterProcess ν ξ 𝓕 P ∧ P.map (ξ 0) = Q := by
  let K : Kernel (Measure S) (Measure S) := clusterStepKernel ν
  have hK : IsMarkovKernel K := (isMarkovKernel_clusterStepKernel ν).1
  let P : Measure (ℕ → Measure S) := Q.bind K.pathKernel
  have hPath : IsPathLaw (fun s t : ℕ ↦ K ^ (t - s)) Q P :=
    (Kallenberg.Internal.Markov.isPathLaw_iff_eq_bind_pathKernel K Q P).2 rfl
  have hprobP : IsProbabilityMeasure P := hPath.isProbabilityMeasure
  have hmap0 : P.map (fun ω : ℕ → Measure S ↦ ω 0) = Q := by
    simpa using hPath.map_bot
  have hQ' : ∀ᵐ a ∂Q, a.IsBoundedlyFinite ∧ a.IsPointMeasure := by
    simpa using Kallenberg.Internal.PointProcesses.ae_isBoundedlyFinite_and_isPointMeasure_map hQ
  have hP_ae : ∀ᵐ ω ∂P, (ω 0).IsBoundedlyFinite ∧ (ω 0).IsPointMeasure := by
    have hQ'' : ∀ᵐ a ∂(P.map (fun ω : ℕ → Measure S ↦ ω 0)),
        a.IsBoundedlyFinite ∧ a.IsPointMeasure := by
      rwa [hmap0]
    exact (ae_map_iff (measurable_pi_apply (X := fun _ : ℕ ↦ Measure S) 0).aemeasurable
      Kallenberg.Internal.PointProcesses.measurableSet_isBoundedlyFinite_and_isPointMeasure).mp hQ''
  have hPP : IsPointProcess (fun ω : ℕ → Measure S ↦ ω 0) P :=
    { measurable := measurable_pi_apply (X := fun _ : ℕ ↦ Measure S) 0
      ae_isBoundedlyFinite := hP_ae.mono fun _ h ↦ h.1
      ae_isPointMeasure := hP_ae.mono fun _ h ↦ h.2 }
  refine ⟨ℕ → Measure S, inferInstance, P, fun n ω ↦ ω n,
    Filtration.piLE (X := fun _ : ℕ ↦ Measure S), hprobP, ?_, ?_⟩
  · refine ⟨hPP, ?_⟩
    simpa [K] using hPath.hasTransitionKernels
  · simpa using hmap0

/-- [kallenberg2021], before Theorem 30.20: cluster invariance: the branching process is stationary
in time iff `ξ_1` has the law of `ξ_0`. In terms of the initial law `Q` the condition is
`clusterLaw ν Q 1 = Q`. -/
theorem isStationaryProcess_iff_map_one_eq_map_zero {S Ω : Type*} [MeasurableSpace S] [Bornology S] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Kernel S (Measure S)} {ξ : ℕ → Ω → Measure S} {𝓕 : Filtration ℕ m} (hξ : IsClusterProcess ν ξ 𝓕 P) :
    IsStationaryProcess ξ P ↔ P.map (ξ 1) = P.map (ξ 0) := by
  let K : Kernel (Measure S) (Measure S) := clusterStepKernel ν
  have hμ : HasTransitionKernels ξ 𝓕 (fun s t : ℕ ↦ K ^ (t - s)) P := by
    simpa [K] using hξ.hasTransitionKernels
  have hprob : IsProbabilityMeasure (P.map (ξ 0)) := inferInstance
  have hstat := Kallenberg.isStationaryProcess_iff_invariant hμ (ν := P.map (ξ 0)) rfl
  rw [hstat]
  constructor
  · intro h
    have h1 : K.Invariant (P.map (ξ 0)) := by
      simpa using h 1
    have hbind := Kallenberg.map_eq_bind_initial hξ.hasTransitionKernels 1
    rw [hbind, pow_one]
    exact h1.def
  · intro h1map
    have hbind := Kallenberg.map_eq_bind_initial hξ.hasTransitionKernels 1
    have hK : K.Invariant (P.map (ξ 0)) := by
      change (P.map (ξ 0)).bind (clusterStepKernel ν) = P.map (ξ 0)
      rw [← pow_one (clusterStepKernel ν), ← hbind]
      exact h1map
    have hAll : ∀ t : ℕ, (K ^ t).Invariant (P.map (ξ 0)) :=
      ((Kallenberg.Internal.Markov.isInvariantDistribution_iff_pow K (P.map (ξ 0))).1
        ⟨hprob, hK⟩).2
    exact hAll

end Kallenberg.Internal.ParticleSystems
