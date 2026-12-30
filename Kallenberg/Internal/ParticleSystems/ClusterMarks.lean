/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.Internal.PointProcesses.PointMeasure

/-! # Auxiliary results: Independent marks and the empty population

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ClusterProcesses`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

/-! ### One generation -/

/-- Check of `clusterStepKernel`: started from the points `s_i`, finitely many in every bounded set,
the next generation is the sum of independent clusters `χ_i` with laws `ν (s i)`. -/
theorem clusterStepKernel_sum_dirac {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    (ν : Kernel S (Measure S)) [IsMarkovKernel ν] {ι : Type} [Countable ι] {s : ι → S}
    (hs : (Measure.sum fun i ↦ Measure.dirac (s i)).IsBoundedlyFinite) :
    clusterStepKernel ν (Measure.sum fun i ↦ Measure.dirac (s i)) =
      (Measure.infinitePi fun i ↦ ν (s i)).map fun χ : ι → Measure S ↦ Measure.sum χ := by
  have hTK : IsTransformKernel ν (transformKernel ν) := (Kallenberg.isTransformKernel_transformKernel ν).1
  have hjoin : Measurable (Measure.join : Measure (Measure S) → Measure S) := Measure.measurable_join
  have hF : Measurable (fun t : ι → Measure S ↦ Measure.sum fun i ↦ Measure.dirac (t i)) :=
    Kallenberg.Internal.PointProcesses.measurable_sum_dirac
  rw [clusterStepKernel, Kernel.map_apply _ hjoin, hTK.apply_sum_dirac ι s hs]
  unfold transformLaw
  rw [Measure.map_map hjoin hF]
  refine congrArg (fun f ↦ Measure.map f (Measure.infinitePi fun i ↦ ν (s i))) ?_
  funext t
  change Measure.join (Measure.sum fun i : ι ↦ Measure.dirac (t i)) = Measure.sum t
  rw [Measure.join_sum]
  simp only [Measure.join_dirac]

/-! ### The single point and the empty population -/

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
  {ν : Kernel S (Measure S)}

/-- A single particle at `s` has offspring with law `ν s`. -/
theorem ClusterMarks.single [IsMarkovKernel ν] (s : S) :
    clusterStepKernel ν (Measure.dirac s) = ν s := by
  have hs : (Measure.sum fun _ : Unit ↦ Measure.dirac s).IsBoundedlyFinite := by
    simpa using (inferInstance : (Measure.dirac s).IsBoundedlyFinite)
  have h := clusterStepKernel_sum_dirac (ν := ν) (ι := Unit) (s := fun _ : Unit ↦ s) hs
  rw [show (Measure.sum fun _ : Unit ↦ Measure.dirac s) = Measure.dirac s by
    rw [Measure.sum_fintype, Fintype.sum_unique]] at h
  rw [h]
  have hfun : (fun χ : Unit → Measure S ↦ Measure.sum χ) = fun χ : Unit → Measure S ↦ χ () := by
    funext χ
    rw [Measure.sum_fintype, Fintype.sum_unique]
  rw [hfun, Measure.infinitePi_map_eval (μ := fun _ : Unit ↦ ν s) ()]

/-- Check of `clusterStepKernel`: it is a probability kernel, and `0` has no offspring. -/
theorem isMarkovKernel_clusterStepKernel {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    (ν : Kernel S (Measure S)) [IsMarkovKernel ν] :
    IsMarkovKernel (clusterStepKernel ν) ∧ clusterStepKernel ν 0 = Measure.dirac 0 := by
  refine ⟨?_, ?_⟩
  · have hmarkov : IsMarkovKernel (transformKernel ν) :=
      (Kallenberg.isTransformKernel_transformKernel ν).1.isMarkovKernel
    change IsMarkovKernel ((transformKernel ν).map Measure.join)
    exact Kernel.IsMarkovKernel.map (transformKernel ν) Measure.measurable_join
  · let s : Empty → S := fun i ↦ i.elim
    have hs : (Measure.sum fun i : Empty ↦ Measure.dirac (s i)).IsBoundedlyFinite := by
      simpa using (inferInstance : (0 : Measure S).IsBoundedlyFinite)
    have h := clusterStepKernel_sum_dirac (ν := ν) (ι := Empty) (s := s) hs
    rw [show (Measure.sum fun i : Empty ↦ Measure.dirac (s i)) = (0 : Measure S) by
      simp] at h
    rw [h]
    have hfun : (fun χ : Empty → Measure S ↦ Measure.sum χ) = fun _ ↦ (0 : Measure S) := by
      funext χ
      simp
    rw [hfun, Measure.map_const]
    simp

/-! ### Iterates -/

/-- Check of `clusterIterate`: a cluster of age `0` is its root, and a cluster of age `1` has law
`ν s`. -/
theorem clusterIterate_zero_and_one {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    (ν : Kernel S (Measure S)) [IsMarkovKernel ν] :
    (∀ s, clusterIterate ν 0 s = Measure.dirac (Measure.dirac s)) ∧ clusterIterate ν 1 = ν := by
  constructor
  · intro s
    rw [clusterIterate, Kernel.comap_apply, pow_zero]
    change Kernel.id (Measure.dirac s) = Measure.dirac (Measure.dirac s)
    rw [Kernel.id_apply]
  · refine Kernel.ext fun s ↦ ?_
    rw [clusterIterate, Kernel.comap_apply, pow_one]
    exact ClusterMarks.single s

end Kallenberg.Internal.ParticleSystems
