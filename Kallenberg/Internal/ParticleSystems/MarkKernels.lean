/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsScattering

/-! # Auxiliary results: Marking and displacement probabilities

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.MotionLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

/-- Check of `displacementKernel`: its value at `x` is the law of `x + γ`, for `γ` of law `ν`. -/
theorem displacementKernel_apply {E : Type*} [Add E] [MeasurableSpace E] [MeasurableAdd₂ E] (ν : Measure E) [SFinite ν] (x : E) :
    displacementKernel ν x = ν.map (x + ·) := by
  unfold displacementKernel
  rw [Kernel.map_apply _ measurable_add x, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map measurable_add measurable_prodMk_left]
  rfl

/-- Check of `displacementKernel`: it is a probability kernel iff `ν` is a probability measure. So a
`ν`-transform exists only for a probability measure `ν`, and the theorems on these transforms need
not assume it. -/
theorem isMarkovKernel_displacementKernel_iff {E : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] {ν : Measure E} :
    IsMarkovKernel (displacementKernel ν) ↔ IsProbabilityMeasure ν := by
  constructor
  · intro h
    by_cases hν : SFinite ν
    · have : SFinite ν := hν
      have h0 : IsProbabilityMeasure (displacementKernel ν 0) := h.isProbabilityMeasure 0
      rw [displacementKernel_apply ν 0] at h0
      rw [show (0 + · : E → E) = id from funext fun y => zero_add y, Measure.map_id] at h0
      exact h0
    · exfalso
      have hnot : ¬ IsSFiniteKernel (Kernel.const E ν) := by
        rwa [Kernel.isSFiniteKernel_const]
      have hzero : displacementKernel ν = 0 := by
        unfold displacementKernel
        rw [Kernel.prod_of_not_isSFiniteKernel_right _ hnot, Kernel.map_zero]
      rw [hzero] at h
      have hprob : IsProbabilityMeasure (0 : Measure E) := by
        simpa using h.isProbabilityMeasure 0
      have h00 : (0 : Measure E) Set.univ = 1 := hprob.measure_univ
      have h01 : (0 : Measure E) Set.univ = 0 := rfl
      rw [h01] at h00
      exact zero_ne_one h00
  · intro h
    refine ⟨fun x => ?_⟩
    rw [displacementKernel_apply ν x]
    infer_instance

/-- The kernel that attaches marks of law `μ` is a probability kernel iff `μ` is a probability
measure. So the law of the velocities, or of the marks, is a probability measure as soon as there is
a randomization. -/
theorem isMarkovKernel_randomizationKernel_const_iff {S T : Type*} [Nonempty S] [MeasurableSpace S] [MeasurableSpace T] {μ : Measure T} :
    IsMarkovKernel (randomizationKernel (Kernel.const S μ)) ↔ IsProbabilityMeasure μ := by
  constructor
  · intro h
    by_cases hμ : SFinite μ
    · have : SFinite μ := hμ
      let s : S := Classical.arbitrary S
      have hs : IsProbabilityMeasure ((Measure.dirac s).prod μ) := by
        have h0 : IsProbabilityMeasure (randomizationKernel (Kernel.const S μ) s) := h.isProbabilityMeasure s
        unfold randomizationKernel at h0
        rw [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply] at h0
        exact h0
      refine ⟨?_⟩
      have h1 : ((Measure.dirac s).prod μ) Set.univ = 1 := hs.measure_univ
      rw [← Set.univ_prod_univ, Measure.prod_prod] at h1
      simpa using h1
    · exfalso
      have hnot : ¬ IsSFiniteKernel (Kernel.const S μ) := by
        rwa [Kernel.isSFiniteKernel_const]
      have hzero : randomizationKernel (Kernel.const S μ) = 0 := by
        unfold randomizationKernel
        rw [Kernel.prod_of_not_isSFiniteKernel_right _ hnot]
      rw [hzero] at h
      have hprob : IsProbabilityMeasure (0 : Measure (S × T)) := by
        simpa using h.isProbabilityMeasure (Classical.arbitrary S)
      have h00 : (0 : Measure (S × T)) Set.univ = 1 := hprob.measure_univ
      have h01 : (0 : Measure (S × T)) Set.univ = 0 := rfl
      rw [h01] at h00
      exact zero_ne_one h00
  · intro h
    refine ⟨fun s => ?_⟩
    unfold randomizationKernel
    rw [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
    infer_instance

end Kallenberg.Internal.ParticleSystems
