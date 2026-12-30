/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.InfinitelyDivisible.Definitions
public import Kallenberg.Internal.BrownianCalculus.Completion

/-! # Integrals and Poisson processes on a completed probability space

Integrals, image measures and Poisson processes are unchanged when the probability space is
completed. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-- The map of a measurable function is unchanged when passing to the completed space. -/
lemma map_completion_eq_map {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {f : Ω → α} (hf : Measurable f) :
    @Measure.map (NullMeasurableSpace Ω P) α inferInstance _
        (fun ω : NullMeasurableSpace Ω P => f ω) P.completion = P.map f := by
  let f' : NullMeasurableSpace Ω P → α := f
  have hf' : Measurable f' := (hf.nullMeasurable (μ := P)).measurable'
  ext C hC
  change (@Measure.map (NullMeasurableSpace Ω P) α inferInstance _ f' P.completion) C =
    (P.map f) C
  rw [Measure.map_apply hf' hC]
  change P (f' ⁻¹' C : Set Ω) = (P.map f) C
  have hpre : (f' ⁻¹' C : Set Ω) = f ⁻¹' C := rfl
  rw [hpre, ← Measure.map_apply hf hC]

/-- The bind of a measurable measure-valued map is unchanged when passing to the completed space. -/
lemma bind_completion_eq_bind {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {ξ : Ω → Measure S} (hξ : Measurable ξ) :
    @Measure.bind (NullMeasurableSpace Ω P) S inferInstance _ P.completion
        (fun ω : NullMeasurableSpace Ω P => ξ ω) = P.bind ξ := by
  let ξ' : NullMeasurableSpace Ω P → Measure S := ξ
  have hξ' : Measurable ξ' := (hξ.nullMeasurable (μ := P)).measurable'
  ext C hC
  change (P.completion.bind ξ') C = (P.bind ξ) C
  rw [Measure.bind_apply hC hξ'.aemeasurable, Measure.bind_apply hC hξ.aemeasurable]
  have hf : Measurable fun ω : Ω => ξ ω C := (Measure.measurable_coe hC).comp hξ
  exact Kallenberg.Internal.BrownianCalculus.lintegral_completion_eq_of_measurable hf

/-- A Poisson process remains a Poisson process when passing to the completed probability space. -/
lemma isPoissonProcess_completion {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {ξ : Ω → Measure S} {μ : Measure S}
    (hξ : IsPoissonProcess ξ μ P) :
    IsPoissonProcess (fun ω : NullMeasurableSpace Ω P => ξ ω) μ P.completion := by
  let ξ' : NullMeasurableSpace Ω P → Measure S := ξ
  have hξmeas' : Measurable ξ' := (hξ.measurable.nullMeasurable (μ := P)).measurable'
  refine ⟨hξmeas', hξ.sigmaFinite, ?_, ?_⟩
  · intro B hB hμB
    let f₀ : Ω → ℝ≥0∞ := fun ω => ξ ω B
    let f : NullMeasurableSpace Ω P → ℝ≥0∞ := fun ω => ξ' ω B
    have hf₀ : Measurable f₀ := (Measure.measurable_coe hB).comp hξ.measurable
    have hf : Measurable f := (Measure.measurable_coe hB).comp hξmeas'
    have hlaw0 := hξ.hasLaw_apply B hB hμB
    refine ⟨hf.aemeasurable, ?_⟩
    ext C hC
    change (@Measure.map (NullMeasurableSpace Ω P) _ inferInstance _ f P.completion) C = _
    rw [Measure.map_apply hf hC]
    change P (f ⁻¹' C : Set Ω) = _
    have hf_eq : (f ⁻¹' C : Set Ω) = f₀ ⁻¹' C := rfl
    rw [hf_eq, ← Measure.map_apply hf₀ hC, hlaw0.map_eq]
  · intro n B hB hμB hdisj
    exact hξ.iIndepFun_apply n B hB hμB hdisj

end Kallenberg.Internal.LevyProcesses
