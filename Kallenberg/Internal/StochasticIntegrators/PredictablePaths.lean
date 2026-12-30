/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticIntegrators.Definitions

/-! # Measurability of the paths of a predictable process

The predictable σ-field is contained in the product σ-field, so the paths of a strongly predictable
process are measurable. The time set is a general linear order with a least element, for example
`ℝ≥0` or `[0, 1]`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticIntegrators

/-- The predictable σ-field is contained in the product σ-field. -/
theorem predictable_le_prod {ι Ω : Type*} {m : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [MeasurableSpace ι] [TopologicalSpace ι]
    [OpensMeasurableSpace ι] [MeasurableSingletonClass ι] [ClosedIicTopology ι] (𝓕 : Filtration ι m) :
    𝓕.predictable ≤ (inferInstance : MeasurableSpace (ι × Ω)) := by
  apply MeasurableSpace.generateFrom_le
  rintro B (⟨A, hA, rfl⟩ | ⟨t, A, hA, rfl⟩)
  · exact (measurableSet_singleton _).prod (𝓕.le _ _ hA)
  · exact measurableSet_Ioi.prod (𝓕.le _ _ hA)

/-- The paths of a strongly predictable process are measurable. -/
theorem measurable_path_of_isStronglyPredictable {ι Ω S : Type*} {m : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [MeasurableSpace ι]
    [TopologicalSpace ι] [OpensMeasurableSpace ι] [MeasurableSingletonClass ι] [ClosedIicTopology ι] [TopologicalSpace S]
    [TopologicalSpace.PseudoMetrizableSpace S] [MeasurableSpace S] [BorelSpace S] {𝓕 : Filtration ι m} {V : ι → Ω → S}
    (hV : IsStronglyPredictable 𝓕 V) (ω : Ω) : Measurable fun s ↦ V s ω :=
  (hV.measurable.mono (predictable_le_prod 𝓕) le_rfl).comp measurable_prodMk_right

end Kallenberg.Internal.StochasticIntegrators
