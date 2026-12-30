/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.Measure.InvariantDisintegration
public import Kallenberg.Internal.InfinitelyDivisible.LevyIto
public import Kallenberg.Internal.VagueConvergence.MeasureVersion

/-! # Measurability in the space of boundedly finite measures

General lemmas on the space `𝓜_S = BoundedlyFiniteMeasure S` and on the version
`Measure.boundedlyFiniteVersion` of a measure in this space: the masses, the integrals and the
restrictions depend measurably on the measure. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Kallenberg.Internal.PalmMeasures

variable {S : Type*} [MeasurableSpace S] [Bornology S]

/-- The version in `𝓜_S` of a measure of `𝓜_S` is the measure itself. -/
theorem boundedlyFiniteVersion_coe (μ : BoundedlyFiniteMeasure S) : (μ : Measure S).boundedlyFiniteVersion = μ :=
  Internal.VagueConvergence.boundedlyFiniteVersion_eq_mk μ.2

/-- The inclusion of `𝓜_S` in the space of measures is measurable. -/
theorem measurable_toMeasure : Measurable (BoundedlyFiniteMeasure.toMeasure : BoundedlyFiniteMeasure S → Measure S) :=
  measurable_subtype_coe

/-- The mass of a measurable set for a measure in `𝓜_S` depends measurably on the measure. -/
theorem measurable_boundedlyFiniteMeasure_apply {B : Set S} (hB : MeasurableSet B) :
    Measurable fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S) B :=
  (Measure.measurable_coe hB).comp measurable_toMeasure

/-- The set of the measures in `𝓜_S` that give no mass to a measurable set is measurable. -/
theorem measurableSet_apply_eq_zero {B : Set S} (hB : MeasurableSet B) :
    MeasurableSet {μ : BoundedlyFiniteMeasure S | (μ : Measure S) B = 0} :=
  measurable_boundedlyFiniteMeasure_apply hB (measurableSet_singleton 0)

/-- The set that contains only the zero measure is measurable in `𝓜_S`. -/
theorem measurableSet_coe_eq_zero : MeasurableSet {μ : BoundedlyFiniteMeasure S | (μ : Measure S) = 0} := by
  simpa only [Measure.measure_univ_eq_zero] using measurableSet_apply_eq_zero (S := S) MeasurableSet.univ

/-- The integrals of a jointly measurable function with respect to measures of `𝓜_S` that depend
measurably on a parameter. -/
theorem measurable_lintegral_boundedlyFiniteMeasure [LocalizedSpace S] {X : Type*} [MeasurableSpace X] {f : X → BoundedlyFiniteMeasure S}
    (hf : Measurable f) {F : X × S → ℝ≥0∞} (hF : Measurable F) : Measurable fun x ↦ ∫⁻ s, F (x, s) ∂(f x : Measure S) := by
  have := BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel (S := S)
  exact Internal.Measure.measurable_lintegral_kernel_comp (BoundedlyFiniteMeasure.evalKernel (S := S)) hf hF

/-- The version in `𝓜_S` of the restriction of a random measure to a measurable set depends
measurably on `ω`. -/
theorem measurable_boundedlyFiniteVersion_restrict [LocalizedSpace S] {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → Measure S}
    (hξ : Measurable ξ) {B : Set S} (hB : MeasurableSet B) : Measurable fun ω ↦ ((ξ ω).restrict B).boundedlyFiniteVersion :=
  Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp ((Internal.InfinitelyDivisible.measurable_restrict_measure hB).comp hξ)

end Kallenberg.Internal.PalmMeasures
