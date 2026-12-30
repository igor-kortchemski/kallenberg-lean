/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions

/-! # Extension by zero and measurability

A function whose restriction to a measurable set `D` is measurable becomes measurable on the whole
space when it is set to zero outside `D`, or outside a measurable subset of `D`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

/-- If the restriction of `u` to the measurable set `D` is measurable, then the extension of `u` by
`0` outside a measurable subset `K` of `D` is measurable. -/
lemma measurable_indicator_of_subset_of_measurable_domRestrict {E F : Type*} [MeasurableSpace E]
    [MeasurableSpace F] [Zero F] {D K : Set E} (hD : MeasurableSet D) (hK : MeasurableSet K)
    (hKD : K ⊆ D) {u : E → F} (hu : Measurable (D.domRestrict u)) :
    Measurable (K.indicator u) := by
  classical
  refine measurable_of_restrict_of_restrict_compl hD ?_ ?_
  · have h : D.domRestrict (K.indicator u) =
        ((↑) ⁻¹' K : Set D).indicator (D.domRestrict u) := by
      funext y
      by_cases hy : (y : E) ∈ K <;> simp [Set.indicator, hy]
    rw [h]
    exact hu.indicator (hK.preimage measurable_subtype_coe)
  · have h : (Dᶜ).domRestrict (K.indicator u) = fun _ ↦ (0 : F) :=
      funext fun y ↦ Set.indicator_of_notMem (fun hy ↦ y.2 (hKD hy)) u
    rw [h]
    exact measurable_const

/-- If the restriction of `u` to the measurable set `D` is measurable, then the extension of `u` by
`0` outside `D` is measurable. -/
lemma measurable_indicator_of_measurable_domRestrict {E F : Type*} [MeasurableSpace E]
    [MeasurableSpace F] [Zero F] {D : Set E} (hD : MeasurableSet D) {u : E → F}
    (hu : Measurable (D.domRestrict u)) : Measurable (D.indicator u) :=
  measurable_indicator_of_subset_of_measurable_domRestrict hD hD subset_rfl hu

/-- A real function continuous on an open set `D` and zero outside `D` is measurable. -/
lemma measurable_of_continuousOn_of_eq_zero_off {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {D : Set E} (hD : IsOpen D) {g : E → ℝ} (hg : ContinuousOn g D)
    (hg0 : ∀ y ∉ D, g y = 0) : Measurable g := by
  rw [← Set.indicator_eq_self.2 (Function.support_subset_iff'.2 hg0)]
  exact measurable_indicator_of_measurable_domRestrict hD.measurableSet
    (continuousOn_iff_continuous_domRestrict.mp hg).measurable

end Kallenberg.Internal.PotentialTheory
