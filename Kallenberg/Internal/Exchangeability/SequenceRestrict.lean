/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Indicator

/-! # Laws and integrals on an event

* `setIntegral_indicator_preimage`: the integral over `G` of the indicator of `{Y ∈ B}` is the
  measure of `{Y ∈ B} ∩ G`.
* `map_restrict_eq_of_map_eq_of_eq_compl`: two maps with the same law that agree outside `s` have
  the same law on `s`. -/

@[expose] public section

open MeasureTheory

namespace Kallenberg.Internal.Exchangeability

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}

/-- The integral over `G` of the indicator of `{Y ∈ B}` is the measure of `{Y ∈ B} ∩ G`. The set `G`
need not be measurable. -/
theorem setIntegral_indicator_preimage {Y : α → β} {G : Set α} (hY : AEMeasurable Y (μ.restrict G)) {B : Set β} (hB : MeasurableSet B) :
    ∫ x in G, (Y ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) x ∂μ = μ.real (Y ⁻¹' B ∩ G) := by
  have h : NullMeasurableSet (Y ⁻¹' B) (μ.restrict G) := hY.nullMeasurableSet_preimage hB
  rw [integral_indicator₀ h, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, measureReal_def, Measure.restrict_apply₀ h]

/-- If two measurable maps have the same law and agree outside a measurable set `s`, their laws
restricted to `s` agree. -/
theorem map_restrict_eq_of_map_eq_of_eq_compl [IsFiniteMeasure μ] {f g : α → β} (hf : Measurable f) (hg : Measurable g)
    {s : Set α} (hs : MeasurableSet s) (hfg : ∀ x ∉ s, f x = g x) (hmap : μ.map f = μ.map g) :
    (μ.restrict s).map f = (μ.restrict s).map g := by
  refine Measure.ext fun C hC ↦ ?_
  rw [Measure.map_apply hf hC, Measure.map_apply hg hC, Measure.restrict_apply (hf hC), Measure.restrict_apply (hg hC)]
  have hm : μ (f ⁻¹' C) = μ (g ⁻¹' C) := by rw [← Measure.map_apply hf hC, ← Measure.map_apply hg hC, hmap]
  have hdiff : f ⁻¹' C \ s = g ⁻¹' C \ s := by
    ext x
    exact and_congr_left fun hx ↦ by rw [Set.mem_preimage, Set.mem_preimage, hfg x hx]
  rw [← measure_inter_add_sdiff (f ⁻¹' C) hs, ← measure_inter_add_sdiff (g ⁻¹' C) hs, hdiff] at hm
  exact (ENNReal.add_left_inj (measure_ne_top μ _)).1 hm

end Kallenberg.Internal.Exchangeability
