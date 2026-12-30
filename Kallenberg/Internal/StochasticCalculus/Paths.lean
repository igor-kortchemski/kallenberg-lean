/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.FiniteVariationMartingales

/-! # Paths and their variation

Shared deterministic facts about continuous paths and total variation. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

/-- A measurable real function with finite `L¹` integral over `(0, t]` is integrable there. -/
theorem integrableOn_of_lintegral_lt_top {V : ℝ≥0 → ℝ} {μ : Measure ℝ≥0} {t : ℝ≥0}
    (hVmeas : Measurable V) (hfin : ∫⁻ s in Set.Ioc 0 t, ‖V s‖ₑ ∂μ < ∞) :
    IntegrableOn V (Set.Ioc 0 t) μ := by
  refine ⟨hVmeas.aestronglyMeasurable, ?_⟩
  simpa [HasFiniteIntegral] using hfin

/-- A nondecreasing real path has locally bounded variation. -/
theorem locallyBoundedVariationOn_of_monotone {x : ℝ≥0 → ℝ} (hx : Monotone x) :
    LocallyBoundedVariationOn x Set.univ :=
  (hx.monotoneOn _).locallyBoundedVariationOn

/-- For `s ≤ t`, the increment of total variation is the variation on `[s, t]`. -/
theorem pathVariation_sub_eq {x : ℝ≥0 → ℝ} (hx : LocallyBoundedVariationOn x Set.univ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    pathVariation x t - pathVariation x s = (eVariationOn x (Set.Icc s t)).toReal := by
  rw [← pathVariation_add_eVariationOn hx hst]
  ring

/-- The Lebesgue–Stieltjes measure of a monotone path is locally finite. -/
theorem isLocallyFiniteMeasure_pathMeasure (a : ℝ≥0 → ℝ) :
    IsLocallyFiniteMeasure (pathMeasure a) := by
  unfold pathMeasure
  split_ifs <;> infer_instance

/-- The variation measure of a real path is locally finite. -/
theorem isLocallyFiniteMeasure_pathVariationMeasure (x : ℝ≥0 → ℝ) :
    IsLocallyFiniteMeasure (pathVariationMeasure x) := by
  unfold pathVariationMeasure
  exact isLocallyFiniteMeasure_pathMeasure _

/-- A continuous real path has a uniform absolute bound on every interval `[0, t]`. -/
theorem exists_abs_le_of_continuous {x : ℝ≥0 → ℝ} (hx : Continuous x) (t : ℝ≥0) :
    ∃ C : ℝ, ∀ s ≤ t, |x s| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hx.continuousOn
  exact ⟨C, fun s hs ↦ hC s ⟨zero_le, hs⟩⟩

end Kallenberg.Internal.StochasticCalculus
