/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.PredictableLeftLimits

/-! # Paths of semimartingales

A semimartingale is adapted and almost surely right-continuous with left limits, so its process of
left limits is a locally bounded predictable process. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A semi-martingale is adapted. -/
theorem adapted_of_isSemimartingale {X : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X) : Adapted 𝓕 X :=
  hX.choose_spec.choose_spec.adapted

/-- A semi-martingale has almost surely regular paths. -/
theorem ae_isCadlag_of_isSemimartingale {X : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X) :
    ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω := by
  obtain ⟨M, A, hdec⟩ := hX
  filter_upwards [hdec.isCadlag_martingale, hdec.isCadlag_variation, hdec.indistinguishable] with ω h1 h2 h3
  rw [show (fun t ↦ X t ω) = (fun t ↦ M t ω) + fun t ↦ A t ω from funext h3]
  exact h1.add h2

/-- For a semi-martingale `X`, the process `X_-` is locally bounded and predictable. -/
theorem isLocallyBoundedPredictable_leftLimProcess_of_isSemimartingale [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingale 𝓕 P X) : IsLocallyBoundedPredictable 𝓕 P (leftLimProcess X) :=
  isLocallyBoundedPredictable_leftLimProcess h𝓕 (adapted_of_isSemimartingale hX) (ae_isCadlag_of_isSemimartingale hX)

/-- The integrator of an integral is a semi-martingale. -/
theorem isSemimartingale_of_isPredictableIntegral {X V Y : ℝ≥0 → Ω → ℝ} (hY : IsPredictableIntegral 𝓕 P X V Y) :
    IsSemimartingale 𝓕 P X := by
  obtain ⟨-, M, A, -, hdec, -⟩ := hY
  exact ⟨M, A, hdec⟩

end Kallenberg.Internal.Semimartingales
