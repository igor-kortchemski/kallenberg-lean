/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Semimartingales.IntegralBilinearity
public import Kallenberg.Internal.Semimartingales.PredictableLeftLimits
public import Kallenberg.Internal.Semimartingales.Predictability

/-! # The jumps of a predictable process

The process `ΔA` of the jumps of a predictable càdlàg process `A` is predictable and locally
bounded. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The jump process of a predictable, almost surely càdlàg process is locally bounded and
predictable. -/
theorem isLocallyBoundedPredictable_pathJump [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ}
    (hA : IsPredictableProcess 𝓕 P A) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω) :
    IsLocallyBoundedPredictable 𝓕 P (fun t ω ↦ pathJump (fun s ↦ A s ω) t) := by
  have hAd : Adapted 𝓕 A := adapted_of_isPredictableProcess h𝓕 hA
  have h1 : IsLocallyBoundedPredictable 𝓕 P A := isLocallyBoundedPredictable_of_isPredictableProcess h𝓕 hA hcad
  have h2 : IsLocallyBoundedPredictable 𝓕 P (leftLimProcess A) :=
    isLocallyBoundedPredictable_leftLimProcess h𝓕 hAd hcad
  have h3 : IsLocallyBoundedPredictable 𝓕 P fun t ω ↦ A t ω + (-1) * leftLimProcess A t ω :=
    IsLocallyBoundedPredictable.add h1 (IsLocallyBoundedPredictable.const_mul h2 (-1))
  have hfun : (fun t ω ↦ pathJump (fun s ↦ A s ω) t) =
      fun t ω ↦ A t ω + (-1) * leftLimProcess A t ω := by
    funext t ω
    rw [show pathJump (fun s ↦ A s ω) t = A t ω - leftLimProcess A t ω from rfl]
    ring
  rw [hfun]
  exact h3

end Kallenberg.Internal.Semimartingales
