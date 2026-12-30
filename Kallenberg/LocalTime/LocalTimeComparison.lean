/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsAdditiveFunctional
public import Kallenberg.Internal.LocalTime.LocalTimeOccupationComparison

/-! # Brownian local times and occupation densities

[kallenberg2021], 29.25. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### 29.25: mixtures of Brownian local times -/

section Mixtures

variable {Q : Kernel ℝ (ContinuousPath ℝ)} {L : ℝ → ℝ≥0 → ContinuousPath ℝ → ℝ}

/-- Check of `IsOccupationDensityField` against the local times defined by Tanaka's formula: let `X`
be a process with the law of Brownian motion started at `x`, on a filtered space that satisfies the
usual conditions, and let `L'` be a regular version of its semi-martingale local times. Almost
surely `L'` is the occupation density field `L` along the path of `X`, for all levels and times
together. -/
theorem ae_forall_eq_of_isSemimartingaleLocalTimeField_of_isOccupationDensityField (hQ : IsRealBrownianFamily Q)
    (hL : IsOccupationDensityField Q L) {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {X : Ω → ContinuousPath ℝ} {x : ℝ} (hX : HasLaw X (Q x) P) {L' : ℝ → ℝ≥0 → Ω → ℝ}
    (hL' : IsSemimartingaleLocalTimeField 𝓕 P (fun t ω ↦ (X ω).1 t) L') :
    ∀ᵐ ω ∂P, ∀ y t, L' y t ω = L y t (X ω) := by
  exact Kallenberg.Internal.LocalTime.ae_forall_eq_of_isSemimartingaleLocalTimeField_of_isOccupationDensityField hQ hL h𝓕 hX hL'

end Mixtures

end Kallenberg

