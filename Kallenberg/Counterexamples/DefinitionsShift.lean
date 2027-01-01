/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.ErgodicTheory.DefinitionsFlows

/-! # Stationarity on the half-line for the right shifts

[kallenberg2021], 12.19. This is the property used in `Kallenberg.Counterexamples.RenewalShifts`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProbabilityTheory

/-- [kallenberg2021], before Theorem 12.19, with the shift `θ_t x = x + t` of the book: `θ_t ξ` and
`ξ` have the same law on `[0, ∞)`, for every `t ≥ 0`. Here `(θ_t ξ) B = ξ (B - t)`, whereas
`IsStationaryOnHalfLine` uses `ξ (B + t)`. Only the shifts with `t ≥ 0` are required. If this
condition fails, it also fails when all real `t` are required. -/
def IsRightShiftStationaryOnHalfLine {Ω : Type*} {m : MeasurableSpace Ω} (ξ : Ω → Measure ℝ) (P : Measure Ω) : Prop :=
  ∀ t : ℝ≥0, IdentDistrib (fun ω ↦ ((ξ ω).translate (t : ℝ)).futureFrom 0) (fun ω ↦ (ξ ω).futureFrom 0) P P

end ProbabilityTheory
