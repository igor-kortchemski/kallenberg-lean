/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.Definitions

/-! # Definition: the sets that are continuity sets for a hitting function

[kallenberg2021], 23.24. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace ProbabilityTheory

/-- [kallenberg2021], before Theorem 23.24: the class `Ŝ_φ` of the relatively compact Borel sets `B`
with `P {φ ∩ interior B = ∅} = P {φ ∩ closure B = ∅}`. It is written with the hitting probabilities
`P {φ ∩ B ≠ ∅}`, which gives the same class if `φ` is almost everywhere measurable, see
`Kallenberg.mem_hittingContinuitySets_iff`. Meant for a probability measure `P` and for the Borel
σ-field on `S`. -/
def hittingContinuitySets {Ω S : Type*} {m : MeasurableSpace Ω} [TopologicalSpace S] [MeasurableSpace S] (φ : Ω → FellCloseds S) (P : Measure Ω) : Set (Set S) :=
  {B | MeasurableSet B ∧ IsCompact (closure B) ∧ hittingFunction φ P (interior B) = hittingFunction φ P (closure B)}

end ProbabilityTheory
