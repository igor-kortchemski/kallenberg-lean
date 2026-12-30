/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.Definitions
public import Kallenberg.Internal.ErgodicTheory.TwoSidedRandomization

/-! # Two-sided extension of a stationary sequence on the given probability space

[kallenberg2021], 25.2. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-! ### Two-sided stationary sequences -/

/-- [kallenberg2021], Lemma 25.2. A stationary sequence in a Borel space has a stationary extension
to integer indices on the same probability space, provided an independent uniform randomization
variable is available. Coercion of `n : ℕ` to `ℤ` identifies the original coordinates, which are
preserved at every sample point. -/
theorem exists_isStationaryProcess_int_of_indepFun {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Type v} [MeasurableSpace S] [StandardBorelSpace S]
    {ξ : ℕ → Ω → S} (hξ : ∀ n, Measurable (ξ n)) (h : IsStationaryProcess ξ P)
    {U : Ω → unitInterval} (hU : MeasurePreserving U P volume)
    (hi : IndepFun (fun ω n ↦ ξ n ω) U P) :
    ∃ η : ℤ → Ω → S, (∀ n, Measurable (η n)) ∧ IsStationaryProcess η P ∧
      ∀ (n : ℕ) (ω : Ω), η n ω = ξ n ω := by
  exact Internal.ErgodicTheory.exists_isStationaryProcess_int_of_indepFun hξ h hU hi

end Kallenberg
