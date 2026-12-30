/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.KilledRandomization

/-! # Extended subordinators on the given probability space

[kallenberg2021], 16.13. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-! ### Extended subordinators -/

/-- [kallenberg2021], Lemma 16.13. The killing rate may be zero, for an unkilled subordinator. The
conditional law of the increments is taken on survival, for strictly positive times. The right-hand
side gives the subordinator and its independent exponential killing time on the given space; the
variable `U`, uniform and independent of the process, is the randomization that the book assumes
whenever needed. -/
theorem condExp_indicator_sub_eq_iff_isExtendedSubordinator_of_indepFun
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ≥0∞} (hXm : ∀ t, Measurable (X t))
    (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0)
    {U : Ω → unitInterval} (hU : MeasurePreserving U P volume)
    (hi : IndepFun (fun ω t ↦ X t ω) U P) :
    (∀ s t : ℝ≥0, 0 < s → 0 < t → ∀ B : Set ℝ≥0∞, MeasurableSet B → ∀ᵐ ω ∂P,
        X s ω < ∞ →
          (P⟦{ω' | X (s + t) ω' - X s ω' ∈ B} | Filtration.induced X hXm s⟧) ω =
            P.real {ω' | X t ω' ∈ B}) ↔
      IsExtendedSubordinator X P := by
  exact Internal.LevyProcesses.condExp_indicator_sub_eq_iff_isExtendedSubordinator_of_indepFun hXm hmono hright hzero hU hi

end Kallenberg
