/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedPoisson
public import Kallenberg.PointProcesses.IndependentIncrements
public import Kallenberg.Internal.PointProcesses.PointMeasure

/-! # Extended Poisson processes whose two parts are not independent

[kallenberg2021], 15.10. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Kallenberg

/-- A counterexample for [kallenberg2021], Theorem 15.10, (ii) ⇒ (i), when the definition of an
extended Poisson process does not ask that the part with fixed times be independent of the rest: the
process need not have independent increments. -/
theorem not_forall_hasIndepMarkedMasses_of_isExtendedPoissonProcessWithoutIndepOfComplement :
    ¬ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (ξ : Ω → Measure (ℝ × Unit)),
      IsExtendedPoissonProcessWithoutIndepOfComplement ξ P →
        HasIndepMarkedMasses ξ P := by
  intro h
  obtain ⟨Ω, m, P, ξ, ζ, hP, hx, hz, he, hn⟩ :=
    exists_isExtendedPoissonProcessWithoutIndepOfComplement_not_identDistrib
  let : MeasurableSpace Ω := m
  let : IsProbabilityMeasure P := hP
  let : LocalizedSpace Unit := Kallenberg.Internal.PointProcesses.localizedSpace_unit
  exact hn (identDistrib_of_isExtendedPoissonProcess
    ((hasIndepMarkedMasses_iff_isExtendedPoissonProcess
      hx.isMarkedPointProcess).mp (h Ω P ξ hx))
    ((hasIndepMarkedMasses_iff_isExtendedPoissonProcess
      hz.isMarkedPointProcess).mp (h Ω P ζ hz))
    he)

end Kallenberg
