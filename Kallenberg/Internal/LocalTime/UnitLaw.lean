/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.LocalTime.BrownianIntensity
public import Kallenberg.Internal.LocalTime.UnitMixture

/-! # Auxiliary results: Unique unit law

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.UnitExcursions`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Kallenberg.Internal.LocalTime

/-- [kallenberg2021], Theorem 29.15, without naming `ν`: the law `ν̂` of the Brownian excursions of
length one exists and is unique. -/
theorem existsUnique_isUnitBrownianExcursionLaw : ∃! ρ, IsUnitBrownianExcursionLaw ρ := by
  obtain ⟨ν, hν, hνu⟩ := existsUnique_isBrownianExcursionLaw
  obtain ⟨ρ, ⟨hρ, hρ1, hρν⟩, hρu⟩ := existsUnique_eq_brownianScaleMixture hν
  refine ⟨ρ, ⟨hρ, hρ1, hρν ▸ hν⟩, fun ρ' h ↦ ?_⟩
  exact hρu ρ' ⟨h.isProbabilityMeasure, h.measure_compl, (hνu _ h.isBrownianExcursionLaw).symm⟩

end Kallenberg.Internal.LocalTime
