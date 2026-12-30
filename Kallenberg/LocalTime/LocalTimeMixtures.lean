/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.ContinuousOccupationDensity
public import Kallenberg.Internal.LocalTime.BrownianOccupationDensity
public import Kallenberg.Internal.LocalTime.LocalTimeMixtureFunctionals
public import Kallenberg.Internal.LocalTime.MixtureRevuzMeasure
public import Kallenberg.Internal.LocalTime.AdditiveFunctionalRepresentation

/-! # Brownian additive functionals from local times

[kallenberg2021], 29.25. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

variable {Q : Kernel ℝ (ContinuousPath ℝ)} {L : ℝ → ℝ≥0 → ContinuousPath ℝ → ℝ}

/-- Check of `IsOccupationDensityField` and of `IsAdditiveLocalTime`: Brownian motion in `ℝ` has a
field `L` of local times such that, for every level `y`, `L y` is a local time at `y` in the sense
of additive functionals; in particular it is adapted to the uncompleted filtration. Two occupation
density fields are almost surely equal, for all levels and times together. -/
theorem exists_isOccupationDensityField_and_unique (hQ : IsRealBrownianFamily Q) :
    (∃ L : ℝ → ℝ≥0 → ContinuousPath ℝ → ℝ, IsOccupationDensityField Q L ∧
      ∀ y, IsAdditiveLocalTime Q (Filtration.pathRightCont Continuous) ContinuousPath.shift (fun _ ↦ ⊤) (fun t ω ↦ ω.1 t) y (L y)) ∧
      ∀ L L' : ℝ → ℝ≥0 → ContinuousPath ℝ → ℝ, IsOccupationDensityField Q L → IsOccupationDensityField Q L' →
        ∀ x, ∀ᵐ ω ∂Q x, ∀ y t, L y t ω = L' y t ω := by
  exact Kallenberg.Internal.LocalTime.exists_isOccupationDensityField_and_unique hQ

/-- [kallenberg2021], Theorem 29.25 (Volkonsky, McKean and Tanaka), formula (16), for the process
`A` itself: let `L` be the local time of Brownian motion in `ℝ`. A progressive process `A` is a
continuous additive functional iff, for some locally finite measure `ν` on `ℝ`, almost surely
`A_t = ∫ L_t^y ν(dy)` for all `t`. This is the form of (16) for the process `A` itself; to be
progressive is sufficient. A process `A` with this formula need not be adapted, since the filtration
is not completed; and if `A` is only adapted, the additivity can fail, see
`exists_indistinguishable_zero_not_isContinuousPathAdditiveFunctional`, where `ν = 0`. The
implication from left to right holds for every `A`. For the form up to almost sure equality, which
is the one of the book, see `exists_indistinguishable_isContinuousPathAdditiveFunctional_iff`. -/
theorem isContinuousPathAdditiveFunctional_iff_exists_eq_integral_localTime (hQ : IsRealBrownianFamily Q)
    (hL : IsOccupationDensityField Q L) {A : ℝ≥0 → ContinuousPath ℝ → ℝ} (hA : IsProgressive (Filtration.pathRightCont Continuous) A) :
    IsContinuousPathAdditiveFunctional Q A ↔
      ∃ ν : Measure ℝ, IsLocallyFiniteMeasure ν ∧ ∀ x, ∀ᵐ ω ∂Q x, ∀ t, A t ω = ∫ y, L y t ω ∂ν := by
  exact Kallenberg.Internal.LocalTime.isContinuousPathAdditiveFunctional_iff_exists_eq_integral_localTime hQ hL hA

/-- [kallenberg2021], Theorem 29.25, formula (16), for a process up to almost sure equality: any
process `A` is almost surely equal, under every `P_x`, to a continuous additive functional of
Brownian motion in `ℝ` iff, for some locally finite measure `ν` on `ℝ`, almost surely
`A_t = ∫ L_t^y ν(dy)` for all `t`. No measurability of `A` is assumed. The measure `ν` is unique,
and it is the Revuz measure, see `Kallenberg.eq_revuzMeasure_of_eq_integral_localTime`. -/
theorem exists_indistinguishable_isContinuousPathAdditiveFunctional_iff (hQ : IsRealBrownianFamily Q) (hL : IsOccupationDensityField Q L)
    {A : ℝ≥0 → ContinuousPath ℝ → ℝ} :
    (∃ C : ℝ≥0 → ContinuousPath ℝ → ℝ, IsContinuousPathAdditiveFunctional Q C ∧ ∀ x, Indistinguishable (Q x) A C) ↔
      ∃ ν : Measure ℝ, IsLocallyFiniteMeasure ν ∧ ∀ x, ∀ᵐ ω ∂Q x, ∀ t, A t ω = ∫ y, L y t ω ∂ν := by
  exact Kallenberg.Internal.LocalTime.exists_indistinguishable_isContinuousPathAdditiveFunctional_iff hQ hL

/-- [kallenberg2021], Theorem 29.25, existence, in a stronger form: for every locally finite measure
`ν` on `ℝ` there is a perfect continuous additive functional `A` of Brownian motion with
`A_t = ∫ L_t^y ν(dy)` for all `t`, almost surely. -/
theorem exists_isPerfectAdditiveFunctional_eq_integral_localTime (hQ : IsRealBrownianFamily Q) (hL : IsOccupationDensityField Q L)
    (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] :
    ∃ A : ℝ≥0 → ContinuousPath ℝ → ℝ,
      IsPerfectAdditiveFunctional Q (Filtration.pathRightCont Continuous) ContinuousPath.shift (fun _ ↦ ⊤) A ∧
        ∀ x, ∀ᵐ ω ∂Q x, ∀ t, A t ω = ∫ y, L y t ω ∂ν := by
  exact Kallenberg.Internal.LocalTime.exists_isPerfectAdditiveFunctional_eq_integral_localTime hQ hL ν

/-- [kallenberg2021], Theorem 29.25, second part: the locally finite measure `ν` in the
representation `A_t = ∫ L_t^y ν(dy)` is unique, and it is the Revuz measure of `A`. -/
theorem eq_revuzMeasure_of_eq_integral_localTime (hQ : IsRealBrownianFamily Q) (hL : IsOccupationDensityField Q L)
    {A : ℝ≥0 → ContinuousPath ℝ → ℝ} {ν : Measure ℝ} [IsLocallyFiniteMeasure ν]
    (hA : ∀ x, ∀ᵐ ω ∂Q x, ∀ t, A t ω = ∫ y, L y t ω ∂ν) : ν = revuzMeasure volume Q (fun t ω ↦ ω.1 t) A := by
  exact Kallenberg.Internal.LocalTime.eq_revuzMeasure_of_eq_integral_localTime hQ hL hA

end Kallenberg
