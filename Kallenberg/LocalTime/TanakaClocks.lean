/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.LocalTime.VisitTypes
public import Kallenberg.Internal.LocalTime.ClockRescaling
public import Kallenberg.Internal.LocalTime.TanakaRestart
public import Kallenberg.Internal.LocalTime.ClockRatio
public import Kallenberg.Internal.LocalTime.ClockComparison
public import Kallenberg.Internal.LocalTime.ClockUniqueness

/-! # The two local times of a Brownian motion agree

[kallenberg2021], 29.14. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v

namespace Kallenberg

/-! ### 29.14: the semi-martingale local time and the excursion local time -/

section Reconciliation

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {a : ℝ} {X : Ω → CadlagPath ℝ} {R : Measure (ℝ≥0 → ℝ)} {L : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], Proposition 29.14 (i): let `X` be a continuous semi-martingale that starts at
`a` and is regenerative at `a`, and let `L` be its local time at `a`, given by Tanaka's formula. If
`L` is not almost surely `0`, then `Ξ` is almost surely perfect and nowhere dense. That `X` is a
continuous semi-martingale is contained in the existence of `L`. The condition on `L` is needed: it
excludes `X ≡ a` and `X_t = a + t`. -/
theorem ae_perfect_and_isNowhereDense_timesAt (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hL : IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ (X ω).1 t) a L)
    (hpos : ¬ ∀ᵐ ω ∂P, terminalValue L ω = 0) :
    ∀ᵐ ω ∂P, Perfect ((X ω).timesAt a) ∧ IsNowhereDense ((X ω).timesAt a) := by
  exact Kallenberg.Internal.LocalTime.ae_perfect_and_isNowhereDense_timesAt h𝓕 hX h0 hL hpos

/-- [kallenberg2021], Proposition 29.14 (ii): the local time `L` of Tanaka's formula is an excursion
local time of `X` at `a`, for exactly one normalization `ν` of the excursion law, as soon as `L` is
not almost surely `0`. For `h` with `0 < ν D_h < ∞`, this is the normalization where `1 / ν D_h` is
the mean of `L` at the first excursion longer than `h`. -/
theorem existsUnique_isExcursionLocalTime_of_isSemimartingaleLocalTime (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a)
    (hL : IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ (X ω).1 t) a L) (hpos : ¬ ∀ᵐ ω ∂P, terminalValue L ω = 0) :
    ∃! ν : Measure (CadlagPath ℝ), ∃ c : ℝ≥0, IsExcursionLocalTime 𝓕 P a X ν c L := by
  exact Kallenberg.Internal.LocalTime.existsUnique_isExcursionLocalTime_of_isSemimartingaleLocalTime h𝓕 hX h0 hL hpos

/-- [kallenberg2021], Proposition 29.14 (ii), the form of its proof: if `L'` is any excursion local
time of `X` at `a`, with excursion law `ν'` and constant `c'`, then `L = r L'` for a constant `r`.
The constant is not `0`, and `L` is the excursion local time for `r⁻¹ ν'`. -/
theorem exists_pos_eq_mul_of_isSemimartingaleLocalTime (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hL : IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ (X ω).1 t) a L)
    (hpos : ¬ ∀ᵐ ω ∂P, terminalValue L ω = 0) {ν' : Measure (CadlagPath ℝ)} {c' : ℝ≥0} {L' : ℝ≥0 → Ω → ℝ}
    (hL' : IsExcursionLocalTime 𝓕 P a X ν' c' L') :
    ∃ r : ℝ≥0, 0 < r ∧ (∀ᵐ ω ∂P, ∀ t, L t ω = r * L' t ω) ∧ IsExcursionLocalTime 𝓕 P a X (r⁻¹ • ν') (r⁻¹ * c') L := by
  exact Kallenberg.Internal.LocalTime.exists_pos_eq_mul_of_isSemimartingaleLocalTime h𝓕 hX h0 hL hpos hL'

omit [𝓕.IsRightContinuous] in
/-- Check of the hypothesis of Proposition 29.14: an excursion local time of a process started at
`a` is almost surely not `0`. So a semi-martingale local time that is almost surely `0` is never an
excursion local time, for any normalization. Thus the factor `r` in
`exists_pos_eq_mul_of_isSemimartingaleLocalTime` is positive. The constant `c` can be `0`, as for
Brownian motion. -/
theorem ae_terminalValue_pos_of_isExcursionLocalTime (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {ν : Measure (CadlagPath ℝ)} {c : ℝ≥0}
    (hL : IsExcursionLocalTime 𝓕 P a X ν c L) : ∀ᵐ ω ∂P, 0 < terminalValue L ω := by
  exact Kallenberg.Internal.LocalTime.ae_terminalValue_pos_of_isExcursionLocalTime h0 hL

end Reconciliation

end Kallenberg

