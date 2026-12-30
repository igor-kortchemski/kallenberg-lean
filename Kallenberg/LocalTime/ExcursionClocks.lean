/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.Internal.LocalTime.MarkedArrivals
public import Kallenberg.Internal.LocalTime.PoissonRows
public import Kallenberg.Internal.LocalTime.PoissonCounts
public import Kallenberg.Internal.LocalTime.ClockDrift
public import Kallenberg.Internal.LocalTime.HoldingClock
public import Kallenberg.Internal.LocalTime.MatchRows
public import Kallenberg.Internal.LocalTime.ClockSupport
public import Kallenberg.Internal.LocalTime.DenseClock
public import Kallenberg.Internal.LocalTime.ClockExistence
public import Kallenberg.Internal.LocalTime.IdentifyMarks
public import Kallenberg.Internal.LocalTime.ClockScale

/-! # The Poisson process of excursions and the excursion local time

[kallenberg2021], 29.11. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

section Excursions

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S} {X : Ω → CadlagPath S}
  {R : Measure (ℝ≥0 → S)}

/-! ### 29.11: the excursion local time and the excursion point process -/

section LocalTime

variable [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 29.11 (Lévy, Itô), existence: let `X` start at `a` and be regenerative
at `a`, with the closure of `Ξ` almost surely perfect. Then for every excursion law `ν`, that is,
for every normalization, there are a constant `c ≥ 0` and an excursion local time `L`: it is
adapted, non-decreasing, continuous, with support the closure of `Ξ`, one has `Ξ · λ = c L` almost
surely, and the excursions with their `L`-values are the restriction to `[0, L_∞]` of a Poisson
process with intensity `λ ⊗ ν`, on an extension of the probability space. All cases are included:
`a` absorbing (`ν = 0`), `X` staying at `a` for an exponential time (`ν` finite), and `a` left at
once (`ν` infinite). -/
theorem exists_isExcursionLocalTime (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hperf : ∀ᵐ ω ∂P, Perfect (closure ((X ω).timesAt a))) {ν : Measure (CadlagPath S)}
    (hν : IsExcursionLaw a X ν P) :
    ∃ (c : ℝ≥0) (L : ℝ≥0 → Ω → ℝ), IsExcursionLocalTime 𝓕 P a X ν c L := by
  exact Kallenberg.Internal.LocalTime.exists_isExcursionLocalTime h𝓕 hX h0 hperf hν

/-- [kallenberg2021], Theorem 29.11, uniqueness: the product `ν · L` is almost surely unique. Two
excursion local times, with their measures and constants, differ by a normalization `r ∈ (0, ∞)`:
`L' = r L`, `ν' = r⁻¹ ν` and `c' = r⁻¹ c`. Hence `L'_t ν' = L_t ν` for all `t`, almost surely. That
the closure of `Ξ` is perfect follows from the existence of `L`. -/
theorem exists_normalization_of_isExcursionLocalTime (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {ν ν' : Measure (CadlagPath S)} {c c' : ℝ≥0}
    {L L' : ℝ≥0 → Ω → ℝ} (hL : IsExcursionLocalTime 𝓕 P a X ν c L) (hL' : IsExcursionLocalTime 𝓕 P a X ν' c' L') :
    (∃ r : ℝ≥0, 0 < r ∧ ν' = r⁻¹ • ν ∧ c' = r⁻¹ * c ∧ ∀ᵐ ω ∂P, ∀ t, L' t ω = r * L t ω) ∧
      ∀ᵐ ω ∂P, ∀ t, ENNReal.ofReal (L' t ω) • ν' = ENNReal.ofReal (L t ω) • ν := by
  exact Kallenberg.Internal.LocalTime.exists_normalization_of_isExcursionLocalTime h𝓕 hX h0 hL hL'

/-- [kallenberg2021], Theorem 29.11: the measure `ν` of an excursion local time is an excursion law,
the one of Lemma 29.10. -/
theorem isExcursionLaw_of_isExcursionLocalTime (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {ν : Measure (CadlagPath S)} {c : ℝ≥0} {L : ℝ≥0 → Ω → ℝ} (hL : IsExcursionLocalTime 𝓕 P a X ν c L) :
    IsExcursionLaw a X ν P := by
  exact Kallenberg.Internal.LocalTime.isExcursionLaw_of_isExcursionLocalTime h𝓕 hX h0 hL

omit [𝓕.IsRightContinuous] in
/-- Check of `IsExcursionLocalTime`, for the constant `c`: it is `0` iff almost surely `X` spends no
time at `a`. If `ν` is finite, which is the case where `a` is absorbing or `X` stays at `a` for an
exponential time, then `c > 0`, so that `L` is a multiple of the time spent at `a`. -/
theorem excursionLocalTime_const_eq_zero_iff (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {ν : Measure (CadlagPath S)} {c : ℝ≥0} {L : ℝ≥0 → Ω → ℝ}
    (hL : IsExcursionLocalTime 𝓕 P a X ν c L) :
    (c = 0 ↔ ∀ᵐ ω ∂P, lebesgueNNReal ((X ω).timesAt a) = 0) ∧ (IsFiniteMeasure ν → 0 < c) := by
  exact Kallenberg.Internal.LocalTime.excursionLocalTime_const_eq_zero_iff h0 hL

end LocalTime

end Excursions

end Kallenberg

