/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.LocalTime.VisitTypes
public import Kallenberg.Internal.LocalTime.ClockComparison
public import Kallenberg.Internal.LocalTime.ThresholdLaws
public import Kallenberg.Internal.LocalTime.ClockExistence
public import Kallenberg.Internal.LocalTime.ClockScale

/-! # Auxiliary results: Existence and unique normalization

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.TanakaClocks`.

An excursion local time exists since the set of visits is almost surely perfect, and the local time
of Tanaka's formula is a positive multiple of it. The normalization is unique since a process that
is not almost surely `0` is not a multiple of itself by a constant other than `1`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LocalTime

/-- If a process `L` that is not almost surely `0` is almost surely equal to `r L`, then `r = 1`. -/
theorem ClockUniqueness.eq_one_of_ae_eq_mul {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {L : ℝ≥0 → Ω → ℝ}
    (hpos : ¬ ∀ᵐ ω ∂P, terminalValue L ω = 0) {r : ℝ≥0} (h : ∀ᵐ ω ∂P, ∀ t, L t ω = r * L t ω) : r = 1 := by
  by_contra hr
  refine hpos ?_
  filter_upwards [h] with ω hω
  have h0 (t : ℝ≥0) : L t ω = 0 := by
    by_contra ht
    exact hr (NNReal.coe_eq_one.1 (mul_right_cancel₀ ht ((hω t).symm.trans (one_mul _).symm)))
  simp [terminalValue, h0]

section Normalization

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- An excursion local time that is not almost surely `0` determines its excursion law and its
constant. -/
theorem ClockUniqueness.eq_and_eq_of_isExcursionLocalTime {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {a : S} {X : Ω → CadlagPath S} {R : Measure (ℝ≥0 → S)} {L : ℝ≥0 → Ω → ℝ} (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hpos : ¬ ∀ᵐ ω ∂P, terminalValue L ω = 0)
    {ν ν' : Measure (CadlagPath S)} {c c' : ℝ≥0} (hL : IsExcursionLocalTime 𝓕 P a X ν c L) (hL' : IsExcursionLocalTime 𝓕 P a X ν' c' L) :
    ν' = ν ∧ c' = c := by
  obtain ⟨⟨r, -, hν, hc, hr⟩, -⟩ := exists_normalization_of_isExcursionLocalTime h𝓕 hX h0 hL hL'
  obtain rfl := ClockUniqueness.eq_one_of_ae_eq_mul hpos hr
  exact ⟨by rw [hν, inv_one, one_smul], by rw [hc, inv_one, one_mul]⟩

variable {a : ℝ} {X : Ω → CadlagPath ℝ} {R : Measure (ℝ≥0 → ℝ)} {L : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], Proposition 29.14 (ii): the local time `L` of Tanaka's formula is an excursion
local time of `X` at `a`, for exactly one normalization `ν` of the excursion law, as soon as `L` is
not almost surely `0`. For `h` with `0 < ν D_h < ∞`, this is the normalization where `1 / ν D_h` is
the mean of `L` at the first excursion longer than `h`. -/
theorem existsUnique_isExcursionLocalTime_of_isSemimartingaleLocalTime (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a)
    (hL : IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ (X ω).1 t) a L) (hpos : ¬ ∀ᵐ ω ∂P, terminalValue L ω = 0) :
    ∃! ν : Measure (CadlagPath ℝ), ∃ c : ℝ≥0, IsExcursionLocalTime 𝓕 P a X ν c L := by
  have hperf : ∀ᵐ ω ∂P, Perfect (closure ((X ω).timesAt a)) :=
    (ae_perfect_and_isNowhereDense_timesAt h𝓕 hX h0 hL hpos).mono fun ω h ↦ by rw [h.1.closed.closure_eq]; exact h.1
  obtain ⟨ν₀, hν₀, -⟩ := exists_isExcursionLaw h𝓕 hX h0
  obtain ⟨c₀, L₀, hL₀⟩ := exists_isExcursionLocalTime h𝓕 hX h0 hperf hν₀
  obtain ⟨r, -, -, hr⟩ := exists_pos_eq_mul_of_isSemimartingaleLocalTime h𝓕 hX h0 hL hpos hL₀
  exact ⟨r⁻¹ • ν₀, ⟨r⁻¹ * c₀, hr⟩, fun ν' ⟨_, h'⟩ ↦ (ClockUniqueness.eq_and_eq_of_isExcursionLocalTime h𝓕 hX h0 hpos hr h').1⟩

end Normalization

end Kallenberg.Internal.LocalTime
