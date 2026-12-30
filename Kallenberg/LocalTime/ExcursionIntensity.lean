/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.Internal.LocalTime.LawScaling
public import Kallenberg.Internal.LocalTime.CriticalLength
public import Kallenberg.Internal.LocalTime.ThresholdLaws
public import Kallenberg.Internal.LocalTime.FiniteIntensity

/-! # The excursion law

[kallenberg2021], 29.10. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

section Excursions

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S} {X : Ω → CadlagPath S}
  {R : Measure (ℝ≥0 → S)}

/-! ### 29.10: the excursion law -/

section ExcursionLaw

/-- [kallenberg2021], Lemma 29.10 (i): a process that starts at `a` and is regenerative at `a` has
an excursion law `ν` at `a`, and `ν` is σ-finite. It is not needed that the closure of `Ξ` is almost
surely perfect. If `a` is absorbing, then `ν = 0`. -/
theorem exists_isExcursionLaw [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) :
    ∃ ν : Measure (CadlagPath S), IsExcursionLaw a X ν P ∧ SigmaFinite ν := by
  exact Kallenberg.Internal.LocalTime.exists_isExcursionLaw h𝓕 hX h0

omit [IsProbabilityMeasure P] in
/-- [kallenberg2021], Lemma 29.10 (ii): the excursion law is unique up to a normalization, which is
a factor in `(0, ∞)`. -/
theorem exists_eq_smul_of_isExcursionLaw {ν ν' : Measure (CadlagPath S)} (hν : IsExcursionLaw a X ν P) (hν' : IsExcursionLaw a X ν' P) :
    ∃ r : ℝ≥0, 0 < r ∧ ν' = r • ν := by
  exact Kallenberg.Internal.LocalTime.exists_eq_smul_of_isExcursionLaw hν hν'

omit [IsProbabilityMeasure P] [PolishSpace S] [BorelSpace S] in
/-- Check of `IsExcursionLaw`: every normalization of an excursion law is an excursion law. -/
theorem isExcursionLaw_smul {ν : Measure (CadlagPath S)} (hν : IsExcursionLaw a X ν P) {r : ℝ≥0} (hr : 0 < r) :
    IsExcursionLaw a X (r • ν) P := by
  exact Kallenberg.Internal.LocalTime.isExcursionLaw_smul hν hr

/-- [kallenberg2021], Lemma 29.10 (iii): the excursion law is bounded iff the recurrence time is
almost surely positive. The recurrence time is the first return to `a` after the first exit, as
before Theorem 13.13. It is positive if `a` is absorbing, if `X` stays at `a` for an exponential
time, and if the visits to `a` are isolated. It is not needed that the closure of `Ξ` is almost
surely perfect, which would exclude the last case. -/
theorem isFiniteMeasure_iff_ae_returnTime_pos [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {ν : Measure (CadlagPath S)}
    (hν : IsExcursionLaw a X ν P) : IsFiniteMeasure ν ↔ ∀ᵐ ω ∂P, 0 < returnTime a (X ω).1 := by
  exact Kallenberg.Internal.LocalTime.isFiniteMeasure_iff_ae_returnTime_pos h𝓕 hX h0 hν

omit [IsProbabilityMeasure P] [BorelSpace S] in
/-- Check of `IsExcursionLaw`, absorbing case: the excursion law is `0` iff `X` almost surely never
leaves `a`. -/
theorem excursionLaw_eq_zero_iff (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {ν : Measure (CadlagPath S)}
    (hν : IsExcursionLaw a X ν P) : ν = 0 ↔ ∀ᵐ ω ∂P, ∀ t, (X ω).1 t = a := by
  exact Kallenberg.Internal.LocalTime.excursionLaw_eq_zero_iff h0 hν

omit [IsProbabilityMeasure P] [PolishSpace S] [BorelSpace S] in
/-- [kallenberg2021], Lemma 29.10, without the convention of `IsExcursionLaw` for an absorbing
state: if `X` never leaves `a`, then `ĥ = 0`, and the conditions on `ν` for all `h ∈ (0, ĥ)` are
empty: they are satisfied by every measure `ν`, although the closure of `Ξ = ℝ₊` is perfect. So they
do not determine `ν` in this case, as soon as there are two excursion paths. -/
theorem hasLaw_cond_longExcursions_of_ae_eq_const (hX : ∀ᵐ ω ∂P, ∀ t, (X ω).1 t = a) (ν : Measure (CadlagPath S)) :
    criticalExcursionLength a X P = 0 ∧ ∀ h : ℝ≥0, 0 < h → h < criticalExcursionLength a X P →
      ν (longExcursions a h) ≠ 0 ∧ ν (longExcursions a h) ≠ ∞ ∧
        HasLaw (fun ω ↦ (X ω).nthLongExcursion a h 0) (cond ν (longExcursions a h)) P := by
  exact Kallenberg.Internal.LocalTime.hasLaw_cond_longExcursions_of_ae_eq_const hX ν

end ExcursionLaw

end Excursions

end Kallenberg

