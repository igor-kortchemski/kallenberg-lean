/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.Internal.LocalTime.GapIntervals
public import Kallenberg.Internal.LocalTime.GapRanks
public import Kallenberg.Internal.LocalTime.GapPaths
public import Kallenberg.Internal.LocalTime.MarkTests
public import Kallenberg.Internal.LocalTime.MarkMeasure
public import Kallenberg.Internal.LocalTime.GapObservations

/-! # Excursion intervals and numbers of long excursions

[kallenberg2021], 29.9, 29.12. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-! ### Checks of the definitions: gaps -/

section CheckGaps

/-- Check of `gapStarts` and `gapEnd`: if `0` is in the closure of `C`, the complement of the
closure is the disjoint union of the gaps `(s, gapEnd C s)`, and the right end of a gap, if it is
finite, is in the closure. So the gaps are the components of the complement. -/
theorem compl_closure_eq_iUnion_gaps {C : Set ℝ≥0} (h0 : 0 ∈ closure C) :
    (closure C)ᶜ = ⋃ s ∈ gapStarts C, {r : ℝ≥0 | s < r ∧ (r : ℝ≥0∞) < gapEnd C s} ∧
      (gapStarts C).PairwiseDisjoint (fun s ↦ {r : ℝ≥0 | s < r ∧ (r : ℝ≥0∞) < gapEnd C s}) ∧
      ∀ s ∈ gapStarts C, ∀ t : ℝ≥0, gapEnd C s = t → t ∈ closure C := by
  exact Kallenberg.Internal.LocalTime.compl_closure_eq_iUnion_gaps h0

/-- Check of `gapEnd`: there is at most one gap of infinite length, and it is the last gap. -/
theorem le_of_gapEnd_eq_top {C : Set ℝ≥0} {s : ℝ≥0} (hs : gapEnd C s = ⊤) : ∀ s' ∈ gapStarts C, s' ≤ s := by
  exact Kallenberg.Internal.LocalTime.le_of_gapEnd_eq_top hs

/-- Check of `nthLongGapStart`: for `h > 0`, the finite values enumerate the left ends of the gaps
longer than `h`, in increasing order. -/
theorem range_nthLongGapStart {C : Set ℝ≥0} {h : ℝ≥0} (hh : 0 < h) :
    {s : ℝ≥0 | ∃ n, nthLongGapStart C h n = s} = longGapStarts C h ∧
      ∀ n, nthLongGapStart C h (n + 1) ≠ ⊤ → nthLongGapStart C h n < nthLongGapStart C h (n + 1) := by
  exact Kallenberg.Internal.LocalTime.range_nthLongGapStart hh

end CheckGaps

/-! ### Checks of the definitions: excursions of a path -/

section CheckPaths

variable {S : Type*} [TopologicalSpace S] {a : S}

/-- Check of `CadlagPath.excursionFrom`: on a gap with left end `s` and right end `τ`, the excursion
is the book's `θ_s x^τ`: its value at the time `r` is `x_{(s + r) ∧ τ}`. The reason is that
`x_τ = a` if `τ < ∞`, by right-continuity. -/
theorem excursionFrom_apply [T1Space S] {x : CadlagPath S} {s : ℝ≥0} (hs : s ∈ gapStarts (x.timesAt a)) (r : ℝ≥0) :
    (x.excursionFrom a s).1 r = x.1 (min ((s + r : ℝ≥0) : ℝ≥0∞) (gapEnd (x.timesAt a) s)).toNNReal := by
  exact Kallenberg.Internal.LocalTime.excursionFrom_apply hs r

/-- Check of `excursionPaths` and `CadlagPath.excursionLength`: the excursion on a gap `(s, τ)` is
in `D₀`, and its length is `τ - s`. -/
theorem excursionFrom_mem_excursionPaths {x : CadlagPath S} {s : ℝ≥0} (hs : s ∈ gapStarts (x.timesAt a)) :
    x.excursionFrom a s ∈ excursionPaths a ∧ s + (x.excursionFrom a s).excursionLength a = gapEnd (x.timesAt a) s := by
  exact Kallenberg.Internal.LocalTime.excursionFrom_mem_excursionPaths hs

/-- Check of `longExcursions`: `D_0` is the whole excursion space. -/
theorem longExcursions_zero : longExcursions a 0 = excursionPaths a := by
  exact Kallenberg.Internal.LocalTime.longExcursions_zero

/-- Check of `CadlagPath.longExcursionCount`: it is the number of the gaps longer than `h`, the
infinite one included. -/
theorem longExcursionCount_eq_encard (x : CadlagPath S) (h : ℝ≥0) :
    x.longExcursionCount a h = (longGapStarts (x.timesAt a) h).encard := by
  exact Kallenberg.Internal.LocalTime.longExcursionCount_eq_encard x h

/-- Check of `returnTime` against `inf {t > 0 ; x_t = a}`: if the closure of `Ξ` is perfect and
`0 ∈ Ξ`, then the second one is always `0`. So Lemma 29.10 (iii) would fail with the first return
time in place of the recurrence time. -/
theorem excursionLength_eq_zero_of_perfect_closure {x : CadlagPath S} (hx : Perfect (closure (x.timesAt a))) (h0 : x.1 0 = a) :
    x.excursionLength a = 0 := by
  exact Kallenberg.Internal.LocalTime.excursionLength_eq_zero_of_perfect_closure hx h0

variable [PolishSpace S] [MeasurableSpace S] [BorelSpace S]

/-- Check of `longExcursions`: the set `D_h` is measurable for the completion of every s-finite
measure on the path space. -/
theorem nullMeasurableSet_longExcursions (h : ℝ≥0) (ν : Measure (CadlagPath S)) [SFinite ν] :
    NullMeasurableSet (longExcursions a h) ν := by
  exact Kallenberg.Internal.LocalTime.nullMeasurableSet_longExcursions h ν

/-- [kallenberg2021], before Proposition 29.12: `A ↦ η_t A` is a measure on `D₀`, for every
`t ∈ [0, ∞]`. The equality is for all sets `A`, not only for the measurable ones. -/
theorem exists_measure_eq_excursionCount (x : CadlagPath S) (t : ℝ≥0∞) :
    ∃ η : Measure (CadlagPath S), η (excursionPaths a)ᶜ = 0 ∧ ∀ A, η A = x.excursionCount a t A := by
  exact Kallenberg.Internal.LocalTime.exists_measure_eq_excursionCount x t

/-- [kallenberg2021], before Proposition 29.12: the process `t ↦ η_t` is adapted: for a measurable
set `A` of paths, the number of excursions in `A` completed at the time `t` is `𝓕 t`-measurable. The
completeness of the filtration is used. -/
theorem measurable_excursionCount {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} (h𝓕 : 𝓕.IsCompleteFor P) {X : Ω → CadlagPath S} (hX : Adapted 𝓕 fun t ω ↦ (X ω).1 t) (t : ℝ≥0)
    {A : Set (CadlagPath S)} (hA : MeasurableSet A) : Measurable[𝓕 t] fun ω ↦ (X ω).excursionCount a t A := by
  exact Kallenberg.Internal.LocalTime.measurable_excursionCount h𝓕 hX t hA

end CheckPaths

end Kallenberg

