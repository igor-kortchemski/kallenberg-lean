/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.Internal.LocalTime.VisitRestart
public import Kallenberg.Internal.LocalTime.LastReturn
public import Kallenberg.Internal.LocalTime.StoppedMarks
public import Kallenberg.Internal.LocalTime.GeometricCount
public import Kallenberg.Internal.LocalTime.GeometricMean

/-! # The sequence of the long excursions

[kallenberg2021], 29.9. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

section Excursions

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S} {X : Ω → CadlagPath S}
  {R : Measure (ℝ≥0 → S)}

/-! ### 29.9: long excursions -/

section LongExcursions

variable [𝓕.IsRightContinuous]

/-- [kallenberg2021], Lemma 29.9, first part: let `X` start at `a` and be regenerative at `a`, and
let `h > 0`, or `h ≥ 0` if the recurrence time is almost surely positive. Then exactly one of the
three cases of `LongExcursionCase` occurs: `κ_h = 0` almost surely, or `κ_h = ∞` almost surely, or
`κ_h` is geometric with mean in `[1, ∞)`. -/
theorem existsUnique_longExcursionCase (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {h : ℝ≥0} (hh : 0 < h ∨ ∀ᵐ ω ∂P, 0 < returnTime a (X ω).1) :
    ∃! i, LongExcursionCase a X h P i := by
  exact Kallenberg.Internal.LocalTime.existsUnique_longExcursionCase h𝓕 hX h0 hh

/-- [kallenberg2021], Lemma 29.9, last part: if there are excursions longer than `h`, they are
i.i.d. As their number `κ_h` is random, this means that, on an extension of the probability space,
they are the beginning of an i.i.d. sequence `Y 0, Y 1, …` of paths, stopped at its first term of
infinite length: almost surely, for every `n`, there are more than `n` excursions longer than `h`
iff `Y 0, …, Y (n - 1)` have finite lengths, and then the excursion number `n` is `Y n`. The
stopping index is determined by the sequence and need not be independent of it. -/
theorem exists_iid_eq_nthLongExcursion (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {h : ℝ≥0} (hh : 0 < h ∨ ∀ᵐ ω ∂P, 0 < returnTime a (X ω).1)
    (hκ : ¬ ∀ᵐ ω ∂P, (X ω).longExcursionCount a h = 0) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → CadlagPath S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, Measurable (Y n)) ∧ iIndepFun Y P' ∧
        (∀ n, P'.map (Y n) = P'.map (Y 0)) ∧
        ∀ᵐ ω ∂P', ∀ n : ℕ, ((n : ℕ∞) < (X (π ω)).longExcursionCount a h ↔ ∀ j < n, (Y j ω).excursionLength a ≠ ⊤) ∧
          ((n : ℕ∞) < (X (π ω)).longExcursionCount a h → (X (π ω)).nthLongExcursion a h n = Y n ω) := by
  exact Kallenberg.Internal.LocalTime.exists_iid_eq_nthLongExcursion h𝓕 hX h0 hh hκ

/-- [kallenberg2021], Lemma 29.9, closing clause: almost surely, if the number `κ_h` of the
excursions longer than `h` is finite and not `0`, then the last one has infinite length. In the case
(iii) of the lemma, `κ_h` is almost surely finite and at least `1`. -/
theorem ae_excursionLength_nthLongExcursion_eq_top (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {h : ℝ≥0}
    (hh : 0 < h ∨ ∀ᵐ ω ∂P, 0 < returnTime a (X ω).1) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, (X ω).longExcursionCount a h = (n + 1 : ℕ) → ((X ω).nthLongExcursion a h n).excursionLength a = ⊤ := by
  exact Kallenberg.Internal.LocalTime.ae_excursionLength_nthLongExcursion_eq_top h𝓕 hX h0 hh

omit [IsProbabilityMeasure P] in
/-- Check of `LongExcursionCase`: in the case (iii), with the parameter `p`, the mean of `κ_h` is
`m_h = 1 / p`, a number in `[1, ∞)`. -/
theorem lintegral_eq_inv_of_hasLaw_geometricMeasure_succ {κ : Ω → ℕ∞} {p : unitInterval} (hp : p ≠ 0)
    (hκ : HasLaw κ ((geometricMeasure p).map fun n : ℕ ↦ ((n + 1 : ℕ) : ℕ∞)) P) :
    ∫⁻ ω, (κ ω : ℝ≥0∞) ∂P = (ENNReal.ofReal p)⁻¹ ∧ 1 ≤ (ENNReal.ofReal p)⁻¹ ∧ (ENNReal.ofReal p)⁻¹ < ∞ := by
  exact Kallenberg.Internal.LocalTime.lintegral_eq_inv_of_hasLaw_geometricMeasure_succ hp hκ

end LongExcursions

end Excursions

end Kallenberg

