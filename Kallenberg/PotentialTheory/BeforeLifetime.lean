/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.BoundedStops
public import Kallenberg.Internal.PotentialTheory.ContinuousDrift
public import Kallenberg.Internal.PotentialTheory.DriftUniqueness
public import Kallenberg.Internal.PotentialTheory.LiveCompletion
public import Kallenberg.Internal.PotentialTheory.RawIncreasing
public import Kallenberg.Internal.PotentialTheory.StopCompensation

/-! # Local martingales and compensators before a lifetime

[kallenberg2021], 34.29 to 34.32. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions: additive functionals of the killed motion, functionals induced by a measure -/

namespace Kallenberg

/-! ### Checks of the definitions: local martingales and compensators on `[0, ζ)` -/

section Before

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} {ζ : Ω → WithTop ℝ≥0}

/-- Check of `IsContinuousLocalMartingaleBefore`: for a right-continuous filtration, the times
announcing `ζ` can be chosen so that the stopped and centered processes are bounded martingales. -/
theorem isContinuousLocalMartingaleBefore_iff_exists_bounded_martingale [IsProbabilityMeasure P] [𝓕.IsRightContinuous] {M : ℝ≥0 → Ω → ℝ} :
    IsContinuousLocalMartingaleBefore 𝓕 P ζ M ↔
      ∃ (N : ℝ≥0 → Ω → ℝ) (σ : ℕ → Ω → WithTop ℝ≥0), IsAnnouncedBy 𝓕 P ζ σ ∧
        (∀ n, StronglyAdapted 𝓕 (stoppedProcess N (σ n)) ∧ Martingale (fun t ω ↦ stoppedProcess N (σ n) t ω - N 0 ω) 𝓕 P ∧
          (∀ᵐ ω ∂P, Continuous fun t ↦ stoppedProcess N (σ n) t ω) ∧ ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ t, |stoppedProcess N (σ n) t ω - N 0 ω| ≤ C) ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → M t ω = N t ω := by
  exact Kallenberg.Internal.PotentialTheory.isContinuousLocalMartingaleBefore_iff_exists_bounded_martingale

/-- Check of `IsContinuousLocalMartingaleBefore`: for `ζ = ∞` and a right-continuous filtration, it
is the usual notion, up to indistinguishability. -/
theorem isContinuousLocalMartingaleBefore_top_iff [IsProbabilityMeasure P] [𝓕.IsRightContinuous] {M : ℝ≥0 → Ω → ℝ} :
    IsContinuousLocalMartingaleBefore 𝓕 P (fun _ ↦ ⊤) M ↔ ∃ N, IsContinuousLocalMartingale 𝓕 P N ∧ Indistinguishable P M N := by
  exact Kallenberg.Internal.PotentialTheory.isContinuousLocalMartingaleBefore_top_iff

/-- Check of `IsCompensatorBefore`: a compensator on `[0, ∞)` is one for the lifetime `ζ = ∞`. -/
theorem isCompensatorBefore_top_of_isCompensator {Y A : ℝ≥0 → Ω → ℝ} (h : IsCompensator 𝓕 P Y A) : IsCompensatorBefore 𝓕 P (fun _ ↦ ⊤) Y A := by
  exact Kallenberg.Internal.PotentialTheory.isCompensatorBefore_top_of_isCompensator h

/-- Check of `IsCompensatorBefore`: for a probability measure, a right-continuous filtration and an
adapted process `Y` which is almost surely continuous on `[0, ζ)`, `A` is a compensator of `Y` on
`[0, ζ)` iff, almost surely, `A` starts at `0` where `0 < ζ` and is nondecreasing and continuous on
`[0, ζ)`, and `Y - A` is a continuous local martingale on `[0, ζ)`. So the compensator of a
continuous process is continuous. For `Y = -f(X)`, the last condition is that `f(X) + A` be a
continuous local martingale on `[0, ζ)`. -/
theorem isCompensatorBefore_iff_of_ae_continuousOn [IsProbabilityMeasure P] [𝓕.IsRightContinuous] {Y A : ℝ≥0 → Ω → ℝ} (hY : Adapted 𝓕 Y)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ ω}) :
    IsCompensatorBefore 𝓕 P ζ Y A ↔
      (∀ᵐ ω ∂P, (0 < ζ ω → A 0 ω = 0) ∧ MonotoneOn (fun t ↦ A t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ ω} ∧
        ContinuousOn (fun t ↦ A t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ ω}) ∧
        IsContinuousLocalMartingaleBefore 𝓕 P ζ fun t ω ↦ Y t ω - A t ω := by
  exact Kallenberg.Internal.PotentialTheory.isCompensatorBefore_iff_of_ae_continuousOn hY hc

/-- The compensator on `[0, ζ)` is almost surely unique. This is used in 34.29 to 34.32. -/
theorem ae_eq_of_isCompensatorBefore [IsProbabilityMeasure P] {Y A B : ℝ≥0 → Ω → ℝ} (hA : IsCompensatorBefore 𝓕 P ζ Y A)
    (hB : IsCompensatorBefore 𝓕 P ζ Y B) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → A t ω = B t ω := by
  exact Kallenberg.Internal.PotentialTheory.ae_eq_of_isCompensatorBefore hA hB

end Before

end Kallenberg
