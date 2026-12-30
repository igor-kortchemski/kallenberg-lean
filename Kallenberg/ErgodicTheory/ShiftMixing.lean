/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.ShiftTailMixing
public import Kallenberg.Internal.ErgodicTheory.SpaceTimeHarmonicFunctions

/-! # Tail fields and mixing for shifts

[kallenberg2021], 26.10. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### Checks of the definitions: tail σ-field, mixing, strong ergodicity -/

section ChecksErgodicity

variable {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], before Theorem 26.10: on the space of all paths, `𝓣_t = σ(θ_t)` is generated
by the values `X_s` with `s ≥ t`. The time set is `ℝ≥0` or `ℕ`, or any other one with the same order
properties. -/
theorem shiftTail_shiftPath_eq {ι : Type*} [AddCommMonoid ι] [PartialOrder ι] [CanonicallyOrderedAdd ι] :
    MeasurableSpace.shiftTail (shiftPath : ι → (ι → S) → ι → S) =
      ⨅ t : ι, ⨆ s ≥ t, MeasurableSpace.comap (fun x : ι → S ↦ x s) inferInstance := by
  exact Kallenberg.Internal.ErgodicTheory.shiftTail_shiftPath_eq

/-- Check of `IsShiftMixing`, and the equivalence of (i) and (ii) in Theorem 26.10 for a single law:
a law `P` is mixing iff the tail σ-field is trivial under `P`. Here `ℝ≥0` can be replaced by `ℕ`,
see `isShiftMixing_iff_shiftTail_nat`. -/
theorem isShiftMixing_iff_shiftTail {Ω : Type*} {m : MeasurableSpace Ω} {θ : ℝ≥0 → Ω → Ω} (hθ : ∀ t, Measurable (θ t))
    (hadd : ∀ s t ω, θ s (θ t ω) = θ (s + t) ω) (P : Measure Ω) [IsProbabilityMeasure P] :
    IsShiftMixing θ P ↔ ∀ A, MeasurableSet[MeasurableSpace.shiftTail θ] A → P A = 0 ∨ P A = 1 := by
  exact Kallenberg.Internal.ErgodicTheory.isShiftMixing_iff_shiftTail hθ hadd P

/-- The version of `isShiftMixing_iff_shiftTail` in discrete time. -/
theorem isShiftMixing_iff_shiftTail_nat {Ω : Type*} {m : MeasurableSpace Ω} {θ : ℕ → Ω → Ω} (hθ : ∀ n, Measurable (θ n))
    (hadd : ∀ i j ω, θ i (θ j ω) = θ (i + j) ω) (P : Measure Ω) [IsProbabilityMeasure P] :
    IsShiftMixing θ P ↔ ∀ A, MeasurableSet[MeasurableSpace.shiftTail θ] A → P A = 0 ∨ P A = 1 := by
  exact Kallenberg.Internal.ErgodicTheory.isShiftMixing_iff_shiftTail_nat hθ hadd P

/-- Check of `IsStronglyErgodic`: the chain whose steps are independent with law `ν` is strongly
ergodic, and the chain on `{0, 1}` which never moves is not. -/
theorem isStronglyErgodic_const_and_not_id (ν : Measure S) [IsProbabilityMeasure ν] :
    IsStronglyErgodic shiftPath (Kernel.const S ν).pathKernel ∧ ¬ IsStronglyErgodic shiftPath (Kernel.id : Kernel Bool Bool).pathKernel := by
  exact Kallenberg.Internal.ErgodicTheory.isStronglyErgodic_const_and_not_id ν

/-- [kallenberg2021], before formula (5) of Chapter 26: a function of the state alone is bounded and
space-time invariant iff it is bounded, measurable and invariant, or harmonic: `f = T_t f` for all
`t`. -/
theorem isSpaceTimeInvariant_fst_iff {ι : Type*} [AddMonoid ι] [MeasurableSpace ι] {κ : ι → Kernel S S} (f : S → ℝ) :
    IsSpaceTimeInvariant κ (fun p : S × ι ↦ f p.1) ↔
      Measurable f ∧ (∃ C, ∀ x, |f x| ≤ C) ∧ ∀ t x, f x = (κ t).transitionOp f x := by
  exact Kallenberg.Internal.ErgodicTheory.isSpaceTimeInvariant_fst_iff f

end ChecksErgodicity

end Kallenberg

