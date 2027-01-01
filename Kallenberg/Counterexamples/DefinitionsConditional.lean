/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Compensator.DiscountedDefinitions

/-! # Two conditions for the counterexamples on compensators and bridges

[kallenberg2021], 10.24 and 19.9. They are used in `Kallenberg.Counterexamples.JumpSemigroups` and
`Kallenberg.Counterexamples.PathFunctionals`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Kallenberg

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], Theorem 10.24, with formula (5) taken literally for `ζ` in place of `μ`: the
conditions are those of `MeasureTheory.IsDiscountedCompensator`, except that the denominator at time
`r` is the tail `ζ ([r, ∞) × S)`, and not `1 - ζ ((0, r) × S)`. The two denominators are equal if
`ζ` has total mass `1`. The weight is infinite where the tail is `0`; those times have `ζ`-mass `0`.
-/
structure IsTailDiscountedCompensator {S : Type*} [MeasurableSpace S] [Bornology S] (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (τ : Ω → WithTop ℝ≥0)
    (η ζ : Ω → Measure (ℝ≥0 × S)) : Prop where
  isMarkedRandomMeasure : IsMarkedRandomMeasure ζ
  isPredictableMeasure : IsPredictableMeasure 𝓕 ζ
  measure_univ_le_one : ∀ᵐ ω ∂P, ζ ω Set.univ ≤ 1
  measure_gt_eq_zero : ∀ᵐ ω ∂P, ζ ω {p | τ ω < p.1} = 0
  ae_eq : ∀ᵐ ω ∂P, η ω = weightedMeasure (fun r ω _ ↦ (ζ ω (Set.Ici r ×ˢ Set.univ))⁻¹) ζ ω

end Kallenberg

namespace ProbabilityTheory

/-- [kallenberg2021], before Theorem 19.9: `X` is an `𝓕`-Brownian bridge in the sense of the
conditional definition, with any initial value. It is adapted, and for every `t < 1`, given `𝓕 t`,
it is on `[t, 1]` a Brownian bridge from `(t, X_t)` to `(1, 0)`; and `X = 0` from the time `1` on.
These are the conditions of `IsFiltrationBrownianBridge`, without `X 0 = 0`. -/
structure IsConditionalBrownianBridge {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : Adapted 𝓕 X
  isBrownianBridgeReal : ∀ t : ℝ≥0, t < 1 → IsBrownianBridgeReal (bridgeFuture X t) P
  indep : ∀ t : ℝ≥0, t < 1 → Indep (MeasurableSpace.comap (fun ω s ↦ bridgeFuture X t s ω) inferInstance) (𝓕 t) P
  eq_zero : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 1 ≤ t → X t ω = 0

end ProbabilityTheory
