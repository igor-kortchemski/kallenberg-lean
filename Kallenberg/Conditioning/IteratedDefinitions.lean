/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Kernel.CondDistrib

/-! # Iterated conditional laws: definition

[kallenberg2021], 8.15.

The definition is stated with kernels on the value spaces of the random elements. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

variable {Ω S T U : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSpace T]
  [MeasurableSpace U]

/-- [kallenberg2021], before Theorem 8.15: `ν` is a version of the iterated conditional law
`P(ζ ∈ · | η | ξ)`: for almost every `s`, `ν (s, ·)` disintegrates the conditional law of `(η, ζ)`
given `ξ = s` with respect to its first marginal. -/
def IsIteratedCondDistrib [StandardBorelSpace T] [Nonempty T] [StandardBorelSpace U] [Nonempty U]
    (ν : Kernel (S × T) U) [IsMarkovKernel ν] (ξ : Ω → S) (η : Ω → T) (ζ : Ω → U) (P : Measure Ω)
    [IsFiniteMeasure P] : Prop :=
  ∀ᵐ s ∂P.map ξ, condDistrib (fun ω ↦ (η ω, ζ ω)) ξ P s =
    (condDistrib (fun ω ↦ (η ω, ζ ω)) ξ P s).fst ⊗ₘ ν.comap (Prod.mk s) measurable_prodMk_left

end ProbabilityTheory
