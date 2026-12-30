/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.FunctionalSolutions
public import Kallenberg.StochasticEquations.StochasticEquations
public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Probability.Process.Predictable

/-! # Definition: strong solutions for an arbitrary filtration

[kallenberg2021], 32.1, 32.14. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology

universe u v

/-! ### Definition: strong solutions on an arbitrary filtration -/

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {d r : ℕ}

/-- [kallenberg2021], after Lemma 32.1, with a convention for arbitrary filtrations. Given an
`𝓕`-Brownian motion `B` and an `𝓕 0`-measurable initial vector `ξ`, the following conditions express
that `X` is a strong solution on the completed space with a predictable representative on the
original space. The Brownian property for `𝓕` itself is an external assumption on the triple:
* `X` is adapted to the completion of `𝓕`;
* `(X, B)` solves the equation for the usual augmentation of `𝓕` and the completed measure;
* `X_0 = ξ` almost surely;
* almost surely `X = Y` at all times, for some process `Y` that is predictable for `𝓕` itself, hence
  adapted to `𝓕`, and starts at `ξ` for every `ω`. The paths of `Y` are continuous almost surely,
  but perhaps not for every `ω`.

The last condition implies the first and the third. For `𝓕 0`-measurable `ξ`, the first three
conditions imply the last, see `Kallenberg.isStrongSolution_iff_of_measurable_initial`. For a
right-continuous and complete filtration this is equivalent to `IsSDESolution` together with
`X_0 = ξ` almost surely, see `Kallenberg.isStrongSolution_iff_isSDESolution`. -/
structure IsStrongSolution (σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ)
    (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))) (ξ : Ω → Fin d → ℝ)
    (X : Ω → C(ℝ≥0, Fin d → ℝ)) : Prop where
  adapted_completed : Adapted (𝓕.completed P) fun t ω ↦ X ω t
  isSDESolution_augmentation : IsSDESolution (Ω := NullMeasurableSpace Ω P) σ b (𝓕.augmentation P) P.completion B X
  ae_eq_initial : ∀ᵐ ω ∂P, X ω 0 = ξ ω
  exists_isStronglyPredictable : ∃ Y : ℝ≥0 → Ω → Fin d → ℝ, IsStronglyPredictable 𝓕 Y ∧ (∀ ω, Y 0 ω = ξ ω) ∧
    Indistinguishable P (fun t ω ↦ X ω t) Y

end MeasureTheory
