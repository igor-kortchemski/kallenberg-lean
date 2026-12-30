/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Adapted
public import Kallenberg.Measure.Localized
public import Kallenberg.Martingale.Definitions
public import Kallenberg.Markov.Definitions
public import Kallenberg.Brownian.Definitions

/-! # Random walks, occupation measures and recurrence: definitions

[kallenberg2021], 12.1 to 12.9. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

/-! ### Definitions -/

namespace MeasureTheory.Measure

/-- [kallenberg2021], before Theorem 12.1: the effective dimension of a random walk with step law
`μ`, the dimension of the linear span of the support of `μ`. -/
noncomputable def effectiveDim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ μ.support)

end MeasureTheory.Measure

namespace ProbabilityTheory

/-- [kallenberg2021], start of Chapter 12: `X` is a random walk under `P` if `X 0 = 0` almost surely
and the steps `X (n + 1) - X n` are independent with the same law. The steps are measurable up to
null sets, and so are the `X n` when the addition of `E` is measurable, as in `ℝᵈ`. The step law is
`P.map (X 1)`. -/
structure IsRandomWalk {Ω E : Type*} {m : MeasurableSpace Ω} [AddCommGroup E] [MeasurableSpace E]
    (X : ℕ → Ω → E) (P : Measure Ω) : Prop where
  zero_ae : ∀ᵐ ω ∂P, X 0 ω = 0
  iIndepFun_step : iIndepFun (fun n ω ↦ X (n + 1) ω - X n ω) P
  identDistrib_step : ∀ n, IdentDistrib (fun ω ↦ X (n + 1) ω - X n ω) (fun ω ↦ X 1 ω - X 0 ω) P P

/-- [kallenberg2021], before Theorem 12.9: `X` is an `𝓕`-random walk if it is a random walk adapted
to `𝓕` and, for every `n`, the step `X (n + 1) - X n` is independent of `𝓕 n`. -/
structure IsRandomWalkFor {Ω E : Type*} {m : MeasurableSpace Ω} [AddCommGroup E] [MeasurableSpace E]
    (X : ℕ → Ω → E) (𝓕 : Filtration ℕ m) (P : Measure Ω) : Prop where
  isRandomWalk : IsRandomWalk X P
  adapted : Adapted 𝓕 X
  indep_step : ∀ n, Indep (𝓕 n) (MeasurableSpace.comap (fun ω ↦ X (n + 1) ω - X n ω) inferInstance) P

section Definitions

variable {Ω E : Type*} {m : MeasurableSpace Ω} [MeasurableSpace E]

/-- [kallenberg2021], before Theorem 12.1: the occupation measure `ξ = ∑_{n ≥ 0} δ_{X n}` of a
process, for each `ω`. The time `0` counts. -/
noncomputable def occupationMeasure (X : ℕ → Ω → E) (ω : Ω) : Measure E :=
  Measure.sum fun n ↦ Measure.dirac (X n ω)

/-- [kallenberg2021], before Theorem 12.1: the intensity `E ξ` of the occupation measure, with
`(E ξ) f = E (ξ f)`. Meant for variables `X n` that are measurable up to null sets. -/
noncomputable def occupationIntensity (X : ℕ → Ω → E) (P : Measure Ω) : Measure E :=
  P.bind (occupationMeasure X)

variable [NormedAddCommGroup E]

omit [MeasurableSpace E] in
/-- [kallenberg2021], before Theorem 12.1: `X` is recurrent if `liminf |X n| = 0` almost surely. The
lower limit is taken in `[0, ∞]`, since a real lower limit has an arbitrary value when `|X n| → ∞`.
-/
def IsRecurrentWalk (X : ℕ → Ω → E) (P : Measure Ω) : Prop :=
  ∀ᵐ ω ∂P, liminf (fun n ↦ ‖X n ω‖ₑ) atTop = 0

omit [MeasurableSpace E] in
/-- [kallenberg2021], before Theorem 12.1: `X` is transient if `|X n| → ∞` almost surely. -/
def IsTransientWalk (X : ℕ → Ω → E) (P : Measure Ω) : Prop :=
  ∀ᵐ ω ∂P, Tendsto (fun n ↦ ‖X n ω‖) atTop atTop

/-- [kallenberg2021], before Theorem 12.1: the recurrence set `A` of `X`, the set of points `x` such
that, for every `ε > 0`, the open ball of radius `ε` around `x` has almost surely infinite
occupation measure. -/
def recurrenceSet (X : ℕ → Ω → E) (P : Measure Ω) : Set E :=
  {x | ∀ ε > 0, ∀ᵐ ω ∂P, occupationMeasure X ω (Metric.ball x ε) = ∞}

end Definitions

open scoped Classical in
/-- The real part of `1 / z` as an element of `[0, ∞]`, with the value `∞` at `z = 0`. Meant for
`0 ≤ re z`. It gives a meaning to the integrand of [kallenberg2021], Corollary 12.7 (i), where the
characteristic function is `1`. -/
noncomputable def extendedReInv (z : ℂ) : ℝ≥0∞ :=
  if z = 0 then ∞ else ENNReal.ofReal (1 / z).re

end ProbabilityTheory
