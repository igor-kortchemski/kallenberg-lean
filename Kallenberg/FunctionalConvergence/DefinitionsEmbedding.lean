/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.EMetricSpace.Weak
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.LimitTheorems.StrongLaws
public import Kallenberg.Brownian.BridgeDefinitions
public import Kallenberg.RandomWalk.Definitions
public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.StochasticCalculus.DefinitionsCovariation

/-! # Definitions for Brownian embeddings and renewal processes

[kallenberg2021], Chapter 22. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

/-! ### Definitions -/

namespace MeasureTheory

/-- [kallenberg2021], before Lemma 22.4: the law `ν_{a, b}` on `{a, b}` with mean `0`. It is
`(b δ_a - a δ_b) / (b - a)` if `a < 0 < b`, and `δ_0` otherwise. Meant for `a ≤ 0 ≤ b`: then it is
the only probability measure on `{a, b}` with mean `0`, see `eq_centeredTwoPoint_iff`. -/
noncomputable def Measure.centeredTwoPoint (a b : ℝ) : Measure ℝ :=
  if a < 0 ∧ 0 < b then ENNReal.ofReal (b / (b - a)) • Measure.dirac a + ENNReal.ofReal (-a / (b - a)) • Measure.dirac b
  else Measure.dirac 0

/-- [kallenberg2021], Lemma 22.5: the first time `t ≥ 0` at which the process `X` is at one of the
random points `α` and `β`. It is `⊤` if there is no such time. The time `0` counts. -/
noncomputable def pairHittingTime {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (α β : Ω → ℝ) : Ω → WithTop ℝ≥0 :=
  debut {p | X p.1 p.2 = α p.2 ∨ X p.1 p.2 = β p.2}

end MeasureTheory

namespace ProbabilityTheory

/-- [kallenberg2021], Theorem 22.1: `B` is a Brownian motion with associated optional times
`0 = τ 0 ≤ τ 1 ≤ ⋯`. There is one filtration `𝓕` for which `B` is a Brownian motion and all the
`τ n` are optional; it may be larger than the filtration induced by `B`. The times are finite. That
`B` embeds a sequence `M` is the relation `M n = B (τ n)`, stated apart. -/
structure IsBrownianWithOptionalTimes {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0) : Prop where
  isFiltrationBrownianReal : IsFiltrationBrownianReal 𝓕 P B
  isStoppingTime : ∀ n, IsStoppingTime 𝓕 fun ω ↦ (τ n ω : WithTop ℝ≥0)
  zero : ∀ ω, τ 0 ω = 0
  monotone : ∀ ω, Monotone fun n ↦ τ n ω

/-- [kallenberg2021], Theorem 22.13 and Corollary 22.14: the renewal process with renewal times
`X 0, X 1, …`, as a nondecreasing step process: `N_t` is the number of `n ≥ 0` with `X n ≤ t`, the
mass of `(-∞, t]` for the occupation measure of `X`. Renewal times that coincide are counted
separately, and the first one counts. For `X n ≥ 0` it is also the mass of `[0, t]`. Meant for
sequences with `X n → ∞`; the value is `0` if there are infinitely many such `n`. -/
noncomputable def renewalCountingProcess {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (occupationMeasure X ω).real (Set.Iic (t : ℝ))

end ProbabilityTheory
