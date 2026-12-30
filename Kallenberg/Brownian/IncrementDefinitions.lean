/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Order.LocalExtr
public import Kallenberg.Martingale.Definitions
public import Kallenberg.Markov.Definitions
public import Kallenberg.Brownian.Definitions
public import Kallenberg.Markov.PathSpaceDefinitions

/-! # Independent future increments and reflected processes: definitions

[kallenberg2021], 14.10 to 14.16.

Other chapters use some of these definitions. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace ProbabilityTheory

section Definitions

variable {Ω E : Type*} {m : MeasurableSpace Ω} [MeasurableSpace E]

/-- [kallenberg2021], after Proposition 14.10: `X` is adapted to `𝓕` and, for every `s ≥ 0`, the
whole process `X (s + t) - X s`, `t ≥ 0`, is independent of `𝓕 s`. An `𝓕`-Brownian motion is a
Brownian motion with this property. -/
structure HasIndepFutureIncrements [Sub E] (X : ℝ≥0 → Ω → E) (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) :
    Prop where
  adapted : Adapted 𝓕 X
  indep : ∀ s, Indep (MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X (s + t) ω - X s ω) inferInstance)
    (𝓕 s) P

/-- The kernel `x ↦ P_x`, where `P_x` is the law of the process `x + X` on the path space. When `X`
is a Brownian motion, `P_x` is the law of a Brownian motion started from `x`. Meant for a
probability measure `P` and measurable variables `X t`. -/
noncomputable def translateKernel {ι : Type*} [Add E] (X : ι → Ω → E) (P : Measure Ω) :
    Kernel E (ι → E) :=
  (Kernel.id ×ₖ Kernel.const E (P.map fun ω t ↦ X t ω)).map fun p t ↦ p.1 + p.2 t

/-- [kallenberg2021], Proposition 14.13: the maximum process `M t = sup_{s ≤ t} X s`. Meant for
paths that are bounded on `[0, t]`; the supremum of an unbounded set of real numbers is `0` in Lean.
-/
noncomputable def maxProcess (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ⨆ s : Set.Iic t, X s ω

/-- [kallenberg2021], Lemma 14.14: the process `X_{t ∧ τ} - (X t - X_{t ∧ τ})`, reflected at the
time `τ`. Where `τ = ⊤`, it is `X`. -/
noncomputable def reflectedProcess (X : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  stoppedProcess X τ t ω - (X t ω - stoppedProcess X τ t ω)

/-- [kallenberg2021], before Theorem 14.16: the arcsine law, the law of `sin² α` for `α` uniform on
`(0, 2π)`. -/
noncomputable def arcsineLaw : Measure ℝ :=
  (ProbabilityTheory.cond volume (Set.Ioo 0 (2 * Real.pi))).map fun α ↦ Real.sin α ^ 2

end Definitions

end ProbabilityTheory
