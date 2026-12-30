/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Measure-valued martingales

[kallenberg2021], 27.6. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Corollary 27.6: the random probability measures `π n` form a
measure-valued martingale: `(π n B)_n` is a martingale for every measurable set `B`. The first two
conditions say that `π n` is a random measure, measurable for `𝓕 n`, and almost surely a probability
measure. They must be asked, since the martingales are those of the real numbers `(π n ω).real B`,
which are `0` if `π n ω B = ∞`, and since a measure-valued function whose evaluations are measurable
only almost everywhere need not be measurable. -/
structure IsMeasureMartingale {ι E : Type*} [Preorder ι] [MeasurableSpace E] (π : ι → Ω → Measure E) (𝓕 : Filtration ι m) (P : Measure Ω) :
    Prop where
  measurable : ∀ n, Measurable[𝓕 n] (π n)
  ae_isProbabilityMeasure : ∀ n, ∀ᵐ ω ∂P, IsProbabilityMeasure (π n ω)
  martingale : ∀ B, MeasurableSet B → Martingale (fun n ω ↦ (π n ω).real B) 𝓕 P

end ProbabilityTheory
