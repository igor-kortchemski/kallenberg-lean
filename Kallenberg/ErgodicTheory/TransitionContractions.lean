/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsContractions
public import Mathlib.Probability.Kernel.Invariance
public import Kallenberg.ErgodicTheory.TransitionOperators
public import Kallenberg.Internal.ErgodicTheory.TransitionOperatorLp

/-! # Transition operators as positive contractions

[kallenberg2021], 26.1. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}

/-- [kallenberg2021], Lemma 26.1 (i), the evaluation of the transition operator on `L^p`: if `ν` is
invariant for the probability kernel `κ`, then for every `p` in `[1, ∞]` and `f` in `L^p(ν)`, one
has `T f(x) = ∫ f(y) κ(x, dy)` for almost every `x`. The measure `ν` can be infinite, and need not
be σ-finite. -/
theorem coeFn_transitionLp (hν : κ.Invariant ν) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℝ p ν) :
    κ.transitionLp ν p f =ᵐ[ν] κ.transitionOp f := by
  exact Kallenberg.Internal.ErgodicTheory.coeFn_transitionLp hν p f

omit [IsMarkovKernel κ] in
/-- The evaluation formula determines the transition operator on `L^p`: it is satisfied by at most
one operator, `transitionLp`. -/
theorem eq_transitionLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : Lp ℝ p ν →L[ℝ] Lp ℝ p ν} (hT : ∀ f : Lp ℝ p ν, T f =ᵐ[ν] κ.transitionOp f) :
    T = κ.transitionLp ν p := by
  exact Kallenberg.Internal.ErgodicTheory.eq_transitionLp hT

/-- [kallenberg2021], Lemma 26.1 (i): if `ν` is invariant for the probability kernel `κ`, the
transition operator is a positive `L¹`-`L^∞`-contraction on `(S, ν)`: a positive contraction of
`L^p(ν)` for every `p` in `[1, ∞]`, `p = ∞` included, and these operators agree on common domains.
-/
theorem isPositiveL1LinftyContraction_transitionLp (hν : κ.Invariant ν) :
    IsPositiveL1LinftyContraction fun p [Fact (1 ≤ p)] ↦ κ.transitionLp ν p := by
  exact Kallenberg.Internal.ErgodicTheory.isPositiveL1LinftyContraction_transitionLp hν

/-- [kallenberg2021], Lemma 26.1 (ii): if `ν` is invariant for the probability kernel `κ`, the shift
of the path space preserves the measure `P_ν`, and the operator `f ↦ f ∘ θ` is a positive
`L¹`-`L^∞`-contraction on the path space with the measure `P_ν`. -/
theorem isPositiveL1LinftyContraction_shiftPath (hν : κ.Invariant ν) :
    ∃ hθ : MeasurePreserving (shiftPath 1 : (ℕ → S) → ℕ → S) (ν.bind κ.pathKernel) (ν.bind κ.pathKernel),
      IsPositiveL1LinftyContraction fun p [Fact (1 ≤ p)] ↦
        (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ _ hθ).toContinuousLinearMap := by
  exact Kallenberg.Internal.ErgodicTheory.isPositiveL1LinftyContraction_shiftPath hν

end Kallenberg
