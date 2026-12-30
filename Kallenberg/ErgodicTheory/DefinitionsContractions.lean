/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsOperators
public import Kallenberg.Feller.DefinitionsSemigroup

/-! # Positive contractions on `L¹` and `L^∞`

[kallenberg2021], 26.1. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {S : Type*} {mS : MeasurableSpace S}

/-- [kallenberg2021], before Lemma 26.1: a positive `L¹`-`L^∞`-contraction on `(S, μ)`. It is a
family of continuous linear operators `T p`, one on each `L^p`, `1 ≤ p ≤ ∞`, each of them a positive
contraction of `L^p`, which agree on common domains: if `f` in `L^p` and `g` in `L^q` are almost
everywhere equal, so are `T p f` and `T q g`. The book speaks of one operator `T`; the agreement on
common domains is what this means. For the relation with the action on `L¹` alone, see
`isPositiveL1LinftyContractionOnL1_of_isPositiveL1LinftyContraction` and
`exists_isPositiveL1LinftyContraction_of_onL1`. -/
structure IsPositiveL1LinftyContraction {μ : Measure S} (T : (p : ℝ≥0∞) → [Fact (1 ≤ p)] → Lp ℝ p μ →L[ℝ] Lp ℝ p μ) : Prop where
  isPositiveLpContraction : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], IsPositiveLpContraction (T p)
  ae_eq : ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (f : Lp ℝ p μ) (g : Lp ℝ q μ), f =ᵐ[μ] g → T p f =ᵐ[μ] T q g

/-- The working form of [kallenberg2021], before Lemma 26.1, on `L¹` alone: a positive contraction
`T` of `L¹` with `‖T f‖_∞ ≤ ‖f‖_∞` for all `f` in `L¹`; this says something only if `f` is also in
`L^∞`. It is weaker than the notion of the book, `IsPositiveL1LinftyContraction`: such an operator
acts on every `L^p` with `p < ∞`, see `existsUnique_isLpVersion`, but perhaps not on `L^∞`, see
`exists_isPositiveL1LinftyContractionOnL1_not_exists_isLpVersion_top`. -/
structure IsPositiveL1LinftyContractionOnL1 {μ : Measure S} (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) : Prop extends IsPositiveLpContraction T where
  eLpNorm_top_le : ∀ f : Lp ℝ 1 μ, eLpNorm (T f) ∞ μ ≤ eLpNorm f ∞ μ

/-- The operator `Tp` on `L^p` is the action on `L^p` of the operator `T` on `L¹`: they agree on the
functions of `L¹ ∩ L^p`. For `p < ∞` such an operator is unique, see `existsUnique_isLpVersion`. -/
def IsLpVersion {μ : Measure S} {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (Tp : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) : Prop :=
  ∀ (f : Lp ℝ 1 μ) (g : Lp ℝ p μ), f =ᵐ[μ] g → T f =ᵐ[μ] Tp g

end MeasureTheory

namespace ProbabilityTheory.Kernel

open Classical in
/-- [kallenberg2021], Lemma 26.1 (i): the transition operator `T f(x) = ∫ f(y) κ(x, dy)` of a kernel
`κ`, as a continuous linear operator on `L^p(ν)`. It is the operator with `T f = κ.transitionOp f`
almost everywhere, if there is one, and `0` otherwise. There is one, and only one, if `κ` is a
probability kernel and `ν` is invariant, see `coeFn_transitionLp` and `eq_transitionLp`. Meant for
this case. -/
noncomputable def transitionLp {S : Type*} [MeasurableSpace S] (κ : Kernel S S) (ν : Measure S) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p ν →L[ℝ] Lp ℝ p ν :=
  if h : ∃ T : Lp ℝ p ν →L[ℝ] Lp ℝ p ν, ∀ f : Lp ℝ p ν, T f =ᵐ[ν] κ.transitionOp f then h.choose else 0

end ProbabilityTheory.Kernel
