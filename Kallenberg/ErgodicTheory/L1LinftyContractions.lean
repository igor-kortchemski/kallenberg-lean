/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsContractions
public import Kallenberg.Internal.ErgodicTheory.LpContractionBounds
public import Kallenberg.Internal.ErgodicTheory.LpOperatorAction
public import Kallenberg.Internal.ErgodicTheory.LpContractionChecks
public import Kallenberg.Internal.ErgodicTheory.SigmaFiniteLpExtension
public import Kallenberg.Internal.ErgodicTheory.LpExtensionCounterexample

/-! # Positive contractions on `L¹` and `L^∞`

[kallenberg2021], 26.1. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

section Comparison

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S}

/-- For a positive `L¹`-`L^∞`-contraction, the operator on `L^p` is the action on `L^p` of the
operator on `L¹`. -/
theorem isLpVersion_of_isPositiveL1LinftyContraction {T : (p : ℝ≥0∞) → [Fact (1 ≤ p)] → Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hT : IsPositiveL1LinftyContraction T) (p : ℝ≥0∞) [Fact (1 ≤ p)] : IsLpVersion (T 1) (T p) :=
  fun f g h ↦ hT.ae_eq 1 p f g h

/-- The operator on `L¹` of a positive `L¹`-`L^∞`-contraction satisfies the weaker condition on `L¹`
alone. The measure is arbitrary. -/
theorem isPositiveL1LinftyContractionOnL1_of_isPositiveL1LinftyContraction
    {T : (p : ℝ≥0∞) → [Fact (1 ≤ p)] → Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hT : IsPositiveL1LinftyContraction T) :
    IsPositiveL1LinftyContractionOnL1 (T 1) := by
  exact Kallenberg.Internal.ErgodicTheory.isPositiveL1LinftyContractionOnL1_of_isPositiveL1LinftyContraction hT

/-- If `μ` is σ-finite, the condition on `L¹` alone gives a positive `L¹`-`L^∞`-contraction in the
sense of the book, with the same action on `L¹`. On `L^∞` one can take `T g = lim_n T (g 1_{S_n})`,
for sets `S_n` of finite measure that increase to `S`. The actions on `L^p`, `p < ∞`, are unique.
The action on `L^∞` need not be: for `T = 0` on the integers with the counting measure, `g ↦ c(g) 1`
is another one, where `c(g)` is the limit of `g` along an ultrafilter that contains no finite set.
-/
theorem exists_isPositiveL1LinftyContraction_of_onL1 [SigmaFinite μ] {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}
    (hT : IsPositiveL1LinftyContractionOnL1 T) :
    ∃ U : (p : ℝ≥0∞) → [Fact (1 ≤ p)] → Lp ℝ p μ →L[ℝ] Lp ℝ p μ, IsPositiveL1LinftyContraction U ∧ U 1 = T := by
  exact Kallenberg.Internal.ErgodicTheory.exists_isPositiveL1LinftyContraction_of_onL1 hT

/-- For general measures, the condition on `L¹` alone is strictly weaker than the notion of the
book: there may be no positive contraction of `L^∞` that agrees with `T` on `L¹ ∩ L^∞`. Take two
copies of an uncountable set `X`, with the σ-field of the sets whose two parts are countable or have
a countable complement, and the counting measure. Let `π` exchange the two copies of each point of a
set `A ⊂ X` such that `A` and `Aᶜ` are uncountable, and fix the other points. The integrable
functions have countable support, so `T f = f ∘ π` is defined on `L¹`. An extension to `L^∞` would
send the indicator function of the first copy of `X` to that of a set which is not measurable. -/
theorem exists_isPositiveL1LinftyContractionOnL1_not_exists_isLpVersion_top :
    ∃ (S : Type) (_ : MeasurableSpace S) (μ : Measure S) (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ), IsPositiveL1LinftyContractionOnL1 T ∧
      ¬ ∃ U : Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ, IsPositiveLpContraction U ∧ IsLpVersion T U := by
  exact Kallenberg.Internal.ErgodicTheory.exists_isPositiveL1LinftyContractionOnL1_not_exists_isLpVersion_top

variable {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}

/-- [kallenberg2021], before Lemma 26.1: under the condition on `L¹` alone, `‖T f‖_p ≤ ‖f‖_p` for
every `p` in `[1, ∞]` and every `f` in `L¹`. The right-hand side is `∞` if `f` is not in `L^p`. -/
theorem eLpNorm_le_of_isPositiveL1LinftyContractionOnL1 (hT : IsPositiveL1LinftyContractionOnL1 T) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f : Lp ℝ 1 μ) : eLpNorm (T f) p μ ≤ eLpNorm f p μ := by
  exact Kallenberg.Internal.ErgodicTheory.eLpNorm_le_of_isPositiveL1LinftyContractionOnL1 hT hp f

/-- Under the condition on `L¹` alone, for `1 ≤ p < ∞`, the operator acts on `L^p` in exactly one
way, and it is a positive contraction there. Here `μ` is any measure. For `p = ∞` an action need not
exist, see `exists_isPositiveL1LinftyContractionOnL1_not_exists_isLpVersion_top`, and need not be
unique, see `exists_isPositiveL1LinftyContraction_of_onL1`. -/
theorem existsUnique_isLpVersion (hT : IsPositiveL1LinftyContractionOnL1 T) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ∃ Tp : Lp ℝ p μ →L[ℝ] Lp ℝ p μ, IsLpVersion T Tp ∧ IsPositiveLpContraction Tp ∧
      ∀ U : Lp ℝ p μ →L[ℝ] Lp ℝ p μ, IsLpVersion T U → U = Tp := by
  exact Kallenberg.Internal.ErgodicTheory.existsUnique_isLpVersion hT hp

/-- Check of `IsPositiveL1LinftyContractionOnL1`: if `μ` is finite, a positive `L¹`-contraction
satisfies the condition if and only if `T 1 ≤ 1`. By `exists_isPositiveL1LinftyContraction_of_onL1`,
it is then the action on `L¹` of a positive `L¹`-`L^∞`-contraction. -/
theorem isPositiveL1LinftyContractionOnL1_iff_map_const_one_le [IsFiniteMeasure μ] (hT : IsPositiveLpContraction T) :
    IsPositiveL1LinftyContractionOnL1 T ↔ T (Lp.const 1 μ (1 : ℝ)) ≤ Lp.const 1 μ (1 : ℝ) := by
  exact Kallenberg.Internal.ErgodicTheory.isPositiveL1LinftyContractionOnL1_iff_map_const_one_le hT

/-- Check of `IsPositiveL1LinftyContractionOnL1`: it is stronger than being a positive
`L¹`-contraction. On two points of mass `1`, the operator that moves all the mass to one of them is
a positive `L¹`-contraction, and it sends the function `1` to a function with maximum `2`. -/
theorem exists_isPositiveLpContraction_not_isPositiveL1LinftyContractionOnL1 :
    ∃ T : Lp ℝ 1 (Measure.count : Measure Bool) →L[ℝ] Lp ℝ 1 (Measure.count : Measure Bool),
      IsPositiveLpContraction T ∧ ¬ IsPositiveL1LinftyContractionOnL1 T := by
  exact Kallenberg.Internal.ErgodicTheory.exists_isPositiveLpContraction_not_isPositiveL1LinftyContractionOnL1

end Comparison

section MeasurePreserving

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S} {θ : S → S}

/-- The composition `f ↦ f ∘ θ` with a map `θ` that preserves `μ`, on all the spaces `L^p`,
`1 ≤ p ≤ ∞`, is a positive `L¹`-`L^∞`-contraction. The measure `μ` is arbitrary. The operator on
`L^p` is Mathlib's `Lp.compMeasurePreservingₗᵢ`. -/
theorem isPositiveL1LinftyContraction_compMeasurePreserving (hθ : MeasurePreserving θ μ μ) :
    IsPositiveL1LinftyContraction fun p [Fact (1 ≤ p)] ↦
      (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ θ hθ).toContinuousLinearMap := by
  exact Kallenberg.Internal.ErgodicTheory.isPositiveL1LinftyContraction_compMeasurePreserving hθ

end MeasurePreserving

end Kallenberg
