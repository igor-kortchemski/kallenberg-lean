/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Tight
public import Kallenberg.Measure.Localized
public import Kallenberg.InfinitelyDivisible.Definitions

/-! # Definitions for Poisson integrals

[kallenberg2021], 15.20 to 15.24. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace ENNReal

/-- [kallenberg2021], before Lemma 15.22: the function `ψ x = 1 - e^{-x}`, on `[0, ∞]`, with
`ψ ∞ = 1`. -/
noncomputable def oneSubExpNeg (x : ℝ≥0∞) : ℝ≥0∞ := 1 - EReal.exp (-(x : EReal))

end ENNReal

namespace MeasureTheory

section Elementary

variable {S : Type*} [MeasurableSpace S] [Bornology S]

/-- [kallenberg2021], before Proposition 15.20: `g` is an elementary function dominated by `f`. It
is measurable and bounded, it vanishes off a bounded set, and `|g| ≤ |f|`. "Compact support" is read
as "bounded support", for the bornology of `S`. -/
structure IsElementaryAbsLE (f g : S → ℝ) : Prop where
  measurable : Measurable g
  exists_abs_le : ∃ C : ℝ, ∀ s, |g s| ≤ C
  isBounded_support : Bornology.IsBounded (Function.support g)
  abs_le_abs : ∀ s, |g s| ≤ |f s|

/-- [kallenberg2021], before Proposition 15.20: `u` is an approximating sequence of `f`, that is, a
sequence of elementary functions dominated by `f` which converges to `f` at every point. -/
structure IsElementaryApprox (f : S → ℝ) (u : ℕ → S → ℝ) : Prop where
  isElementaryAbsLE : ∀ n, IsElementaryAbsLE f (u n)
  tendsto : ∀ s, Tendsto (fun n ↦ u n s) atTop (𝓝 (f s))

end Elementary

section Marginals

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- [kallenberg2021], before Theorem 15.21: the function `f₁ = μ₂ (f ∧ 1)` of the **first**
coordinate `s`. The second coordinate is integrated, with respect to `ν`. -/
noncomputable def truncMarginalFst (ν : Measure T) (f : S × T → ℝ≥0∞) (s : S) : ℝ≥0∞ := ∫⁻ t, min (f (s, t)) 1 ∂ν

/-- [kallenberg2021], before Theorem 15.21: the function `f₂ = μ₁ (f ∧ 1)` of the **second**
coordinate `t`. The first coordinate is integrated, with respect to `μ`. -/
noncomputable def truncMarginalSnd (μ : Measure S) (f : S × T → ℝ≥0∞) (t : T) : ℝ≥0∞ := ∫⁻ s, min (f (s, t)) 1 ∂μ

end Marginals

end MeasureTheory

namespace ProbabilityTheory

section Integrals

variable {Ω S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], before Proposition 15.20: the elementary integral `(ξ - ζ) g`, as a difference
of two integrals. It is meant for `g` bounded with bounded support and `ξ`, `ζ` almost surely
boundedly finite; both integrals are then finite. The three cases of the book are `ζ = 0`, `ζ = ξ'`
and the constant `ζ = μ`. -/
noncomputable def elementaryIntegral (ξ ζ : Ω → Measure S) (g : S → ℝ) (ω : Ω) : ℝ :=
  (∫ s, g s ∂ξ ω) - ∫ s, g s ∂ζ ω

variable [Bornology S] [MeasurableSpace Ω]

/-- [kallenberg2021], before Proposition 15.20: the random variable `Z` is the integral `(ξ - ζ) f`.
For **every** approximating sequence `u` of `f`, the elementary integrals of `u n` converge to `Z`
in probability. The three integrals of the book are obtained for `ζ = 0`, for `ζ = ξ'` and for the
constant `ζ = μ`. The function `f` is measurable: otherwise it has no approximating sequence, and
the last condition would be empty. -/
structure HasIntegralInProbability (ξ ζ : Ω → Measure S) (f : S → ℝ) (Z : Ω → ℝ) (P : Measure Ω) : Prop where
  measurable_integrand : Measurable f
  aemeasurable : AEMeasurable Z P
  tendstoInMeasure : ∀ u : ℕ → S → ℝ, IsElementaryApprox f u →
    TendstoInMeasure P (fun n ↦ elementaryIntegral ξ ζ (u n)) atTop Z

/-- [kallenberg2021], before Proposition 15.20: the integral `(ξ - ζ) f` exists. The limit is a real
random variable, the same for all approximating sequences. -/
def ExistsIntegralInProbability (ξ ζ : Ω → Measure S) (f : S → ℝ) (P : Measure Ω) : Prop :=
  ∃ Z : Ω → ℝ, HasIntegralInProbability ξ ζ f Z P

/-- [kallenberg2021], Proposition 15.20: the laws of the approximating elementary integrals of `f`,
for **all** elementary functions dominated by `f`, and not for one sequence only. -/
def elementaryIntegralLaws (ξ ζ : Ω → Measure S) (f : S → ℝ) (P : Measure Ω) : Set (Measure ℝ) :=
  {ρ | ∃ g : S → ℝ, IsElementaryAbsLE f g ∧ ρ = P.map (elementaryIntegral ξ ζ g)}

end Integrals

end ProbabilityTheory
