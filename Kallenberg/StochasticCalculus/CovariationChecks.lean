/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.BasicCovariationChecks
public import Kallenberg.Internal.StochasticCalculus.BrownianQuadraticVariation
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks

/-! # Checks of covariation definitions

[kallenberg2021], Chapter 18. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg

/-! ### Checks of the definitions -/

section CovariationChecks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Check of `IsCovariation`: a covariation of adapted processes is adapted. -/
theorem stronglyAdapted_of_isCovariation {M N V : ℝ≥0 → Ω → ℝ} (hM : StronglyAdapted 𝓕 M) (hN : StronglyAdapted 𝓕 N)
    (hV : IsCovariation 𝓕 P M N V) : StronglyAdapted 𝓕 V := by
  exact Kallenberg.Internal.StochasticCalculus.stronglyAdapted_of_isCovariation hM hN hV

/-- Check of `covariation`: for all processes `M` and `N`, and every `ω`, the chosen version is
continuous, starts at `0` and has locally finite variation. -/
theorem covariation_regular (M N : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    (Continuous fun t ↦ covariation 𝓕 P M N t ω) ∧ covariation 𝓕 P M N 0 ω = 0 ∧
      LocallyBoundedVariationOn (fun t ↦ covariation 𝓕 P M N t ω) Set.univ := by
  exact Kallenberg.Internal.StochasticCalculus.covariation_regular M N ω

/-- Check of `IsCovariation`: if `[M] = V`, then `[M, -M] = -V`. -/
theorem isCovariation_neg_right {M V : ℝ≥0 → Ω → ℝ} (hV : IsCovariation 𝓕 P M M V) :
    IsCovariation 𝓕 P M (fun t ω ↦ -M t ω) fun t ω ↦ -V t ω := by
  exact Kallenberg.Internal.StochasticCalculus.isCovariation_neg_right hV

variable [IsProbabilityMeasure P]

/-- Check of `IsCovariation`: an `𝓕`-Brownian motion is a continuous local martingale with quadratic
variation `[B]_t = t`. -/
theorem isCovariation_brownian {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) :
    IsContinuousLocalMartingale 𝓕 P B ∧ IsCovariation 𝓕 P B B fun t _ ↦ (t : ℝ) := by
  exact Kallenberg.Internal.StochasticCalculus.isCovariation_brownian hB hB𝓕

/-- Check of `IsCovariation`: a variable `ξ` of `𝓕 0` kept constant in time, integrable or not, is a
continuous local martingale, and its covariation with every continuous local martingale is `0`. -/
theorem isCovariation_const {ξ : Ω → ℝ} (hξ : Measurable[𝓕 0] ξ) :
    IsContinuousLocalMartingale 𝓕 P (fun _ ↦ ξ) ∧ IsCovariation 𝓕 P (fun _ ↦ ξ) (fun _ ↦ ξ) (fun _ _ ↦ 0) ∧
      ∀ N : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P N → IsCovariation 𝓕 P (fun _ ↦ ξ) N fun _ _ ↦ 0 := by
  exact Kallenberg.Internal.StochasticCalculus.isCovariation_const hξ

/-- Check of `IsContinuousSemimartingale`: continuous local martingales are continuous
semi-martingales, and so are the adapted processes that are, almost surely, continuous, of locally
finite variation and `0` at time `0`. -/
theorem isContinuousSemimartingale_examples :
    (∀ M : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P M → IsContinuousSemimartingale 𝓕 P M) ∧
      ∀ A : ℝ≥0 → Ω → ℝ, Adapted 𝓕 A → (∀ᵐ ω ∂P, Continuous fun t ↦ A t ω) → (∀ᵐ ω ∂P, A 0 ω = 0) →
        HasLocallyFiniteVariation P A → IsContinuousSemimartingale 𝓕 P A := by
  exact Kallenberg.Internal.StochasticCalculus.isContinuousSemimartingale_examples

variable [𝓕.IsRightContinuous]

/-- Check of `covariation`: for continuous local martingales the chosen version is a covariation,
and every covariation is indistinguishable from it. -/
theorem isCovariation_covariation (h𝓕 : 𝓕.IsCompleteFor P) {M N : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N) :
    IsCovariation 𝓕 P M N (covariation 𝓕 P M N) ∧
      ∀ V, IsCovariation 𝓕 P M N V → Indistinguishable P V (covariation 𝓕 P M N) := by
  exact Kallenberg.Internal.StochasticCalculus.isCovariation_covariation h𝓕 hM hN

/-- Check of `IsMartingaleIntegrand`: the class `L(M)` does not depend on the version of `[M]`, and
it contains all step processes. -/
theorem isMartingaleIntegrand_iff_and_stepProcess (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hQ : IsCovariation 𝓕 P M M Q) :
    (∀ V : ℝ≥0 → Ω → ℝ, IsMartingaleIntegrand 𝓕 P M V ↔ IsStronglyProgressive 𝓕 V ∧
      ∀ᵐ ω ∂P, ∀ t, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω < ∞) ∧
      ∀ V : StepProcess 𝓕, IsMartingaleIntegrand 𝓕 P M V.toProcess := by
  exact Kallenberg.Internal.StochasticCalculus.isMartingaleIntegrand_iff_and_stepProcess h𝓕 hM hQ

/-- [kallenberg2021], before Corollary 18.13: the canonical decomposition of a continuous
semi-martingale is almost surely unique. -/
theorem isContinuousSemimartingaleDecomposition_unique (h𝓕 : 𝓕.IsCompleteFor P) {X M A M' A' : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) (h' : IsContinuousSemimartingaleDecomposition 𝓕 P X M' A') :
    Indistinguishable P M M' ∧ Indistinguishable P A A' := by
  exact Kallenberg.Internal.StochasticCalculus.isContinuousSemimartingaleDecomposition_unique h𝓕 h h'

end CovariationChecks

end Kallenberg

