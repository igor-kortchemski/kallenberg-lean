/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
public import Kallenberg.Internal.LargeDeviations.ContinuousTestFunctions
public import Kallenberg.Internal.LargeDeviations.DonskerVaradhanFormula
public import Kallenberg.Internal.LargeDeviations.EmpiricalExponentialTightness
public import Kallenberg.Internal.LargeDeviations.SanovPrinciple

/-! # Empirical distributions and relative entropy

[kallenberg2021], 24.15 to 24.17. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InformationTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg

/-! ### 24.15 to 24.17: empirical distributions and relative entropy -/

section Sanov

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {ξ : ℕ → Ω → S} {μ : Measure S}

/-- [kallenberg2021], Theorem 24.15 (Sanov): let `ξ 0, ξ 1, …` be independent random elements with
law `μ` in a Polish space. Then their empirical distributions satisfy the large deviation principle
in the space of probability measures, for the weak topology, with the good rate `ν ↦ H(ν | μ)`,
which is also the transform `Λ*(ν) = sup_f (ν f - Λ(f))` of `Λ(f) = log μ(exp f)`, for `f` bounded
and continuous. The `n`-th empirical distribution is that of `n + 1` variables, and the speed is
`1 / (n + 1)`. -/
theorem hasLargeDeviationPrinciple_empiricalDistribution [PolishSpace S] (hξ : iIndepFun ξ P) (hμ : ∀ n, HasLaw (ξ n) μ P) :
    HasLargeDeviationPrinciple (fun n ↦ P.map fun ω ↦ empiricalDistribution (fun k ↦ ξ k ω) n) (fun n ↦ ((n : ℝ) + 1)⁻¹) atTop
        (fun ν : ProbabilityMeasure S ↦ klDiv (ν : Measure S) μ) ∧
      (IsGoodRateFunction fun ν : ProbabilityMeasure S ↦ klDiv (ν : Measure S) μ) ∧
      ∀ ν : ProbabilityMeasure S,
        legendreFenchel (fun (f : S →ᵇ ℝ) (ν : ProbabilityMeasure S) ↦ ∫ s, f s ∂(ν : Measure S)) (fun f ↦ cumulantFunctional μ f) ν =
          ((klDiv (ν : Measure S) μ : ℝ≥0∞) : EReal) := by
  exact Kallenberg.Internal.LargeDeviations.hasLargeDeviationPrinciple_empiricalDistribution hξ hμ

/-- [kallenberg2021], Lemma 24.16 (i) (Donsker, Varadhan): for probability measures on a metrizable
space, the supremum of `ν f - log μ(exp f)` over the bounded continuous functions `f` is equal to
the supremum over the bounded measurable functions. -/
theorem iSup_boundedContinuousFunction_eq_iSup_measurable [MetrizableSpace S] (μ ν : Measure S) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ⨆ f : S →ᵇ ℝ, ((∫ s, f s ∂ν : ℝ) : EReal) - cumulantFunctional μ f =
      ⨆ (f : S → ℝ) (_ : Measurable f) (_ : ∃ C, ∀ s, |f s| ≤ C), ((∫ s, f s ∂ν : ℝ) : EReal) - cumulantFunctional μ f := by
  exact Kallenberg.Internal.LargeDeviations.iSup_boundedContinuousFunction_eq_iSup_measurable μ ν

omit [TopologicalSpace S] [BorelSpace S] in
/-- [kallenberg2021], Lemma 24.16 (ii) (Donsker, Varadhan): for probability measures on any
measurable space, the relative entropy `H(ν | μ)` is the supremum of `ν f - log μ(exp f)` over the
bounded measurable functions `f`. -/
theorem iSup_measurable_eq_klDiv (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ⨆ (f : S → ℝ) (_ : Measurable f) (_ : ∃ C, ∀ s, |f s| ≤ C), ((∫ s, f s ∂ν : ℝ) : EReal) - cumulantFunctional μ f =
      ((klDiv ν μ : ℝ≥0∞) : EReal) := by
  exact Kallenberg.Internal.LargeDeviations.iSup_measurable_eq_klDiv μ ν

/-- [kallenberg2021], Lemma 24.17: the empirical distributions of Theorem 24.15 are exponentially
tight in the space of probability measures. -/
theorem isExponentiallyTight_empiricalDistribution [PolishSpace S] (hξ : iIndepFun ξ P) (hμ : ∀ n, HasLaw (ξ n) μ P) :
    IsExponentiallyTight (fun n ↦ P.map fun ω ↦ empiricalDistribution (fun k ↦ ξ k ω) n) (fun n ↦ ((n : ℝ) + 1)⁻¹) atTop := by
  exact Kallenberg.Internal.LargeDeviations.isExponentiallyTight_empiricalDistribution hξ hμ

end Sanov

end Kallenberg

