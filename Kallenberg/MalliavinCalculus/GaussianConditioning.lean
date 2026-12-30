/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.MalliavinCalculus.ConditionalGraph
public import Kallenberg.Internal.MalliavinCalculus.CoordinateGraph
public import Kallenberg.Internal.MalliavinCalculus.Exhaustion
public import Kallenberg.Internal.MalliavinCalculus.GaussianSplit
public import Kallenberg.Internal.MalliavinCalculus.GraphSampling
public import Kallenberg.Internal.MalliavinCalculus.IndicatorDomain
public import Kallenberg.Internal.MalliavinCalculus.ProcessRealization
public import Kallenberg.Internal.MalliavinCalculus.SectionIsometry
public import Kallenberg.Internal.MalliavinCalculus.SupportTest
public import Kallenberg.Internal.MalliavinCalculus.ZeroGradient
public import Kallenberg.MalliavinCalculus.ProcessGraphs

/-! # Conditioning on a Gaussian subspace and vanishing derivatives

[kallenberg2021], 21.9 to 21.12. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u v w

namespace MeasureTheory

noncomputable section

variable {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω} [MeasurableSpace T]
variable {μ : Measure T} {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}

/-- Check of `IsLpProcessVersion`: the zero process represents the zero random element. -/
theorem isLpProcessVersion_zero (ζ : Lp ℝ 2 μ → Ω → ℝ) (P : Measure Ω) :
    IsLpProcessVersion ζ P (0 : T → Ω → ℝ) (0 : Ω → Lp ℝ 2 μ) := by
  exact Kallenberg.Internal.MalliavinCalculus.isLpProcessVersion_zero ζ P

/-- Check of `HasMalliavinDerivativeProcess`: a Gaussian coordinate has its kernel as process
derivative. -/
theorem hasMalliavinDerivativeProcess_coordinate [IsProbabilityMeasure P]
    (hζ : IsIsonormal ζ P) (h : Lp ℝ 2 μ) :
    HasMalliavinDerivativeProcess ζ P (ζ h) (fun t _ ↦ h t) := by
  exact Kallenberg.Internal.MalliavinCalculus.hasMalliavinDerivativeProcess_coordinate hζ h

/-- Check of `MemMalliavinSobolevProcess`: the zero process has zero two-time derivative. -/
theorem memMalliavinSobolevProcess_zero (ζ : Lp ℝ 2 μ → Ω → ℝ) (P : Measure Ω) :
    MemMalliavinSobolevProcess ζ P (0 : T → Ω → ℝ) (0 : Ω → Lp ℝ 2 μ)
      (0 : T → T → Ω → ℝ) := by
  exact Kallenberg.Internal.MalliavinCalculus.memMalliavinSobolevProcess_zero ζ P

/-- Supported coordinates are coordinates of the full process. -/
theorem supportedGaussianMeasurableSpace_le {A : Set T} :
    supportedGaussianMeasurableSpace μ ζ A ≤ processMeasurableSpace ζ := by
  exact Kallenberg.Internal.MalliavinCalculus.supportedGaussianMeasurableSpace_le

/-- Check of `HasLocalMalliavinDerivative`: every global `L¹` derivative is a local derivative. -/
theorem hasLocalMalliavinDerivative_of_hasMalliavinDerivative
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ζ : H → Ω → ℝ} {ξ : Ω → ℝ} {U : Ω → H}
    (h : HasMalliavinDerivative ζ P 1 ξ U) : HasLocalMalliavinDerivative ζ P ξ U := by
  exact Kallenberg.Internal.MalliavinCalculus.hasLocalMalliavinDerivative_of_hasMalliavinDerivative h

end
end MeasureTheory

namespace Kallenberg

open MeasureTheory

variable {Ω : Type u} {H : Type v} {T : Type w} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- [kallenberg2021], Corollary 21.9: on the `L²` derivative graph, zero derivative is equivalent to
almost sure constancy, with the constant equal to the expectation. -/
theorem hasMalliavinDerivative_ae_eq_zero_iff_ae_eq_const {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {ξ : Ω → ℝ} {U : Ω → H}
    (hξ : HasMalliavinDerivative ζ P 2 ξ U) :
    U =ᵐ[P] 0 ↔ ξ =ᵐ[P] (fun _ ↦ ∫ ω, ξ ω ∂P) := by
  exact Kallenberg.Internal.MalliavinCalculus.hasMalliavinDerivative_ae_eq_zero_iff_ae_eq_const hζ hξ

/-- [kallenberg2021], Corollary 21.10: an indicator of an event in the generated σ-field has an `L²`
Malliavin derivative exactly when the event has probability zero or one. -/
theorem hasMalliavinDerivative_indicator_iff_measure_eq_zero_or_one {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {A : Set Ω} (hA : MeasurableSet[processMeasurableSpace ζ] A) :
    (∃ U : Ω → H, HasMalliavinDerivative ζ P 2 (A.indicator 1) U) ↔ P A = 0 ∨ P A = 1 := by
  exact Kallenberg.Internal.MalliavinCalculus.hasMalliavinDerivative_indicator_iff_measure_eq_zero_or_one hζ hζm hA

/-- [kallenberg2021], Corollary 21.11: conditioning on the coordinates supported in `A` preserves
the `L²` derivative domain. The derivative admits a jointly measurable representative `V`; for
almost every time `t`, it is almost surely the conditional expectation of `U t` times the indicator
of `A`. The exceptional event may depend on `t`, since the conditional expectations are chosen
separately for each time. -/
theorem hasMalliavinDerivativeProcess_condExp [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {ξ : Ω → ℝ} {U : T → Ω → ℝ}
    (hξ : HasMalliavinDerivativeProcess ζ P ξ U) {A : Set T} (hA : MeasurableSet A) :
    ∃ V : T → Ω → ℝ,
      HasMalliavinDerivativeProcess ζ P (P[ξ | supportedGaussianMeasurableSpace μ ζ A]) V ∧
      ∀ᵐ t ∂μ, ∀ᵐ ω ∂P, V t ω =
        (P[U t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t := by
  exact Kallenberg.Internal.MalliavinCalculus.hasMalliavinDerivativeProcess_condExp hζ hζm hξ hA

/-- [kallenberg2021], Corollary 21.12: for a variable measurable for the coordinates supported in
`A`, its process derivative vanishes on `Aᶜ × Ω`, for `μ ⊗ P`-almost every pair. -/
theorem hasMalliavinDerivativeProcess_eq_zero_on_compl [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {ξ : Ω → ℝ} {U : T → Ω → ℝ}
    (hξ : HasMalliavinDerivativeProcess ζ P ξ U) {A : Set T} (hA : MeasurableSet A)
    (hξA : AEStronglyMeasurable[supportedGaussianMeasurableSpace μ ζ A] ξ P) :
    ∀ᵐ p ∂((μ.restrict Aᶜ).prod P), U p.1 p.2 = 0 := by
  exact Kallenberg.Internal.MalliavinCalculus.hasMalliavinDerivativeProcess_eq_zero_on_compl hζ hζm hξ hA hξA

end Kallenberg
