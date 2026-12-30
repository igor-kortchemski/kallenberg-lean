/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.MalliavinCalculus.LocalLaw
public import Kallenberg.MalliavinCalculus.ProcessGraphs

/-! # Absolutely continuous laws of locally differentiable variables

[kallenberg2021], 21.32. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg

open MeasureTheory

variable {Ω : Type u} {H : Type v} {T : Type w} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- [kallenberg2021], Theorem 21.32: a random variable with a local `L¹` Malliavin derivative that
is nonzero almost surely has a law absolutely continuous with respect to Lebesgue measure. -/
theorem absolutelyContinuous_map_of_hasLocalMalliavinDerivative {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {ξ : Ω → ℝ} {U : Ω → H} (hξm : Measurable ξ)
    (hξ : HasLocalMalliavinDerivative ζ P ξ U) (hU : ∀ᵐ ω ∂P, U ω ≠ 0) :
    P.map ξ ≪ volume := by
  exact Kallenberg.Internal.MalliavinCalculus.absolutelyContinuous_map_of_hasLocalMalliavinDerivative hζ hζm hξm hξ hU

end Kallenberg
