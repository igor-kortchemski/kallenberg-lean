/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.MeasurableStochasticIntegrals
public import Kallenberg.Internal.StochasticEquations.LinearEquations
public import Kallenberg.Internal.StochasticEquations.GronwallInequality
public import Kallenberg.Internal.StochasticEquations.ImageMomentBounds
public import Kallenberg.Internal.StochasticEquations.LipschitzStochasticFlow
public import Kallenberg.Internal.StochasticEquations.NonExplosion

/-! # Strong solutions, stochastic flows and explosion

[kallenberg2021], 18.26, 32.2 to 32.6. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u v

open ContinuousMap

namespace Kallenberg

/-! ### 18.26: functional representation of stochastic integrals -/

/-- [kallenberg2021], Proposition 18.26: for progressive `σ`, `b` and `f` there is a measurable map
`F`, from laws on the path space and paths to real continuous paths, such that
`∑_i f^i(X) · X^i = F(μ, X)` almost surely, at all times, whenever `X` has the law `μ` and solves
the equation `(σ, b)` on some filtered probability space, and `f^i(X)` is in `L(X^i)` for every `i`.
The last condition is the existence of the integrals `Y i`, one for each coordinate. The map `F`
does not depend on the sample space, on the filtration or on the Brownian motion. -/
theorem exists_measurable_functional_isSemimartingaleIntegral {d r : ℕ} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b f : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hf : IsProgressiveFunctional f) :
    ∃ F : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, Fin d → ℝ) → C(ℝ≥0, ℝ), Measurable F ∧
      ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r)))
        (X : Ω → C(ℝ≥0, Fin d → ℝ)) (μ : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ)) (Y : Fin d → ℝ≥0 → Ω → ℝ), IsProbabilityMeasure P →
          IsSDESolution σ b 𝓕 P B X → P.map X = μ →
            (∀ i, IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ X ω t i) (fun t ω ↦ f t (X ω) i) (Y i)) →
              ∀ᵐ ω ∂P, ∀ t, ∑ i, Y i t ω = F (μ, X ω) t := by
  exact Kallenberg.Internal.StochasticEquations.exists_measurable_functional_isSemimartingaleIntegral hσ hb hf

/-! ### 32.2: linear equations -/

/-- [kallenberg2021], Proposition 32.2: let `U` and `V` be real continuous semi-martingales, and
`Z = exp (V - V_0 - [V] / 2)`. For every `𝓕 0`-measurable initial value `ξ`, the equation
`dX = dU + X dV` has the almost surely unique solution `X = Z (ξ + Z⁻¹ · (U - [U, V]))`. Here `C`
and `D` are any versions of `[V]` and `[U, V]`. The integral `K` exists, and for each of its
versions a process `X` is a solution started at `ξ` iff it is given by the formula. -/
theorem isLinearEquationSolution_iff_indistinguishable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {U V C D : ℝ≥0 → Ω → ℝ} (hU : IsContinuousSemimartingale 𝓕 P U)
    (hV : IsContinuousSemimartingale 𝓕 P V) (hC : IsSemimartingaleCovariation 𝓕 P V V C) (hD : IsSemimartingaleCovariation 𝓕 P U V D)
    {ξ : Ω → ℝ} (hξ : Measurable[𝓕 0] ξ) :
    (∃ K, IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ U t ω - D t ω)
      (fun t ω ↦ (realExponential (fun t ω ↦ V t ω - V 0 ω) C t ω)⁻¹) K) ∧
      ∀ K, IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ U t ω - D t ω)
        (fun t ω ↦ (realExponential (fun t ω ↦ V t ω - V 0 ω) C t ω)⁻¹) K →
          ∀ X, (IsLinearEquationSolution 𝓕 P U V X ∧ ∀ᵐ ω ∂P, X 0 ω = ξ ω) ↔
            Indistinguishable P X fun t ω ↦ realExponential (fun t ω ↦ V t ω - V 0 ω) C t ω * (ξ ω + K t ω) := by
  exact Kallenberg.Internal.StochasticEquations.isLinearEquationSolution_iff_indistinguishable h𝓕 hU hV hC hD hξ

/-! ### 32.3 to 32.6: strong solutions, stochastic flows, explosion -/

section Lipschitz

variable {d r : ℕ} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

/-- [kallenberg2021], Theorem 32.3 (Itô): let `σ` and `b` be bounded and progressive, with the
Lipschitz condition (8), and `B` a Brownian motion for a complete filtration `𝓕`. There is a jointly
continuous process `Φ = (X^x_t)`, the stochastic flow, such that for every `𝓕 0`-measurable `ξ` the
process `X^ξ` is the almost surely unique solution of the equation `(σ, b)` started at `ξ`. The book
assumes only that `𝓕` is complete. The equation is solved for the right-continuous filtration `𝓕⁺`,
for which `B` is still a Brownian motion, and `X^ξ` is adapted to `𝓕` itself. If `𝓕` is
right-continuous, then `𝓕⁺ = 𝓕`. -/
theorem exists_stochastic_flow {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    (h𝓕 : 𝓕.IsCompleteFor P) {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} (hB : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ B ω t)
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) (hbdd : IsBoundedCoefficients σ b)
    (hLip : IsLipschitzCoefficients σ b) :
    ∃ Φ : Ω → C(ℝ≥0 × (Fin d → ℝ), Fin d → ℝ), ∀ ξ : Ω → Fin d → ℝ, Measurable[𝓕 0] ξ →
      IsSDESolution σ b 𝓕.rightCont P B (fun ω ↦ flowPath (Φ ω) (ξ ω)) ∧ Adapted 𝓕 (fun t ω ↦ Φ ω (t, ξ ω)) ∧
        (∀ᵐ ω ∂P, Φ ω (0, ξ ω) = ξ ω) ∧
          ∀ Y, IsSDESolution σ b 𝓕.rightCont P B Y → (∀ᵐ ω ∂P, Y ω 0 = ξ ω) → ∀ᵐ ω ∂P, Y ω = flowPath (Φ ω) (ξ ω) := by
  exact Kallenberg.Internal.StochasticEquations.exists_stochastic_flow h𝓕 hB hσ hb hbdd hLip

/-- [kallenberg2021], Lemma 32.4 (Gronwall): if `f` is continuous on `ℝ₊` and
`f(t) ≤ a + b ∫_0^t f(s) ds` for all `t`, with `b ≥ 0`, then `f(t) ≤ a e^{b t}` for all `t`. The
book also assumes `a ≥ 0`, which is not needed. -/
theorem le_mul_exp_of_le_add_mul_integral {f : ℝ≥0 → ℝ} (hf : Continuous f) {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ≥0, f t ≤ a + b * ∫ s in Set.Ioc 0 t, f s ∂lebesgueNNReal) (t : ℝ≥0) : f t ≤ a * Real.exp (b * t) := by
  exact Kallenberg.Internal.StochasticEquations.le_mul_exp_of_le_add_mul_integral hf hb h t

/-- [kallenberg2021], Lemma 32.5: let `σ` and `b` be progressive, with the Lipschitz condition (8),
and `p ≥ 2`. There is a nondecreasing function `c ≥ 0` such that, for all continuous adapted
processes `X` and `Y`, with right-hand sides `S_X` and `S_Y` of the equation,
`E (S_X - S_Y)*_t^p ≤ 2 E |X_0 - Y_0|^p + c_t ∫_0^t E (X - Y)*_s^p ds` for all `t`. The function `c`
depends only on `σ`, `b` and `p`. The moments have values in `[0, ∞]`. The book also assumes that
`σ` and `b` are bounded, which gives the existence of `S_X` and `S_Y`, see
`exists_isSDEImage_and_unique`. The norm is the maximum of the coordinates. -/
theorem exists_lintegral_runningNorm_sub_le (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hLip : IsLipschitzCoefficients σ b) {p : ℝ} (hp : 2 ≤ p) :
    ∃ c : ℝ≥0 → ℝ≥0, Monotone c ∧
      ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r)))
        (X Y S T : Ω → C(ℝ≥0, Fin d → ℝ)), IsProbabilityMeasure P → 𝓕.IsRightContinuous → 𝓕.IsCompleteFor P →
          IsFiltrationBrownianVec 𝓕 P (fun t ω ↦ B ω t) → Adapted 𝓕 (fun t ω ↦ X ω t) → Adapted 𝓕 (fun t ω ↦ Y ω t) →
            IsSDEImage σ b 𝓕 P B X S → IsSDEImage σ b 𝓕 P B Y T → ∀ t : ℝ≥0,
              ∫⁻ ω, (S ω - T ω).runningNorm t ^ p ∂P ≤ 2 * ∫⁻ ω, ‖X ω 0 - Y ω 0‖ₑ ^ p ∂P +
                c t * ∫⁻ s in Set.Ioc 0 t, ∫⁻ ω, (X ω - Y ω).runningNorm s ^ p ∂P ∂lebesgueNNReal := by
  exact Kallenberg.Internal.StochasticEquations.exists_lintegral_runningNorm_sub_le hσ hb hLip hp

/-- [kallenberg2021], Proposition 32.6: let `σ` and `b` be progressive with linear growth (12), and
let `X` solve the equation `(σ, b)` on `[0, ζ)`, where `ζ` is an explosion time. Then almost surely
there is no explosion: `ζ = ∞`. Nothing is assumed on the moments of `X_0`. The coefficients are
only evaluated along `X` before `ζ`, never at the point added at infinity. That `σ` and `b` are
progressive is part of the definition of a solution. -/
theorem ae_eq_top_of_hasLinearGrowthCoefficients {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r)} {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hgrowth : HasLinearGrowthCoefficients σ b)
    (hX : IsSDESolutionBefore σ b 𝓕 P B ζ X) (hζ : IsExplosionTime P ζ X) : ∀ᵐ ω ∂P, ζ ω = ⊤ := by
  exact Kallenberg.Internal.StochasticEquations.ae_eq_top_of_hasLinearGrowthCoefficients hgrowth hX hζ

end Lipschitz

end Kallenberg

