/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
public import Kallenberg.Internal.LargeDeviations.IntegralEquationSolutions
public import Kallenberg.Internal.LargeDeviations.HalfLineSchilderPrinciple
public import Kallenberg.Internal.LargeDeviations.FreidlinWentzellPrinciple

/-! # Large deviations for perturbed dynamical systems

[kallenberg2021], 24.14. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InformationTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg

/-! ### 24.14: perturbed dynamical systems -/

section PerturbedSystems

variable {d : ℕ}

/-- [kallenberg2021], formula (29) of Chapter 24: for `b` Lipschitz, the equation
`x_t = z_t + ∫_0^t b(x_s) ds` has exactly one continuous solution `x`, for every continuous `z`. So
the solutions in Theorem 24.14 exist and are unique. -/
theorem existsUnique_continuousMap_eq_add_integral {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hb : LipschitzWith K b)
    (z : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    ∃! x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)), ∀ t : ℝ≥0, x t = z t + ∫ s in Set.Ioc 0 t, b (x s) ∂lebesgueNNReal := by
  exact Kallenberg.Internal.LargeDeviations.existsUnique_continuousMap_eq_add_integral hb z

/-- [kallenberg2021], Theorem 24.14 (Freidlin, Wentzell): let `b` be Lipschitz, `B` a Brownian
motion, and let the continuous processes `X ε` satisfy `X^ε_t = √ε B_t + ∫_0^t b(X^ε_s) ds` for all
`t`. Then they satisfy the large deviation principle in `C(ℝ₊, ℝ^d)` as `ε → 0`, with speed `ε` and
the good rate `I(x) = ½ ∫_0^∞ |ẋ_t - b(x_t)|² dt`. This rate is finite when `x` starts at `0`, is
locally absolutely continuous, and `ẋ - b(x)` is in `L²(ℝ₊)`. With the value `∞` as soon as `ẋ` is
not in `L²(ℝ₊)` the principle can fail, see `not_hasLargeDeviationPrinciple_with_deriv_mem_l2`. It
is not needed that `b` is bounded. The maps `X ε` are measurable up to null sets, as continuous
functions of the path of `B`. -/
theorem hasLargeDeviationPrinciple_perturbed_dynamical_system {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hb : LipschitzWith K b) {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsBrownianVec B P) {X : ℝ → Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hX : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X ε ω t = √ε • B t ω + ∫ s in Set.Ioc 0 t, b (X ε ω s) ∂lebesgueNNReal) :
    HasLargeDeviationPrinciple (fun ε ↦ P.map (X ε)) (fun ε ↦ ε) (𝓝[>] 0) (fun x ↦ pathAction b x) ∧
      IsGoodRateFunction fun x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ pathAction b x := by
  exact Kallenberg.Internal.LargeDeviations.hasLargeDeviationPrinciple_perturbed_dynamical_system hb hB hX

/-- [kallenberg2021], Theorem 24.14, the literal reading does not hold on the infinite horizon: for
a constant drift `c ≠ 0`, the processes `X ε` do not satisfy the large deviation principle with the
rate `½ ∫_0^∞ |ẋ_t - c|² dt` restricted to the paths with `ẋ` in `L²(ℝ₊)`, and `∞` for the other
paths. Indeed `ẋ` and `ẋ - c` are not both in `L²(ℝ₊)`, so this rate is `∞` everywhere, while the
infimum of a rate for probability measures is `0`. -/
theorem not_hasLargeDeviationPrinciple_with_deriv_mem_l2 {c : EuclideanSpace ℝ (Fin d)} (hc : c ≠ 0) {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) {X : ℝ → Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hX : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X ε ω t = √ε • B t ω + ∫ _ in Set.Ioc 0 t, c ∂lebesgueNNReal) :
    ¬ HasLargeDeviationPrinciple (fun ε ↦ P.map (X ε)) (fun ε ↦ ε) (𝓝[>] 0) fun x ↦
      ⨅ (f : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (_ : IsCameronMartinDensity f x) (_ : ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal < ∞),
        (∫⁻ s, ‖f s - c‖ₑ ^ 2 ∂lebesgueNNReal) / 2 := by
  exact Kallenberg.Internal.LargeDeviations.not_hasLargeDeviationPrinciple_with_deriv_mem_l2 hc hB hX

end PerturbedSystems

end Kallenberg

