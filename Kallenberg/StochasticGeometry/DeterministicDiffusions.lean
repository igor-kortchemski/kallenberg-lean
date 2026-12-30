/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.Internal.StochasticGeometry.CubicEntrance
public import Kallenberg.Internal.StochasticGeometry.QuadraticEscape
public import Kallenberg.Internal.StochasticGeometry.ScalarFlows
public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.RateProblemLaws

/-! # Two examples with smooth rates on the line

[kallenberg2021], 35.18. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty

universe u w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Definitions: Lévy processes in a group -/

namespace Kallenberg

/-! ### Diffusions with autonomous rates -/

section Autonomous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- A counterexample for the reading of [kallenberg2021], Corollary 35.18 (ii), in which the laws of
a well-posed local martingale problem (10) form a Feller family in the sense of Chapter 17. On the
line, with the rates `a(x) = -x³` and `c = 0`, the problem is well-posed for every initial law, but
no Feller family agrees with its laws from all starting points. The solution from `x` is
`X_t = x / √(1 + 2 t x²)`, which tends to `1 / √(2t)` as `x → ∞` for `t > 0`. The solution from a
single starting point, such as `0`, can be a Feller process. -/
theorem exists_smooth_rates_not_isFellerFamily [MeasurableSpace (OnePoint ℝ)] [BorelSpace (OnePoint ℝ)] :
    ∃ a : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)⟯, (∀ x : ℝ, a x = -x ^ 3) ∧
      (∀ μ : Measure ℝ, IsProbabilityMeasure μ → IsRateProblemWellPosed (flatConnection ℝ) a (fun _ ↦ 0) μ) ∧
        ¬ ∃ (T : ℝ≥0 → C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ)) (κ : Kernel (OnePoint ℝ) (FellerPath ℝ)), IsFellerFamily T κ ∧
          ∀ (x : ℝ) (Q : Measure (ℝ≥0 → ℝ)), IsRateProblemLaw (flatConnection ℝ) a (fun _ ↦ 0) Q → Q.map (fun y ↦ y 0) = Measure.dirac x →
            (κ x).map Subtype.val = Q.map fun y t ↦ (y t : OnePoint ℝ) := by
  exact Kallenberg.Internal.StochasticGeometry.exists_smooth_rates_not_isFellerFamily

/-- For the local martingale problem in [kallenberg2021], Corollary 35.18 (ii), there is no solution
law for all times from `1` on the line with rates `a(x) = x²` and `c = 0`. The corresponding
ordinary differential equation from `1` has trajectory `X_t = 1 / (1 - t)` for `0 ≤ t < 1`, which
explodes at time `1`. -/
theorem exists_smooth_rates_not_isRateProblemLaw :
    ∃ a : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)⟯, (∀ x : ℝ, a x = x ^ 2) ∧
      ∀ Q : Measure (ℝ≥0 → ℝ), IsRateProblemLaw (flatConnection ℝ) a (fun _ ↦ 0) Q → Q.map (fun y ↦ y 0) ≠ Measure.dirac 1 := by
  exact Kallenberg.Internal.StochasticGeometry.exists_smooth_rates_not_isRateProblemLaw

end Autonomous

end Kallenberg
