/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.BackwardMesh
public import Kallenberg.Internal.PotentialTheory.CylinderSteps
public import Kallenberg.Internal.PotentialTheory.IsolatedZero
public import Kallenberg.Internal.PotentialTheory.PastIdentity
public import Kallenberg.Internal.PotentialTheory.PathLawEquality
public import Kallenberg.Internal.PotentialTheory.SliceEstimate
public import Kallenberg.Internal.PotentialTheory.SpatialSlices
public import Kallenberg.Internal.PotentialTheory.StoppedSlices
public import Kallenberg.StochasticEquations.Definitions

/-! # Uniqueness in law from solutions of the Cauchy problem

[kallenberg2021], 34.2. -/

@[expose] public section

open ContinuousMap Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-- [kallenberg2021], Theorem 34.2. Suppose there is one `ε > 0` such that, for every smooth
compactly supported `f`, the Cauchy problem `∂u/∂t = A u`, `u(0, ·) = f` has a bounded solution of
class `C^{1,2}` on `[0, ε] × ℝ^d`, where `A` has diffusion matrix `σσᵀ` and drift `b`. Then
uniqueness in law holds for the equation `(σ, b)` for every initial law. The bound on `u` may depend
on `f`. For a counterexample with solvability for just one `f`, see
`exists_isCauchySolutionOn_and_not_uniquenessInLaw`. A separate measurability hypothesis on the
coefficients is unnecessary. A solution requires progressive coefficient functionals, which for
state functionals imply Borel measurability by restriction to constant paths at time zero. -/
theorem uniquenessInLaw_of_forall_exists_isCauchySolutionOn {d r : ℕ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ f ∈ smoothCompactSupport (Fin d → ℝ), ∃ u : ℝ → (Fin d → ℝ) → ℝ, (∃ C, ∀ t ∈ Set.Icc 0 ε, ∀ x, |u t x| ≤ C) ∧
      IsCauchySolutionOn (fun g x ↦ secondOrderOperator (σ x * (σ x).transpose) (b x) g x) 0 f u (Set.Icc 0 ε))
    (μ : Measure (Fin d → ℝ)) : UniquenessInLaw (stateFunctional σ) (stateFunctional b) μ := by
  exact Kallenberg.Internal.PotentialTheory.uniquenessInLaw_of_forall_exists_isCauchySolutionOn hε h μ

/-- A counterexample for the reading of [kallenberg2021], Theorem 34.2, in which solvability for one
fixed nonzero `f` suffices. There are a Borel function `σ` on `ℝ` with `|σ| ≤ 1` and a smooth
compactly supported `f ≠ 0` such that `∂u/∂t = ½ σ² u''`, `u(0, ·) = f` has a bounded solution of
class `C^{1,2}` on `[0, ∞) × ℝ`, while `dX = σ(X) dB`, `X_0 = 0` has weak solutions with distinct
laws. Take `σ(x) = 1` for `0 < |x| < 1` and `σ(x) = 0` elsewhere, take `f = 1` on a neighborhood of
`[-1, 1]`, and set `u(t, x) = f(x)`. One law is that of the constant process `0`; under the other
one, a time-changed Brownian motion, the process is not constant. -/
theorem exists_isCauchySolutionOn_and_not_uniquenessInLaw :
    ∃ σ : ℝ → ℝ, Measurable σ ∧ (∀ x, |σ x| ≤ 1) ∧ ∃ f ∈ smoothCompactSupport (Fin 1 → ℝ), f ≠ 0 ∧ ∃ u : ℝ → (Fin 1 → ℝ) → ℝ,
      (∃ C, ∀ t ∈ Set.Ici 0, ∀ x, |u t x| ≤ C) ∧
        IsCauchySolutionOn (fun g x ↦ secondOrderOperator (Matrix.of fun _ _ ↦ σ (x 0) ^ 2) 0 g x) 0 f u (Set.Ici 0) ∧
          ¬ UniquenessInLaw (scalarDiffusion σ) (scalarDrift 0) (Measure.dirac 0) := by
  exact Kallenberg.Internal.PotentialTheory.exists_isCauchySolutionOn_and_not_uniquenessInLaw

end Kallenberg
