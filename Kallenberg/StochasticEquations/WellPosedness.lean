/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.ContinuousCoefficientExistence
public import Kallenberg.Internal.StochasticEquations.InitialLawContinuity
public import Kallenberg.Internal.StochasticEquations.SolutionKernelMixtures
public import Kallenberg.Internal.StochasticEquations.StrongMarkovProperty
public import Kallenberg.Internal.StochasticEquations.FellerSemigroupConstruction

/-! # Well posed martingale problems and Feller semigroups

[kallenberg2021], 32.9 to 32.11. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u v

open ContinuousMap

namespace Kallenberg

/-! ### 32.7 and 32.8: weak solutions and martingale problems -/

section WeakSolutions

variable {d r : ℕ} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

/-! ### 32.9: weak existence and continuity -/

/-- [kallenberg2021], Theorem 32.9 (i) (Skorohod): let `σ` and `b` be bounded and progressive, with
`σ(t, ·)` and `b(t, ·)` continuous on the path space, for the locally uniform topology, for every
`t`. Then the martingale problem for `(σ σ', b)` has a solution for every initial law. No continuity
in `t` is assumed. The processes `M^f` are true martingales. -/
theorem exists_isLocalMartingaleProblemLaw_of_continuous (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hbdd : IsBoundedCoefficients σ b) (hσc : ∀ t, Continuous (σ t)) (hbc : ∀ t, Continuous (b t)) (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] :
    ∃ Q, IsLocalMartingaleProblemLaw (fun t x ↦ σ t x * (σ t x).transpose) b Q ∧ Q.map (fun x ↦ x 0) = μ ∧
      ∀ f ∈ smoothCompactSupport (Fin d → ℝ),
        Martingale (martingaleProblemProcess (fun t x ↦ σ t x * (σ t x).transpose) b f) (evalFiltration (Fin d → ℝ)) Q := by
  exact Kallenberg.Internal.StochasticEquations.exists_isLocalMartingaleProblemLaw_of_continuous hσ hb hbdd hσc hbc μ

/-- [kallenberg2021], Theorem 32.9 (ii): in the situation of (i), if the solution `P_μ` of the
martingale problem is unique for every initial law `μ`, then `μ ↦ P_μ` is continuous for the weak
topologies. -/
theorem continuous_of_isUniqueLocalMartingaleProblemLaw (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hbdd : IsBoundedCoefficients σ b) (hσc : ∀ t, Continuous (σ t)) (hbc : ∀ t, Continuous (b t))
    {Φ : ProbabilityMeasure (Fin d → ℝ) → ProbabilityMeasure C(ℝ≥0, Fin d → ℝ)}
    (hΦ : ∀ μ : ProbabilityMeasure (Fin d → ℝ),
      IsUniqueLocalMartingaleProblemLaw (fun t x ↦ σ t x * (σ t x).transpose) b μ (Φ μ)) :
    Continuous Φ := by
  exact Kallenberg.Internal.StochasticEquations.continuous_of_isUniqueLocalMartingaleProblemLaw hσ hb hbdd hσc hbc hΦ

end WeakSolutions

/-! ### 32.10 and 32.11: measurability, mixtures, strong Markov and Feller properties -/

section WellPosed

variable {d : ℕ}

/-- [kallenberg2021], Theorem 32.10 (Stroock and Varadhan): let `a` and `b` be progressive, such
that for every `x` the local martingale problem for `(a, b)` with initial law `δ_x` has a unique
solution `P_x`. Then (i) the `P_x` form a kernel `κ`, and (ii) for every initial law `μ` the local
martingale problem has the unique solution `P_μ = ∫ P_x μ(dx)`. -/
theorem exists_kernel_isUniqueLocalMartingaleProblemLaw {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    (h : ∀ x, IsWellPosed a b (Measure.dirac x)) :
    ∃ κ : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ), (∀ x, IsUniqueLocalMartingaleProblemLaw a b (Measure.dirac x) (κ x)) ∧
      ∀ μ : Measure (Fin d → ℝ), IsProbabilityMeasure μ → IsUniqueLocalMartingaleProblemLaw a b μ (μ.bind κ) := by
  exact Kallenberg.Internal.StochasticEquations.exists_kernel_isUniqueLocalMartingaleProblemLaw ha hb h

variable {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ} {κ : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ)}

/-- [kallenberg2021], Theorem 32.11 (i) (Stroock and Varadhan): let `a` and `b` be measurable
functions on `ℝ^d`, such that for every `x` the local martingale problem with initial law `δ_x` has
the unique solution `P_x = κ x`. Then the family `(P_x)` has the strong Markov property: under
`P_μ`, for every initial law `μ` and every optional time `τ` of the right-continuous filtration `𝓖⁺`
of the canonical process, given `𝓖⁺_τ` the shifted path has the law `P_{X_τ}` on `{τ < ∞}`. That the
`P_x` form a kernel is Theorem 32.10. -/
theorem hasStrongMarkovAt_of_isUniqueLocalMartingaleProblemLaw (ha : Measurable a) (hb : Measurable b)
    (hκ : ∀ x, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b) (Measure.dirac x) (κ x))
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] {τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0}
    (hτ : IsStoppingTime (evalFiltration (Fin d → ℝ)).rightCont τ) :
    HasStrongMarkovAt (fun (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) ↦ x t) (κ.map fun x t ↦ x t) τ hτ.ambientSpace (μ.bind κ) := by
  exact Kallenberg.Internal.StochasticEquations.hasStrongMarkovAt_of_isUniqueLocalMartingaleProblemLaw ha hb hκ μ hτ

/-- [kallenberg2021], Theorem 32.11 (ii), with a precise meaning for "extends uniquely": if moreover
`a` and `b` are bounded and continuous, then `T_t f(x) = E_x f(X_t)` defines a Feller semigroup on
`C₀(ℝ^d)`; its generator extends the operator `A` of formula (15), defined on the infinitely
differentiable functions with compact support; and `T` is the only Feller semigroup whose generator
extends `A`. The uniqueness is among generators of Feller semigroups: as an operator, `A` has many
linear extensions. -/
theorem exists_isFellerSemigroup_extendsSecondOrderOperator_and_unique (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ x, (∀ i j, |a x i j| ≤ K) ∧ ∀ i, |b x i| ≤ K)
    (hκ : ∀ x, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b) (Measure.dirac x) (κ x)) :
    ∃ T : ℝ≥0 → C₀(Fin d → ℝ, ℝ) →L[ℝ] C₀(Fin d → ℝ, ℝ), IsFellerSemigroup T ∧ (∀ t f x, T t f x = ∫ w, f (w t) ∂κ x) ∧
      (semigroupGenerator T).ExtendsSecondOrderOperator a b ∧
        ∀ T' : ℝ≥0 → C₀(Fin d → ℝ, ℝ) →L[ℝ] C₀(Fin d → ℝ, ℝ), IsFellerSemigroup T' →
          (semigroupGenerator T').ExtendsSecondOrderOperator a b → T' = T := by
  exact Kallenberg.Internal.StochasticEquations.exists_isFellerSemigroup_extendsSecondOrderOperator_and_unique ha hb hbdd hκ

end WellPosed

end Kallenberg

