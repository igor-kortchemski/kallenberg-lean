/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.ProgressiveFunctionals
public import Kallenberg.Internal.StochasticEquations.BoundedSolutionsAndExplosion
public import Kallenberg.Internal.StochasticEquations.CanonicalWeakSolutions
public import Kallenberg.Internal.StochasticEquations.PathwiseUniquenessTransfer
public import Kallenberg.Internal.StochasticEquations.StrongExistenceChecks

/-! # Progressive path functionals and stochastic equations

[kallenberg2021], 32.1, 32.5, 32.7, 32.12 to 32.14. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u v

open ContinuousMap

namespace Kallenberg

/-! ### Checks of the definitions: functionals of paths -/

section PathChecks

/-- Check of `IsProgressiveFunctional`: the value `g t x` depends only on the path `x` on `[0, t]`.
-/
theorem eq_of_isProgressiveFunctional {E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F]
    [T2Space F] {g : ℝ≥0 → C(ℝ≥0, E) → F} (hg : IsProgressiveFunctional g) {t : ℝ≥0} {x y : C(ℝ≥0, E)} (h : ∀ s ≤ t, x s = y s) :
    g t x = g t y := by
  exact Kallenberg.Internal.StochasticEquations.eq_of_isProgressiveFunctional hg h

/-- Check of `functionalAlong`: for a random continuous path `X` and a progressive functional `g`,
it is the process `g(t, X)`. -/
theorem functionalAlong_eq {Ω E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F] [T2Space F]
    {g : ℝ≥0 → C(ℝ≥0, E) → F} (hg : IsProgressiveFunctional g) (X : Ω → C(ℝ≥0, E)) (t : ℝ≥0) (ω : Ω) :
    functionalAlong g (fun t ω ↦ X ω t) t ω = g t (X ω) := by
  exact Kallenberg.Internal.StochasticEquations.functionalAlong_eq hg X t ω

/-- [kallenberg2021], after Lemma 32.1: in the diffusion case the coefficients are automatically
progressive. Measurability is strong measurability; for values in a space of vectors or matrices the
two notions agree. -/
theorem isProgressiveFunctional_stateFunctional {d : ℕ} {F : Type*} [TopologicalSpace F] {g : (Fin d → ℝ) → F}
    (hg : StronglyMeasurable g) : IsProgressiveFunctional (stateFunctional g) := by
  exact Kallenberg.Internal.StochasticEquations.isProgressiveFunctional_stateFunctional hg

end PathChecks

/-! ### 32.1: progressive functions -/

/-- [kallenberg2021], Lemma 32.1: let `f` be a progressive function on `ℝ₊ × C(ℝ₊, E)`, for the
filtration induced by the evaluations, and `X` a continuous `𝓕`-adapted process. Then the process
`f(t, X)` is `𝓕`-progressive. No completeness of `𝓕` is needed, since `X` is continuous for every
`ω`. The book has `E = ℝ^d`. -/
theorem isStronglyProgressive_comp_of_isProgressiveFunctional {Ω E F : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F] {f : ℝ≥0 → C(ℝ≥0, E) → F}
    (hf : IsProgressiveFunctional f) {X : Ω → C(ℝ≥0, E)} (hX : Adapted 𝓕 fun t ω ↦ X ω t) :
    IsStronglyProgressive 𝓕 fun t ω ↦ f t (X ω) := by
  exact Kallenberg.Internal.StochasticEquations.isStronglyProgressive_comp_of_isProgressiveFunctional hf hX

/-! ### Checks of the definitions: solutions of equations -/

section SolutionChecks

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {d r : ℕ}
  {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
  {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

/-- Check of `IsSDESolution`: for progressive coefficients, `(X, B)` solves the equation `(σ, b)`
iff `B` is an `𝓕`-Brownian motion for the right-continuous complete filtration `𝓕`, `X` is adapted,
condition (3) holds, and `X^i_t = X^i_0 + ∑_j ∫_0^t σ^i_j(s, X) dB^j_s + ∫_0^t b^i(s, X) ds` at all
times, almost surely, with the integrals of Theorem 18.11. -/
theorem isSDESolution_iff (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) {X : Ω → C(ℝ≥0, Fin d → ℝ)} :
    IsSDESolution σ b 𝓕 P B X ↔
      𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsFiltrationBrownianVec 𝓕 P (fun t ω ↦ B ω t) ∧ Adapted 𝓕 (fun t ω ↦ X ω t) ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
          ∫⁻ s in Set.Ioc 0 t, (∑ i, ∑ j, ‖σ s (X ω) i j‖ₑ ^ 2 + ∑ i, ‖b s (X ω) i‖ₑ) ∂lebesgueNNReal < ∞) ∧
        ∃ J : Fin d → Fin r → ℝ≥0 → Ω → ℝ,
          (∀ i j, IsStochasticIntegral 𝓕 P (fun t ω ↦ B ω t j) (fun t ω ↦ σ t (X ω) i j) (J i j)) ∧
            ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : Fin d),
              X ω t i = X ω 0 i + ∑ j, J i j t ω + ∫ s in Set.Ioc 0 t, b s (X ω) i ∂lebesgueNNReal := by
  exact Kallenberg.Internal.StochasticEquations.isSDESolution_iff hσ hb

/-- Check of `IsSDEImage`: for bounded progressive coefficients and a continuous adapted process
`X`, the right-hand side `S_X` of the equation exists, and it is almost surely unique. -/
theorem exists_isSDEImage_and_unique [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hB : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ B ω t) (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hbdd : IsBoundedCoefficients σ b) {X : Ω → C(ℝ≥0, Fin d → ℝ)} (hX : Adapted 𝓕 fun t ω ↦ X ω t) :
    (∃ S, IsSDEImage σ b 𝓕 P B X S) ∧
      ∀ S S', IsSDEImage σ b 𝓕 P B X S → IsSDEImage σ b 𝓕 P B X S' → ∀ᵐ ω ∂P, S ω = S' ω := by
  exact Kallenberg.Internal.StochasticEquations.exists_isSDEImage_and_unique h𝓕 hB hσ hb hbdd hX

/-- Check of `IsSDESolutionBefore` and `IsExplosionTime`: the equation `dX = X² dt`, with no
Brownian term, has from `1` the solution `X_t = 1 / (1 - t)`, which explodes at the time `1`. -/
theorem isSDESolutionBefore_inv_one_sub [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} (hW : IsFiltrationBrownianVec 𝓕 P W) :
    IsSDESolutionBefore (scalarDiffusion fun _ ↦ 0) (scalarDrift fun x ↦ x ^ 2) 𝓕 P W (fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0))
        (fun t _ _ ↦ (1 - (t : ℝ))⁻¹) ∧
      IsExplosionTime P (fun _ : Ω ↦ ((1 : ℝ≥0) : WithTop ℝ≥0)) fun t _ (_ : Fin 1) ↦ (1 - (t : ℝ))⁻¹ := by
  exact Kallenberg.Internal.StochasticEquations.isSDESolutionBefore_inv_one_sub h𝓕 hW

/-- Check of `IsWeakSolutionLaw`: the sample space of a weak solution may be taken in `Type`. The
law of a solution on any sample space is the law of a solution on such a space. -/
theorem isWeakSolutionLaw_of_isSDESolution (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    {X : Ω → C(ℝ≥0, Fin d → ℝ)} (hX : IsSDESolution σ b 𝓕 P B X) : IsWeakSolutionLaw σ b (P.map X) := by
  exact Kallenberg.Internal.StochasticEquations.isWeakSolutionLaw_of_isSDESolution hσ hb hX

/-- Check of `PathwiseUniqueness`: if it holds with the sample spaces in `Type`, then it holds on
every sample space. -/
theorem ae_eq_of_pathwiseUniqueness (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) {X Y : Ω → C(ℝ≥0, Fin d → ℝ)}
    (h : PathwiseUniqueness σ b (P.map fun ω ↦ X ω 0)) (hX : IsSDESolution σ b 𝓕 P B X) (hY : IsSDESolution σ b 𝓕 P B Y)
    (h0 : ∀ᵐ ω ∂P, X ω 0 = Y ω 0) : ∀ᵐ ω ∂P, X ω = Y ω := by
  exact Kallenberg.Internal.StochasticEquations.ae_eq_of_pathwiseUniqueness hσ hb h hX hY h0

/-- Check of `StrongExistence`: if it holds with the sample spaces in `Type`, then there is a strong
solution on every sample space, also when the filtration is complete but not right-continuous. The
solution is then adapted to that filtration, and it solves the equation for the right-continuous
one. -/
theorem exists_isSDESolution_of_strongExistence (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) (h𝓕 : 𝓕.IsCompleteFor P)
    (hB : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ B ω t) {ξ : Ω → Fin d → ℝ} (hξ : Measurable[𝓕 0] ξ) (hex : StrongExistence σ b (P.map ξ)) :
    ∃ X : Ω → C(ℝ≥0, Fin d → ℝ), IsSDESolution σ b 𝓕.rightCont P B X ∧ Adapted 𝓕 (fun t ω ↦ X ω t) ∧ ∀ᵐ ω ∂P, X ω 0 = ξ ω := by
  exact Kallenberg.Internal.StochasticEquations.exists_isSDESolution_of_strongExistence hσ hb h𝓕 hB hξ hex

end SolutionChecks

end Kallenberg

