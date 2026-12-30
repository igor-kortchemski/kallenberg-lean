/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.DefinitionsStrongSolution
public import Kallenberg.Internal.StochasticEquations.FiltrationTransfer
public import Kallenberg.Internal.StochasticEquations.RawFiltration

/-! # Strong solutions on arbitrary filtrations

[kallenberg2021], 32.14, 32.15. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology

universe u v

/-! ### Definition: strong solutions on an arbitrary filtration -/

namespace Kallenberg

variable {d r : ℕ} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

/-! ### Checks of the definition -/

section Checks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))}
  {ξ : Ω → Fin d → ℝ} {X : Ω → C(ℝ≥0, Fin d → ℝ)}

/-- Check of `IsStrongSolution`: for a right-continuous and complete filtration, a strong solution
is a solution in the sense of `IsSDESolution` that starts at `ξ` almost surely, as in the definition
of `StrongExistence`. -/
theorem isStrongSolution_iff_isSDESolution [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) (hξ : Measurable[𝓕 0] ξ) :
    IsStrongSolution σ b 𝓕 P B ξ X ↔ IsSDESolution σ b 𝓕 P B X ∧ ∀ᵐ ω ∂P, X ω 0 = ξ ω := by
  exact Kallenberg.Internal.StochasticEquations.isStrongSolution_iff_isSDESolution h𝓕 hξ

/-- Check of `IsStrongSolution`: the predictable process in the definition exists as soon as the
other three conditions hold, for any filtration and any `𝓕 0`-measurable `ξ`. -/
theorem isStrongSolution_iff_of_measurable_initial (hξ : Measurable[𝓕 0] ξ) :
    IsStrongSolution σ b 𝓕 P B ξ X ↔ Adapted (𝓕.completed P) (fun t ω ↦ X ω t) ∧
      IsSDESolution (Ω := NullMeasurableSpace Ω P) σ b (𝓕.augmentation P) P.completion B X ∧ ∀ᵐ ω ∂P, X ω 0 = ξ ω := by
  exact Kallenberg.Internal.StochasticEquations.isStrongSolution_iff_of_measurable_initial hξ

end Checks

/-! ### 32.15 (ii): transfer of a functional solution -/

section Transfer

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {X : Ω → C(ℝ≥0, Fin d → ℝ)}

/-- [kallenberg2021], Lemma 32.15 (ii), for a complete filtration that need not be right-continuous.
Let `(X, B)` solve the equation `(σ, b)`, where `X` is adapted to the complete filtration induced by
`X_0` and `B`, and let `F` be any Borel measurable map with `X = F(X_0, B)` almost surely; it exists
by part (i), `exists_measurable_eq_comp_initial_brownian`. Let `𝓕'` be a complete filtration, `B'`
an `𝓕'`-Brownian motion and `ξ` an `𝓕' 0`-measurable vector with the law of `X_0`. Then
`X' = F(ξ, B')` is adapted to `𝓕'` itself, it solves the equation with `B'` for the right-continuous
filtration `𝓕'⁺`, and it starts at `ξ` almost surely. -/
theorem adapted_and_isSDESolution_rightCont_comp_of_isCompleteFor (hX : IsSDESolution σ b 𝓕 P B X)
    (hadapted : ∀ t : ℝ≥0, Measurable[(driverFiltration d r t).comap (fun ω ↦ (X ω 0, B ω)) ⊔
      MeasurableSpace.generateFrom {A | P A = 0}] fun ω ↦ X ω t)
    {F : (Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r)) → C(ℝ≥0, Fin d → ℝ)} (hF : Measurable F)
    (hXF : ∀ᵐ ω ∂P, X ω = F (X ω 0, B ω)) {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {𝓕' : Filtration ℝ≥0 m'} (h𝓕' : 𝓕'.IsCompleteFor P') {B' : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin r))}
    (hB' : IsFiltrationBrownianVec 𝓕' P' fun t ω ↦ B' ω t) {ξ : Ω' → Fin d → ℝ} (hξm : Measurable[𝓕' 0] ξ)
    (hξ : P'.map ξ = P.map fun ω ↦ X ω 0) :
    Adapted 𝓕' (fun t ω ↦ F (ξ ω, B' ω) t) ∧ IsSDESolution σ b 𝓕'.rightCont P' B' (fun ω ↦ F (ξ ω, B' ω)) ∧
      ∀ᵐ ω ∂P', F (ξ ω, B' ω) 0 = ξ ω := by
  exact Kallenberg.Internal.StochasticEquations.adapted_and_isSDESolution_rightCont_comp_of_isCompleteFor hX hadapted hF hXF h𝓕' hB' hξm hξ

/-- In the setting of [kallenberg2021], Lemma 32.15 (ii), let `(X, B)` solve `(σ, b)` with `X`
adapted to the completed filtration induced by `X_0` and `B`. Let `F` be any Borel measurable map
with `X = F(X_0, B)` almost surely. For every filtration `𝓕'`, every `𝓕'`-Brownian motion `B'` and
every `𝓕' 0`-measurable `ξ` with the law of `X_0`, `X' = F(ξ, B')` is a strong solution in the sense
of `IsStrongSolution`. It is adapted to the completion of `𝓕'` and agrees, almost surely at all
times together, with an `𝓕'`-adapted process. For an example in which no choice of `F` makes `X'`
itself `𝓕'`-adapted, see `exists_isSDESolution_forall_functional_not_adapted`. -/
theorem isStrongSolution_comp (hX : IsSDESolution σ b 𝓕 P B X)
    (hadapted : ∀ t : ℝ≥0, Measurable[(driverFiltration d r t).comap (fun ω ↦ (X ω 0, B ω)) ⊔
      MeasurableSpace.generateFrom {A | P A = 0}] fun ω ↦ X ω t)
    {F : (Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r)) → C(ℝ≥0, Fin d → ℝ)} (hF : Measurable F)
    (hXF : ∀ᵐ ω ∂P, X ω = F (X ω 0, B ω)) {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {𝓕' : Filtration ℝ≥0 m'} {B' : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin r))}
    (hB' : IsFiltrationBrownianVec 𝓕' P' fun t ω ↦ B' ω t) {ξ : Ω' → Fin d → ℝ} (hξm : Measurable[𝓕' 0] ξ)
    (hξ : P'.map ξ = P.map fun ω ↦ X ω 0) :
    IsStrongSolution σ b 𝓕' P' B' ξ fun ω ↦ F (ξ ω, B' ω) := by
  exact Kallenberg.Internal.StochasticEquations.isStrongSolution_comp hX hadapted hF hXF hB' hξm hξ

end Transfer

/-! ### 32.14 (i): strong existence and uniqueness in law -/

/-- In the setting of [kallenberg2021], Theorem 32.14 (i) (Yamada and Watanabe), let `σ` and `b` be
progressive, with weak existence and pathwise uniqueness for `(σ, b)` from every fixed point. Let
`μ` be any initial probability law. For every filtration `𝓕`, every `𝓕`-Brownian motion `B` and
every `𝓕 0`-measurable `ξ` with law `μ`, there is a strong solution in the sense of
`IsStrongSolution`. Uniqueness in law holds for `μ`. A solution with continuous paths at every
sample point and adapted to `𝓕` itself need not exist. See
`exists_pathwiseUniqueness_forall_modification_not_adapted`. -/
theorem exists_isStrongSolution_and_uniquenessInLaw_of_pathwiseUniqueness (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hex : ∀ x, WeakExistence σ b (Measure.dirac x)) (huniq : ∀ x, PathwiseUniqueness σ b (Measure.dirac x))
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    (∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r)))
        (ξ : Ω → Fin d → ℝ), IsProbabilityMeasure P → IsFiltrationBrownianVec 𝓕 P (fun t ω ↦ B ω t) → Measurable[𝓕 0] ξ →
          P.map ξ = μ → ∃ X : Ω → C(ℝ≥0, Fin d → ℝ), IsStrongSolution σ b 𝓕 P B ξ X) ∧
      UniquenessInLaw σ b μ := by
  exact Kallenberg.Internal.StochasticEquations.exists_isStrongSolution_and_uniquenessInLaw_of_pathwiseUniqueness hσ hb hex huniq μ

/-! ### Counterexamples to adaptedness for the raw canonical filtration -/

/-- A counterexample for the reading of [kallenberg2021], Theorem 32.14 (i), that requires a
solution with continuous paths at every sample point and adaptedness to the given filtration even
when it is incomplete. There are bounded progressive coefficients in dimension `1`, satisfying the
Lipschitz condition (8), for which weak existence and pathwise uniqueness hold from every point. On
continuous path space with Wiener measure `W`, let `B` be the canonical process and `𝓖` its raw
filtration. Then `B` is a Brownian motion for `𝓖`, and each constant `x` is `𝓖_0`-measurable. The
predicate `IsBasicTriple` requires a complete right-continuous filtration. If `X` solves the
equation for `B` under the augmentation of `𝓖` and the completion of `W`, no continuous-path
modification `Y` of `X` is adapted to the right-continuous filtration `𝓖⁺`, hence none is adapted to
`𝓖`. This includes `Y = X`. The assertion applies to every probability law `W` on this path space
under which the canonical process is Brownian. For strong existence in the sense of
`IsStrongSolution`, see `exists_isStrongSolution_and_uniquenessInLaw_of_pathwiseUniqueness`. Take
`b = 0` and `σ(t, x) = f(t)`, where `f` is the indicator of the union of the intervals
`(τ n, τ (n + 1/2)]`, `n = 0, 1, …`, with `τ u = 1 - e⁻ᵘ`. A continuous adapted version would have
finite values at time `1` on two paths `w` and `w + h`, although the difference of its increments on
`[0, τ N]` along these paths is `∑_{n < N} 1 / (n + 3/2)`. -/
theorem exists_pathwiseUniqueness_forall_modification_not_adapted :
    ∃ (σ : ℝ≥0 → C(ℝ≥0, Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin 1 → ℝ) → Fin 1 → ℝ),
      IsProgressiveFunctional σ ∧ IsProgressiveFunctional b ∧ IsBoundedCoefficients σ b ∧ IsLipschitzCoefficients σ b ∧
        (∀ x, WeakExistence σ b (Measure.dirac x)) ∧ (∀ x, PathwiseUniqueness σ b (Measure.dirac x)) ∧
          ∀ W : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin 1)), IsProbabilityMeasure W → IsBrownianVec (fun t w ↦ w t) W →
            IsFiltrationBrownianVec (evalFiltration (EuclideanSpace ℝ (Fin 1))) W (fun t w ↦ w t) ∧
              ∀ X Y : C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) → C(ℝ≥0, Fin 1 → ℝ),
                IsSDESolution (Ω := NullMeasurableSpace C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) W) σ b
                  ((evalFiltration (EuclideanSpace ℝ (Fin 1))).augmentation W) W.completion (fun w ↦ w) X →
                (∀ t, ∀ᵐ w ∂W, Y w t = X w t) →
                  ¬ Adapted (evalFiltration (EuclideanSpace ℝ (Fin 1))).rightCont fun t w ↦ Y w t := by
  exact Kallenberg.Internal.StochasticEquations.exists_pathwiseUniqueness_forall_modification_not_adapted

/-- A counterexample for the reading of [kallenberg2021], Lemma 32.15 (ii), that requires
adaptedness to an incomplete target filtration for some choice of `F`. For some bounded progressive
coefficients in dimension `1`, satisfying the Lipschitz condition (8), there is a solution `(X, B)`
with `X_0 = 0` everywhere and with `X` adapted to the completed filtration induced by `X_0` and `B`.
On continuous path space let `B'` be the canonical process, `𝓖` its raw filtration, and `ξ = 0`,
which has the law of `X_0`. Under any canonical Brownian probability law `W`, `B'` is Brownian for
`𝓖`. No Borel measurable `F` with `X = F(X_0, B)` almost surely makes `F(ξ, B')` adapted to the
right-continuous filtration `𝓖⁺` or to `𝓖`. Such maps `F` exist by
`exists_measurable_eq_comp_initial_brownian`. The coefficients are those of
`exists_pathwiseUniqueness_forall_modification_not_adapted`. The example
`exists_functional_solution_not_adapted` exhibits one nonadapted choice of `F` for an equation that
also has an adapted choice. -/
theorem exists_isSDESolution_forall_functional_not_adapted :
    ∃ (σ : ℝ≥0 → C(ℝ≥0, Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin 1 → ℝ) → Fin 1 → ℝ),
      IsProgressiveFunctional σ ∧ IsProgressiveFunctional b ∧ IsBoundedCoefficients σ b ∧ IsLipschitzCoefficients σ b ∧
        ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin 1)))
          (X : Ω → C(ℝ≥0, Fin 1 → ℝ)), IsProbabilityMeasure P ∧ IsSDESolution σ b 𝓕 P B X ∧ (∀ ω, X ω 0 = 0) ∧
            (∀ t : ℝ≥0, Measurable[(driverFiltration 1 1 t).comap (fun ω ↦ (X ω 0, B ω)) ⊔
              MeasurableSpace.generateFrom {A | P A = 0}] fun ω ↦ X ω t) ∧
            ∀ W : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin 1)), IsProbabilityMeasure W → IsBrownianVec (fun t w ↦ w t) W →
              IsFiltrationBrownianVec (evalFiltration (EuclideanSpace ℝ (Fin 1))) W (fun t w ↦ w t) ∧
                ∀ F : (Fin 1 → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) → C(ℝ≥0, Fin 1 → ℝ), Measurable F →
                  (∀ᵐ ω ∂P, X ω = F (X ω 0, B ω)) →
                    ¬ Adapted (evalFiltration (EuclideanSpace ℝ (Fin 1))).rightCont fun t w ↦ F (0, w) t := by
  exact Kallenberg.Internal.StochasticEquations.exists_isSDESolution_forall_functional_not_adapted

end Kallenberg
