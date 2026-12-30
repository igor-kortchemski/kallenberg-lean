/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Feller.MaximumPrinciple
public import Kallenberg.Internal.Feller.FellerGeneratorCriterion
public import Kallenberg.Internal.Feller.ResolventCriterionUniqueness

/-! # Generator criteria and maximality

[kallenberg2021], 17.11, 17.12. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### 17.11: generator criteria (Hille, Yosida) -/

section HilleYosida

variable {S : Type*} [TopologicalSpace S]

/-- [kallenberg2021], before Lemma 17.12: an operator on `C₀(S)` which satisfies the
positive-maximum principle is dissipative. -/
theorem isDissipative_of_positiveMaximumPrinciple {A : C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ)} (hA : A.PositiveMaximumPrinciple) :
    A.IsDissipative := by
  exact Kallenberg.Internal.Feller.isDissipative_of_positiveMaximumPrinciple hA

variable [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]

/-- [kallenberg2021], Theorem 17.11 (Hille, Yosida): a linear operator `A` from a subspace `𝒟` of
`C₀(S)` to `C₀(S)` has a closure, and this closure generates a Feller semigroup, iff: (i) `𝒟` is
dense; (ii) for some `λ₀ > 0`, the operator `λ₀ - A` has a dense range; (iii) `A` satisfies the
positive-maximum principle, that is `f ∨ 0 ≤ f(x)` implies `A f (x) ≤ 0`, for all `f ∈ 𝒟` and
`x ∈ S`. -/
theorem isClosable_and_closure_eq_generator_iff (A : C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ)) :
    (A.IsClosable ∧ ∃ T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ), IsFellerSemigroup T ∧ semigroupGenerator T = A.closure) ↔
      Dense (A.domain : Set C₀(S, ℝ)) ∧
        (∃ lam₀ : ℝ, 0 < lam₀ ∧ Dense (Set.range fun f : A.domain ↦ lam₀ • (f : C₀(S, ℝ)) - A f)) ∧
        A.PositiveMaximumPrinciple := by
  exact Kallenberg.Internal.Feller.isClosable_and_closure_eq_generator_iff A

/-- A supplement to [kallenberg2021], Theorem 17.11: if `A` is closable and its closure is the
generator of a Feller semigroup, then condition (ii) holds for every `λ > 0`, and there is only one
such semigroup. -/
theorem dense_range_of_closure_eq_generator {A : C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ)} (hA : A.IsClosable)
    (h : ∃ T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ), IsFellerSemigroup T ∧ semigroupGenerator T = A.closure) :
    (∀ lam : ℝ, 0 < lam → Dense (Set.range fun f : A.domain ↦ lam • (f : C₀(S, ℝ)) - A f)) ∧
      ∃! T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ), IsFellerSemigroup T ∧ semigroupGenerator T = A.closure := by
  exact Kallenberg.Internal.Feller.dense_range_of_closure_eq_generator hA h

/-! ### 17.12: maximality -/

/-- [kallenberg2021], Lemma 17.12: let `(A, 𝒟)` be the generator of a Feller semigroup, and let the
linear operator `(A', 𝒟')` be an extension of it which satisfies the positive-maximum principle.
Then `(A', 𝒟') = (A, 𝒟)`. The relation `A ≤ A'` means that `𝒟 ⊆ 𝒟'` and `A' = A` on `𝒟`. -/
theorem semigroupGenerator_eq_of_le {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hT : IsFellerSemigroup T)
    {A' : C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ)} (hle : semigroupGenerator T ≤ A') (hA' : A'.PositiveMaximumPrinciple) :
    semigroupGenerator T = A' := by
  exact Kallenberg.Internal.Feller.semigroupGenerator_eq_of_le hT hle hA'

end HilleYosida

end Kallenberg

