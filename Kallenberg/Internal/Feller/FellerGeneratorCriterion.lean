/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Feller.DissipativeInverse
public import Kallenberg.Internal.Feller.YosidaApproximation
public import Kallenberg.Internal.Feller.OperatorCoreChecks
public import Kallenberg.Internal.Feller.GeneratorResolvent
public import Kallenberg.Internal.Feller.MaximumPrinciple

/-! # Auxiliary results ([kallenberg2021], 17.11: the generator criterion)

Lemmas for the proofs of the statements of `Kallenberg.Feller.HilleYosida`. The two parts of the
proof are in `Helpers/DissipativeInverse.lean` (closure and inverse) and
`Helpers/YosidaApproximation.lean` (construction of the semigroup). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [T2Space S]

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
  constructor
  · rintro ⟨hcl, T, hT, hG⟩
    refine ⟨?_, ⟨1, zero_lt_one, dense_range_sub_of_sub_closure_surjective hcl fun g ↦ ?_⟩, ?_⟩
    · -- density of the domain of `A`
      have hGdense : Dense (A.closure.domain : Set C₀(S, ℝ)) := by
        rw [← hG]
        exact dense_domain_semigroupGenerator hT
      refine dense_closure.mp (hGdense.mono fun f hf ↦ ?_)
      obtain ⟨u, hu, _⟩ := ((hasCore_tfae hcl.closure_isClosed (LinearPMap.le_closure A).1).out 1 3
        rfl rfl).mp (LinearPMap.closureHasCore A) ⟨f, hf⟩
      exact mem_closure_of_tendsto hu (Eventually.of_forall fun n ↦ (u n).2)
    · -- surjectivity of `1 - A.closure`, hence density of the range of `1 - A`
      rw [← hG]
      obtain ⟨hr, hval⟩ := fellerResolvent_mem_domain hT zero_lt_one g
      exact ⟨⟨fellerResolvent T 1 g, hr⟩,
        (congrArg ((1 : ℝ) • fellerResolvent T 1 g - ·) hval).trans (sub_sub_cancel _ _)⟩
    · -- the positive-maximum principle passes to the restriction of `A.closure`
      have hPMPG : A.closure.PositiveMaximumPrinciple := by
        rw [← hG]
        exact positiveMaximumPrinciple_semigroupGenerator hT
      intro f x hf0 hmax
      have hf_eq : A f = A.closure ⟨(f : C₀(S, ℝ)), (LinearPMap.le_closure A).1 f.2⟩ :=
        (LinearPMap.le_closure A).2 rfl
      rw [hf_eq]
      exact hPMPG _ x hf0 hmax
  · rintro ⟨hdense, ⟨lam₀, hlam₀, hrange₀⟩, hPMP⟩
    have hcl := isClosable_of_dense_domain_and_positiveMaximumPrinciple hdense hPMP
    have hdiss := isDissipative_of_positiveMaximumPrinciple hPMP
    have hGdiss := isDissipative_closure hcl hdiss
    exact ⟨hcl, exists_isFellerSemigroup_semigroupGenerator_eq_closure hcl hPMP hdense hGdiss
      (sub_surjective_of_isDissipative hGdiss hlam₀
        (sub_closure_surjective_of_dense_range hcl hdiss hlam₀ hrange₀))⟩

end Kallenberg.Internal.Feller
