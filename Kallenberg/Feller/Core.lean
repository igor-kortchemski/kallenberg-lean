/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Internal.Feller.OperatorCoreChecks
public import Kallenberg.Internal.Feller.GeneratorCores

/-! # Cores of semigroup generators

[kallenberg2021], 17.8, 17.9. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg

/-! ### 17.8: closure and cores -/

section Closure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →ₗ.[ℝ] E} {D : Submodule ℝ E}

/-- [kallenberg2021], before Lemma 17.8, a check of Mathlib's `LinearPMap.IsClosable`: `A` is
closable iff `f_n → 0` in the domain and `A f_n → g` imply `g = 0`. -/
theorem isClosable_iff_forall_seq :
    A.IsClosable ↔ ∀ (u : ℕ → A.domain) (g : E), Tendsto (fun n ↦ (u n : E)) atTop (𝓝 0) →
      Tendsto (fun n ↦ A (u n)) atTop (𝓝 g) → g = 0 := by
  exact Kallenberg.Internal.Feller.isClosable_iff_forall_seq

/-- [kallenberg2021], before Lemma 17.8, a check of Mathlib's `LinearPMap.HasCore`: let `A` be
closed, and let `D` be a subspace of its domain. Equivalent are: `D` is a core for `A` in Mathlib's
sense; the restriction of `A` to `D` is closable with closure `A`, which is the book's definition;
for each `f` in the domain there are `f_n ∈ D` with `f_n → f` and `A f_n → A f`. -/
theorem hasCore_tfae (hA : A.IsClosed) (hD : D ≤ A.domain) :
    [A.HasCore D,
      (A.domRestrict D).graph.topologicalClosure = A.graph,
      ∀ f : A.domain, ∃ u : ℕ → D, Tendsto (fun n ↦ (u n : E)) atTop (𝓝 f) ∧
        Tendsto (fun n ↦ A ⟨u n, hD (u n).2⟩) atTop (𝓝 (A f))].TFAE := by
  exact Kallenberg.Internal.Feller.hasCore_tfae hA hD

/-- [kallenberg2021], before Lemma 17.8: a closed operator is determined by its restriction to a
core. -/
theorem eq_of_hasCore_of_domRestrict_eq {B : E →ₗ.[ℝ] E} (hA : A.HasCore D) (hB : B.HasCore D)
    (h : A.domRestrict D = B.domRestrict D) : A = B := by
  exact Kallenberg.Internal.Feller.eq_of_hasCore_of_domRestrict_eq hA hB h

end Closure

section Cores

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- [kallenberg2021], Lemma 17.8 (i): the generator of a Feller semigroup is closed. -/
theorem isClosed_semigroupGenerator (hT : IsFellerSemigroup T) : (semigroupGenerator T).IsClosed := by
  exact Kallenberg.Internal.Feller.isClosed_semigroupGenerator hT

/-- [kallenberg2021], Lemma 17.8 (ii): let `(A, 𝒟)` be the generator of a Feller semigroup, `λ > 0`,
and `D ⊆ 𝒟` a subspace. Then `D` is a core for `A` iff `(λ - A) D` is dense in `C₀(S)`. -/
theorem hasCore_semigroupGenerator_iff_dense (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam)
    {D : Submodule ℝ C₀(S, ℝ)} (hD : D ≤ (semigroupGenerator T).domain) :
    (semigroupGenerator T).HasCore D ↔
      Dense (Set.range fun f : D ↦ lam • (f : C₀(S, ℝ)) - semigroupGenerator T ⟨f, hD f.2⟩) := by
  exact Kallenberg.Internal.Feller.hasCore_semigroupGenerator_iff_dense hT hlam hD

/-! ### 17.9: invariance and cores -/

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
/-- [kallenberg2021], before Proposition 17.9: for any set `B ⊆ C₀(S)`, the linear span of
`⋃_t T_t B` is invariant under the semigroup. -/
theorem map_mem_span_iUnion_image (hT : IsFellerSemigroup T) (B : Set C₀(S, ℝ)) (t : ℝ≥0) {f : C₀(S, ℝ)}
    (hf : f ∈ Submodule.span ℝ (⋃ s, T s '' B)) : T t f ∈ Submodule.span ℝ (⋃ s, T s '' B) := by
  exact Kallenberg.Internal.Feller.map_mem_span_iUnion_image hT B t hf

/-- [kallenberg2021], Proposition 17.9 (Watanabe): let `(A, 𝒟)` be the generator of a Feller
semigroup. Every subspace `D ⊆ 𝒟` which is dense in `C₀(S)` and invariant, `T_t D ⊆ D` for all
`t ≥ 0`, is a core for `A`. -/
theorem hasCore_semigroupGenerator_of_dense_of_invariant (hT : IsFellerSemigroup T) {D : Submodule ℝ C₀(S, ℝ)}
    (hD : D ≤ (semigroupGenerator T).domain) (hdense : Dense (D : Set C₀(S, ℝ))) (hinv : ∀ t, ∀ f ∈ D, T t f ∈ D) :
    (semigroupGenerator T).HasCore D := by
  exact Kallenberg.Internal.Feller.hasCore_semigroupGenerator_of_dense_of_invariant hT hD hdense hinv

end Cores

end Kallenberg

