/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Feller.GeneratorResolvent
public import Kallenberg.Internal.Feller.SemigroupUniqueness

/-! # Auxiliary results: supplement to 17.11: all λ, and uniqueness

Lemmas for the proofs of the statements of `Kallenberg.Feller.HilleYosida`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]

/-- A supplement to [kallenberg2021], Theorem 17.11: if `A` is closable and its closure is the
generator of a Feller semigroup, then condition (ii) holds for every `λ > 0`, and there is only one
such semigroup. -/
theorem dense_range_of_closure_eq_generator {A : C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ)} (hA : A.IsClosable)
    (h : ∃ T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ), IsFellerSemigroup T ∧ semigroupGenerator T = A.closure) :
    (∀ lam : ℝ, 0 < lam → Dense (Set.range fun f : A.domain ↦ lam • (f : C₀(S, ℝ)) - A f)) ∧
      ∃! T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ), IsFellerSemigroup T ∧ semigroupGenerator T = A.closure := by
  rcases h with ⟨T, hT, hG⟩
  have hgraph : (semigroupGenerator T).graph = A.graph.topologicalClosure := by
    rw [hG, ← hA.graph_closure_eq_closure_graph]
  refine ⟨?_, ?_⟩
  · intro lam hlam
    let Φ : C₀(S, ℝ) × C₀(S, ℝ) → C₀(S, ℝ) := fun p ↦ lam • p.1 - p.2
    have hΦcont : Continuous Φ := by
      fun_prop
    have hmaps : Set.MapsTo Φ (A.graph : Set (C₀(S, ℝ) × C₀(S, ℝ)))
        (Set.range fun f : A.domain ↦ lam • (f : C₀(S, ℝ)) - A f) := by
      intro p hp
      obtain ⟨f, hf, hAf⟩ := (LinearPMap.mem_graph_iff A).mp hp
      refine ⟨f, ?_⟩
      dsimp only [Φ]
      rw [← hf, ← hAf]
    intro g
    let p : C₀(S, ℝ) × C₀(S, ℝ) :=
      (fellerResolvent T lam g, lam • fellerResolvent T lam g - g)
    have hpG : p ∈ (semigroupGenerator T).graph :=
      (mem_graph_semigroupGenerator_iff_resolvent hT hlam p).mpr ⟨g, rfl⟩
    have hpcl : p ∈ closure (A.graph : Set (C₀(S, ℝ) × C₀(S, ℝ))) := by
      have hpcl' : p ∈ (A.graph.topologicalClosure : Set (C₀(S, ℝ) × C₀(S, ℝ))) := by
        rw [SetLike.mem_coe, ← hgraph]
        exact hpG
      rwa [Submodule.topologicalClosure_coe] at hpcl'
    have hmem : Φ p ∈ closure (Set.range fun f : A.domain ↦ lam • (f : C₀(S, ℝ)) - A f) :=
      map_mem_closure hΦcont hpcl hmaps
    have hΦp : Φ p = g := by
      dsimp only [Φ, p]
      module
    rwa [hΦp] at hmem
  · refine ⟨T, ⟨hT, hG⟩, ?_⟩
    rintro T' ⟨hT', hG'⟩
    exact eq_of_semigroupGenerator_eq hT' hT (hG'.trans hG.symm)

end Kallenberg.Internal.Feller
