/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.FeynmanKacGenerator
public import Kallenberg.Feller.Generator

/-! # Auxiliary results: The Feynman-Kac function solves the Cauchy problem, in the norm of C₀

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.FeynmanKac`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.PotentialTheory

section Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)]
  [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {Q : Kernel (OnePoint S) (FellerPath S)}

/-- [kallenberg2021], Theorem 34.1 (ii): the Feynman-Kac semigroup solves the Cauchy problem in the
norm of `C₀(S)`, with initial value in the domain of the generator and derivative `A u - v u`. -/
theorem hasDerivWithinAt_feynmanKacTransition (hQ : IsFellerFamily T Q) {v : S → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x)
    (hvb : ∃ C, ∀ x, v x ≤ C) (f : (semigroupGenerator T).domain) :
    ∃ U : ℝ≥0 → (semigroupGenerator T).domain, U 0 = f ∧
      (∀ t (x : S), (U t : C₀(S, ℝ)) x = feynmanKacTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1)
        (fun y ↦ y.elim 0 v) t (fun y ↦ y.elim 0 (f : C₀(S, ℝ))) x) ∧
      ∀ t : ℝ≥0, ∃ g : C₀(S, ℝ), (∀ x, g x = semigroupGenerator T (U t) x - v x * (U t : C₀(S, ℝ)) x) ∧
        HasDerivWithinAt (fun s : ℝ ↦ (U s.toNNReal : C₀(S, ℝ))) g (Set.Ici 0) t := by
  obtain ⟨T', hT', hval, hdom, hgen⟩ := exists_isFellerSemigroup_feynmanKacTransition hQ hv hv0 hvb
  have hsub' : ((semigroupGenerator T').domain : Set C₀(S, ℝ)) ⊆ (semigroupGenerator T).domain := by
    rw [hdom]
  have hsub : ((semigroupGenerator T).domain : Set C₀(S, ℝ)) ⊆ (semigroupGenerator T').domain := by
    rw [← hdom]
  let f' : (semigroupGenerator T').domain := ⟨(f : C₀(S, ℝ)), hsub f.2⟩
  have hstep : ∀ t : ℝ≥0, HasDerivWithinAt (fun s : ℝ ↦ T' s.toNNReal f') (T' t (semigroupGenerator T' f')) (Set.Ici 0) t ∧
      ∃ h : T' t f' ∈ (semigroupGenerator T').domain, T' t (semigroupGenerator T' f') = semigroupGenerator T' ⟨T' t f', h⟩ :=
    fun t ↦ hasDerivWithinAt_fellerSemigroup hT' f' t
  let U : ℝ≥0 → (semigroupGenerator T).domain := fun t ↦
    { val := T' t (f : C₀(S, ℝ))
      property := by
        have h : T' t (f' : C₀(S, ℝ)) ∈ (semigroupGenerator T').domain := (hstep t).2.choose
        exact hsub' h }
  refine ⟨U, ?_, ?_, ?_⟩
  · refine Subtype.ext ?_
    show T' 0 (f : C₀(S, ℝ)) = (f : C₀(S, ℝ))
    rw [hT'.zero]
    rfl
  · intro t x
    exact hval t (f : C₀(S, ℝ)) x
  · intro t
    obtain ⟨h, heq⟩ := (hstep t).2
    have h' : T' t (f : C₀(S, ℝ)) ∈ (semigroupGenerator T').domain := h
    let u' : (semigroupGenerator T').domain := ⟨T' t (f : C₀(S, ℝ)), h'⟩
    have heq' : T' t (semigroupGenerator T' f') = semigroupGenerator T' u' := heq
    refine ⟨T' t (semigroupGenerator T' f'), ?_, ?_⟩
    · intro x
      rw [heq']
      exact hgen u' (U t) rfl x
    · have hder := (hstep t).1
      have hfun : (fun s : ℝ ↦ (U s.toNNReal : C₀(S, ℝ))) = fun s : ℝ ↦ T' s.toNNReal f' := by
        ext s
        rfl
      rw [hfun]
      exact hder

end Feller

end Kallenberg.Internal.PotentialTheory
