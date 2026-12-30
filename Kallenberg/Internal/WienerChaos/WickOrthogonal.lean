/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickProducts
public import Kallenberg.WienerChaos.GaussianProcessLp
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Logic.Equiv.Defs

/-! # Auxiliary results: Orthogonal products and permutation splitting

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.WickIntegrals`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open InnerProductSpace

universe u w

namespace Kallenberg.Internal.WienerChaos

namespace WickOrthogonal

/-- Permutations of `Fin (n + 1)` decompose uniformly according to the image of zero. -/
theorem split (n : ℕ) :
    ∃ D : Equiv.Perm (Fin (n + 1)) ≃ Fin (n + 1) × Equiv.Perm (Fin n),
      ∀ i q, D.symm (i, q) 0 = i ∧
        ∀ j : Fin n, D.symm (i, q) j.succ = i.succAbove (q j) := by
  cases n with
  | zero =>
      exact ⟨Equiv.Perm.decomposeFin (n := 0), fun i q =>
        ⟨Equiv.Perm.decomposeFin_symm_apply_zero i q, fun j => Fin.elim0 j⟩⟩
  | succ n =>
      exact ⟨Equiv.Perm.decomposeFin', fun i q =>
        ⟨Equiv.Perm.decomposeFin'Symm_zero i q,
          fun j => Equiv.Perm.decomposeFin'Symm_succ i q j⟩⟩

end WickOrthogonal

variable {Ω : Type w} {m : MeasurableSpace Ω}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pairwise orthogonal vectors reduce the Wick product to the product of its coordinates. -/
theorem wickProduct_of_pairwise_orthogonal (ζ : H → Ω → ℝ) {n : ℕ}
    (h : Fin n → H) (hh : Pairwise (fun i j ↦ inner ℝ (h i) (h j) = 0)) (ω : Ω) :
    wickProduct ζ h ω = ∏ i, ζ (h i) ω := by
  classical
  unfold wickProduct
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp
  · intro p _ hp
    by_cases hinv : p * p = 1
    · simp only [hinv, ↓reduceIte]
      have hne : ∃ i, p i ≠ i := by
        by_contra! hfix
        apply hp
        apply Equiv.ext
        intro i
        simpa using hfix i
      obtain ⟨i, hi⟩ := hne
      have hinv_apply (j : Fin n) : p (p j) = j := by
        have hj := congrArg (fun q : Equiv.Perm (Fin n) => q j) hinv
        simpa using hj
      by_cases hip : i < p i
      · apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [hi, hip, hh hip.ne]
      · have hpi : p i < i := lt_of_le_of_ne (le_of_not_gt hip) hi
        apply Finset.prod_eq_zero (Finset.mem_univ (p i))
        simp [hinv_apply, hpi, hpi.ne', hh hpi.ne]
    · simp [hinv]
  · simp

end Kallenberg.Internal.WienerChaos
