/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.TensorPowers
public import Kallenberg.Internal.WienerChaos.GramLift
public import Kallenberg.Internal.WienerChaos.PureSpan
public import Kallenberg.Internal.WienerChaos.SymmetricSpace
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Units.Equiv

/-! # Auxiliary results: Factor isometries and permutation averaging

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.TensorKernels`. -/

@[expose] public section

open InnerProductSpace

universe u

namespace Kallenberg.Internal.WienerChaos

/-- The linear isometric equivalence of the completed tensor power induced by permuting the factors
of a pure tensor. -/
theorem TensorPermutations.exists_perm {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (p : Equiv.Perm (Fin n)) :
    ∃ U : HilbertTensorPower (H := H) n ≃ₗᵢ[ℝ] HilbertTensorPower (H := H) n,
      ∀ h : Fin n → H, U (pureTensor h) = pureTensor (h ∘ p) := by
  classical
  have hrange : Set.range (fun h : Fin n → H => pureTensor (H := H) (h ∘ p)) =
      Set.range (fun h : Fin n → H => pureTensor (H := H) h) := by
    ext z
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h ∘ p, rfl⟩
    · rintro ⟨h, rfl⟩
      refine ⟨h ∘ p.symm, ?_⟩
      dsimp only
      have hcomp : (h ∘ p.symm) ∘ p = h := by
        funext i
        simp
      rw [hcomp]
  have hy : (Submodule.span ℝ (Set.range (fun h : Fin n → H =>
      pureTensor (H := H) (h ∘ p)))).topologicalClosure = ⊤ := by
    rw [hrange, PureSpan.dense H n]
  refine GramLift.equiv (fun h : Fin n → H => pureTensor (H := H) h)
    (fun h : Fin n → H => pureTensor (H := H) (h ∘ p))
    (PureSpan.dense H n) hy ?_
  intro a b
  rw [PureSpan.inner_pure, PureSpan.inner_pure]
  exact Equiv.prod_comp p (fun i => inner ℝ (a i) (b i))

private theorem symmetrization_pureTensor_aux {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (h : Fin n → H) :
    symmetrization (pureTensor (H := H) h) =
      (n.factorial : ℝ)⁻¹ • ∑ p : Equiv.Perm (Fin n), pureTensor (h ∘ p) := by
  classical
  let A : HilbertTensorPower (H := H) n :=
    (n.factorial : ℝ)⁻¹ • ∑ p : Equiv.Perm (Fin n), pureTensor (h ∘ p)
  have hfac : (n.factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero n)
  have hA_sym : IsSymmetricTensor A := by
    intro q k
    obtain ⟨U, hU⟩ := TensorPermutations.exists_perm (H := H) q
    have hUA : U A = A := by
      dsimp only [A]
      rw [map_smul, map_sum]
      congr 1
      calc
        ∑ p : Equiv.Perm (Fin n), U (pureTensor (h ∘ p)) =
            ∑ p : Equiv.Perm (Fin n), pureTensor (h ∘ (p * q)) := by
          refine Finset.sum_congr rfl ?_
          intro p _
          rw [hU]
          rfl
        _ = ∑ p : Equiv.Perm (Fin n), pureTensor (h ∘ p) :=
          Equiv.sum_comp (Equiv.mulRight q)
            (fun p : Equiv.Perm (Fin n) => pureTensor (h ∘ p))
    calc
      inner ℝ A (pureTensor k) = inner ℝ (U A) (U (pureTensor k)) :=
        (U.inner_map_map A (pureTensor k)).symm
      _ = inner ℝ A (pureTensor (k ∘ q)) := by
        rw [hUA, hU]
  have hAK : A ∈ (symmetricTensorClosedSubmodule (H := H) n).toSubmodule :=
    (mem_symmetricTensorClosedSubmodule_iff A).mpr hA_sym
  change (symmetricTensorClosedSubmodule (H := H) n).toSubmodule.starProjection
    (pureTensor h) = A
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hAK ?_
  intro w hw
  have hw_sym : IsSymmetricTensor w := (mem_symmetricTensorClosedSubmodule_iff w).mp hw
  have hinner : inner ℝ A w = inner ℝ (pureTensor h) w := by
    dsimp only [A]
    rw [real_inner_smul_left]
    simp only [sum_inner]
    have hterm : ∀ p : Equiv.Perm (Fin n),
        inner ℝ (pureTensor (h ∘ p)) w = inner ℝ (pureTensor h) w := by
      intro p
      calc
        inner ℝ (pureTensor (h ∘ p)) w = inner ℝ w (pureTensor (h ∘ p)) :=
          real_inner_comm w (pureTensor (h ∘ p))
        _ = inner ℝ w (pureTensor h) := (hw_sym p h).symm
        _ = inner ℝ (pureTensor h) w := real_inner_comm (pureTensor h) w
    rw [Finset.sum_congr rfl (fun p _ => hterm p)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  rw [inner_sub_left, hinner, sub_self]

/-- Symmetrization of a pure tensor is its average over all permutations, in every order. -/
theorem symmetrization_pureTensor {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (h : Fin n → H) :
    symmetrization (pureTensor (H := H) h) =
      (n.factorial : ℝ)⁻¹ • ∑ p : Equiv.Perm (Fin n), pureTensor (h ∘ p) :=
  symmetrization_pureTensor_aux h

/-- Check of `symmetrization`: in order two it averages the two coordinate orders. -/
theorem inner_symmetrization_two {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : HilbertTensorPower (H := H) 2) (h : Fin 2 → H) :
    inner ℝ (symmetrization f) (pureTensor h) =
      (inner ℝ f (pureTensor h) + inner ℝ f (pureTensor (h ∘ Equiv.swap 0 1))) / 2 := by
  have hproj : inner ℝ (symmetrization f) (pureTensor h) =
      inner ℝ f (symmetrization (pureTensor h)) :=
    Submodule.inner_starProjection_left_eq_right _ f (pureTensor h)
  rw [hproj, symmetrization_pureTensor h]
  simp only [real_inner_smul_right, inner_sum]
  have hsum : (∑ p : Equiv.Perm (Fin 2), inner ℝ f (pureTensor (h ∘ p))) =
      inner ℝ f (pureTensor h) + inner ℝ f (pureTensor (h ∘ Equiv.swap 0 1)) := by
    rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide]
    rw [Finset.sum_pair]
    · rfl
    · decide
  rw [hsum]
  ring

end Kallenberg.Internal.WienerChaos
