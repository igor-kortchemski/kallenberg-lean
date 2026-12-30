/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickIntegrals
public import Kallenberg.WienerChaos.GaussianProcessCompleteness
public import Kallenberg.Internal.WienerChaos.ClosedChaos
public import Kallenberg.Internal.WienerChaos.FiniteChaos

/-! # Auxiliary results: Orthogonal increment of polynomial spaces

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.ChaosExpansion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology unitInterval

universe u v w

namespace Kallenberg.Internal.WienerChaos

open InnerProductSpace

/-- In a real Hilbert space, a closed subspace `B` orthogonal to `A` is the orthogonal complement of
`A` inside the closed supremum of `A` and `B`. -/
private theorem sup_inf_orthogonal_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A B : ClosedSubmodule ℝ E} (hBA : B ≤ Aᗮ) : (A ⊔ B) ⊓ Aᗮ = B := by
  refine le_antisymm ?_ (le_inf le_sup_right hBA)
  rintro x ⟨hxAB, hxA⟩
  have : CompleteSpace B.toSubmodule := B.isClosed.completeSpace_coe
  have hproj : B.toSubmodule.starProjection x ∈ B :=
    Submodule.starProjection_apply_mem B.toSubmodule x
  have hrB : x - B.toSubmodule.starProjection x ∈ Bᗮ :=
    Submodule.sub_starProjection_mem_orthogonal x
  have hrA : x - B.toSubmodule.starProjection x ∈ Aᗮ :=
    Aᗮ.toSubmodule.sub_mem hxA (hBA hproj)
  have hrAB : x - B.toSubmodule.starProjection x ∈ A ⊔ B :=
    (A ⊔ B).toSubmodule.sub_mem hxAB ((le_sup_right : B ≤ A ⊔ B) hproj)
  have hrAB' : x - B.toSubmodule.starProjection x ∈ (A ⊔ B)ᗮ := by
    rw [← ClosedSubmodule.inf_orthogonal]
    exact ⟨hrA, hrB⟩
  have hr : x - B.toSubmodule.starProjection x = 0 :=
    inner_self_eq_zero.mp (hrAB' _ hrAB)
  rw [sub_eq_zero.mp hr]
  exact hproj

variable {Ω : Type w} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)

/-- The polynomial chaos of degree at most `n + 1` is the closed supremum of the polynomial chaos of
degree at most `n` and the homogeneous chaos of order `n + 1`. -/
theorem ChaosIncrement.isonormalPolynomialChaos_succ (n : ℕ) :
    isonormalPolynomialChaos ζ P (n + 1) =
      isonormalPolynomialChaos ζ P n ⊔ isonormalHomogeneousChaos hζ (n + 1) := by
  rw [isonormalPolynomialChaos_eq_iSup hζ (n + 1), isonormalPolynomialChaos_eq_iSup hζ n]
  apply le_antisymm
  · refine iSup_le ((Fin.forall_iff_succAbove (Fin.last (n + 1))).mpr ⟨le_sup_right, fun k ↦ ?_⟩)
    rw [Fin.succAbove_last]
    exact le_sup_of_le_left
      (le_iSup (fun k : Fin (n + 1) ↦ isonormalHomogeneousChaos hζ (k : ℕ)) k)
  · refine sup_le (iSup_le fun k ↦ ?_) ?_
    · exact le_iSup (fun k : Fin (n + 1 + 1) ↦ isonormalHomogeneousChaos hζ (k : ℕ)) k.castSucc
    · exact le_iSup (fun k : Fin (n + 1 + 1) ↦ isonormalHomogeneousChaos hζ (k : ℕ))
        (Fin.last (n + 1))

/-- The homogeneous chaos of an order `k > n` is orthogonal to the polynomial chaos of degree at
most `n`. -/
theorem ChaosIncrement.isonormalHomogeneousChaos_le_orthogonal {n k : ℕ} (hnk : n < k) :
    isonormalHomogeneousChaos hζ k ≤ (isonormalPolynomialChaos ζ P n)ᗮ := by
  rw [isonormalPolynomialChaos_eq_iSup hζ n, ← ClosedSubmodule.iInf_orthogonal]
  refine le_iInf fun j X hX Y hY ↦ ?_
  exact ClosedChaos.orthogonal hζ (by omega) hY hX

/-- [kallenberg2021], Theorem 14.26: the positive-order homogeneous chaos is the orthogonal
increment between consecutive polynomial chaoses. -/
theorem isonormalHomogeneousChaos_succ (n : ℕ) :
    isonormalHomogeneousChaos hζ (n + 1) =
      isonormalPolynomialChaos ζ P (n + 1) ⊓ (isonormalPolynomialChaos ζ P n)ᗮ := by
  have : CompleteSpace (IsonormalL2 ζ P) := completeSpace_isonormalL2 ζ P
  rw [ChaosIncrement.isonormalPolynomialChaos_succ hζ n]
  exact (sup_inf_orthogonal_eq
    (ChaosIncrement.isonormalHomogeneousChaos_le_orthogonal hζ n.lt_succ_self)).symm

end Kallenberg.Internal.WienerChaos
