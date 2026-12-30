/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Exchangeability.RotationMatrixAction
public import Kallenberg.Internal.LevyProcesses.EuclideanLine
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # Coordinates, matrices and linear forms in Euclidean spaces

Elementary facts used for the processes in `ℝᵈ` with a random matrix as diffusion coefficient: the
coordinates of a vector, the action of a matrix in coordinates and its adjoint, the linear forms on
a finite power of a Euclidean space, and the identification of `ℝ` with the one-dimensional
Euclidean space by the continuous linear map `realToEuclidean`. -/

@[expose] public section

open Kallenberg.Internal.LevyProcesses

namespace Kallenberg.Internal.Exchangeability

/-! ### Coordinates and matrices -/

section Coordinates

variable {d : ℕ}

/-- The coordinates of a vector are measurable functions. -/
theorem measurable_euclideanSpace_apply (i : Fin d) : Measurable fun v : EuclideanSpace ℝ (Fin d) ↦ v i :=
  (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))

/-- The transpose of a real matrix is its adjoint. -/
theorem inner_toEuclideanLin_eq_inner_transpose (M : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x (Matrix.toEuclideanLin M y) = inner ℝ (Matrix.toEuclideanLin M.transpose x) y := by
  rw [inner_toEuclideanLin_left, Matrix.transpose_transpose]

/-- The quadratic form of a matrix, in coordinates. -/
theorem inner_toEuclideanLin_self_eq_sum (M : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x (Matrix.toEuclideanLin M x) = ∑ i, ∑ l, x i * M i l * x l := by
  rw [PiLp.inner_apply]
  simp only [toEuclideanLin_apply_eq_sum, RCLike.inner_apply, starRingEnd_apply, star_trivial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Every continuous linear form on a finite power of a Euclidean space is given by vectors. -/
theorem exists_forall_eq_sum_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (L : StrongDual ℝ (Fin n → E)) : ∃ x : Fin n → E, ∀ v, L v = ∑ i, inner ℝ (x i) (v i) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ⟨fun i ↦ (InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ E) i)), fun v ↦ ?_⟩
  simp only [InnerProductSpace.toDual_symm_apply]
  exact (ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin n ↦ E) L v).symm

end Coordinates

/-! ### The identification of `ℝ` with the one-dimensional Euclidean space -/

section Line

/-- A matrix of order `1` acts on a number as the multiplication by its entry. -/
theorem toEuclideanLin_realToEuclidean (M : Matrix (Fin 1) (Fin 1) ℝ) (x : ℝ) :
    Matrix.toEuclideanLin M (realToEuclidean x) = realToEuclidean (M 0 0 * x) := by
  ext i
  rw [Subsingleton.elim i 0, toEuclideanLin_apply_eq_sum]
  simp [realToEuclidean_apply]

/-- A linear combination of images of numbers is the image of the linear combination. -/
theorem sum_smul_realToEuclidean {κ : Type*} [Fintype κ] (p u : κ → ℝ) :
    ∑ k, p k • realToEuclidean (u k) = realToEuclidean (∑ k, p k * u k) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_eq_mul, map_smul]

end Line

end Kallenberg.Internal.Exchangeability
