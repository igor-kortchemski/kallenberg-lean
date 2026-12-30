/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsProcess
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable

/-! # The action of random matrices on Euclidean vectors

Coordinates, inner products and measurability for the action `Matrix.toEuclideanLin` of the real
`d × d` matrices on `ℝᵈ`, and a measurable positive semidefinite square root. -/

@[expose] public section

open MeasureTheory
open scoped Matrix RealInnerProductSpace

namespace Kallenberg.Internal.Exchangeability

variable {d : ℕ}

/-! ### Coordinates and inner products -/

/-- The coordinates of the image of a vector under a matrix. -/
theorem toEuclideanLin_apply_eq_sum (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    Matrix.toEuclideanLin A x k = ∑ j, A k j * x j := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp [Matrix.mulVec, dotProduct]

/-- The inner product of `ℝᵈ` in coordinates, with the factors in the order of the arguments. -/
theorem real_inner_eq_sum_coord (x y : EuclideanSpace ℝ (Fin d)) : ⟪x, y⟫ = ∑ k, x k * y k := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.inner_apply, mul_comm]

/-- The transposed matrix is the adjoint, for the inner product of `ℝᵈ`. -/
theorem inner_toEuclideanLin_left (A : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.toEuclideanLin A x, y⟫ = ⟪x, Matrix.toEuclideanLin Aᵀ y⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- The inner product of two images under `Aᵀ` is given by the matrix `A Aᵀ`. -/
theorem inner_toEuclideanLin_transpose_transpose (A : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.toEuclideanLin Aᵀ x, Matrix.toEuclideanLin Aᵀ y⟫ = ⟪x, Matrix.toEuclideanLin (A * Aᵀ) y⟫ := by
  rw [inner_toEuclideanLin_left, Matrix.transpose_transpose]
  congr 1
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rfl

/-! ### Measurability -/

/-- The map `(M, z) ↦ M z` is measurable. -/
theorem measurable_toEuclideanLin_uncurry :
    Measurable fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦ Matrix.toEuclideanLin p.1 p.2 := by
  have h : (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦ Matrix.toEuclideanLin p.1 p.2) =
      fun p ↦ WithLp.toLp 2 fun k ↦ ∑ j, p.1 k j * p.2 j := by
    funext p
    rw [Matrix.toLpLin_apply]
    rfl
  rw [h]
  refine (WithLp.measurable_toLp (p := 2) (X := Fin d → ℝ)).comp (measurable_pi_iff.2 fun k ↦ ?_)
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  exact ((Matrix.measurable_apply (i := k) (j := j)).comp measurable_fst).mul
    ((measurable_pi_apply j).comp ((WithLp.measurable_ofLp (p := 2) (X := Fin d → ℝ)).comp measurable_snd))

section Random

variable {Ω : Type*} {m : MeasurableSpace Ω} {M : Ω → Matrix (Fin d) (Fin d) ℝ} {z : Ω → EuclideanSpace ℝ (Fin d)}

/-- The image of a measurable random vector under a measurable random matrix is measurable. -/
theorem measurable_toEuclideanLin_comp (hM : Measurable M) (hz : Measurable z) :
    Measurable fun ω ↦ Matrix.toEuclideanLin (M ω) (z ω) :=
  Measurable.comp (g := fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦ Matrix.toEuclideanLin p.1 p.2)
    (f := fun ω ↦ (M ω, z ω)) measurable_toEuclideanLin_uncurry (hM.prodMk hz)

/-- The image of an almost everywhere measurable random vector under an almost everywhere measurable
random matrix is almost everywhere measurable. -/
theorem aemeasurable_toEuclideanLin_comp {P : Measure Ω} (hM : AEMeasurable M P) (hz : AEMeasurable z P) :
    AEMeasurable (fun ω ↦ Matrix.toEuclideanLin (M ω) (z ω)) P :=
  Measurable.comp_aemeasurable (g := fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦ Matrix.toEuclideanLin p.1 p.2)
    (f := fun ω ↦ (M ω, z ω)) measurable_toEuclideanLin_uncurry (hM.prodMk hz)

/-- For a measurable random matrix `σ`, the matrix `σ σᵀ` is measurable. -/
theorem measurable_mul_transpose (hM : Measurable M) : Measurable fun ω ↦ M ω * (M ω)ᵀ := by
  refine Matrix.measurable_iff.2 fun k l ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.measurable_sum _ fun j _ ↦ hM.eval_matrix.mul hM.eval_matrix

end Random

/-- The map `(M, z) ↦ (M z_i)_i` is measurable. -/
theorem measurable_toEuclideanLin_pi (ι : Type*) :
    Measurable fun (p : Matrix (Fin d) (Fin d) ℝ × (ι → EuclideanSpace ℝ (Fin d))) i ↦ Matrix.toEuclideanLin p.1 (p.2 i) :=
  measurable_pi_iff.2 fun i ↦ measurable_toEuclideanLin_comp
    (M := fun p : Matrix (Fin d) (Fin d) ℝ × (ι → EuclideanSpace ℝ (Fin d)) ↦ p.1) (z := fun p ↦ p.2 i)
    measurable_fst ((measurable_pi_apply i).comp measurable_snd)

/-! ### The positive semidefinite square root -/

section SquareRoot

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- The positive semidefinite square root of a real matrix, defined by the continuous functional
calculus (and equal to `0` outside the positive semidefinite cone). -/
noncomputable def posSemidefSqrt (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  CFC.sqrt A

/-- The positive semidefinite square root is measurable. -/
theorem measurable_posSemidefSqrt (d : ℕ) : Measurable (posSemidefSqrt d) :=
  CFC.measurable_sqrt

/-- On a positive semidefinite matrix, the square root satisfies `s A * (s A)ᵀ = A`. -/
theorem posSemidefSqrt_mul_transpose {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) :
    posSemidefSqrt d A * (posSemidefSqrt d A)ᵀ = A := by
  have hsym : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    have hstar : star (CFC.sqrt A) = CFC.sqrt A := (CFC.sqrt_nonneg A).star_eq
    rw [Matrix.star_eq_conjTranspose] at hstar
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hstar
  change CFC.sqrt A * (CFC.sqrt A)ᵀ = A
  rw [hsym]
  exact CFC.sqrt_mul_sqrt_self A hA.nonneg

end SquareRoot

end Kallenberg.Internal.Exchangeability
