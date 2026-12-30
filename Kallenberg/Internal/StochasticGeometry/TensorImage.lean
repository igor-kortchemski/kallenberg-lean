/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Tensor transport and components

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.TangentProjections`. -/

@[expose] public section

open Manifold

namespace Kallenberg.Internal.StochasticGeometry

/-- Check of `mapTensor`: `⟨L^{⊗2} c, b⟩ = ⟨c, b(L ·, L ·)⟩`. -/
theorem mapTensor_apply {V W : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    (L : V →L[ℝ] W) (c : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] ℝ) (b : W →L[ℝ] W →L[ℝ] ℝ) (b' : V →L[ℝ] V →L[ℝ] ℝ) (hb' : ∀ u v, b' u v = b (L u) (L v)) :
    mapTensor L c b = c b' := by
  refine congrArg c ?_
  ext u v
  exact (hb' u v).symm

/-- The image of a basis vector under a linear map with the matrix `P` is the corresponding column
of `P`. -/
private theorem apply_single_eq_sum {n k : ℕ} {L : (Fin n → ℝ) →L[ℝ] Fin k → ℝ} {P : Matrix (Fin k) (Fin n) ℝ} (hL : ∀ v, L v = P.mulVec v)
    (i : Fin n) : L (Pi.single i 1) = ∑ a, P a i • (Pi.single a 1 : Fin k → ℝ) := by
  rw [hL, Matrix.mulVec_single_one]
  ext l
  simp [Finset.sum_apply, Pi.single_apply]

/-- Check of `mapTensor` in coordinates: if `c` has the matrix `C`, and `L` the matrix `P`, then
`L^{⊗2} c` has the matrix `P C P'`. -/
theorem mapTensor_apply_eq_sum {n k : ℕ} {L : (Fin n → ℝ) →L[ℝ] Fin k → ℝ} {P : Matrix (Fin k) (Fin n) ℝ} (hL : ∀ v, L v = P.mulVec v)
    {c : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hc : ∀ b, c b = ∑ i, ∑ j, C i j * b (Pi.single i 1) (Pi.single j 1)) (b : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ) :
    mapTensor L c b = ∑ i, ∑ j, (P * C * P.transpose) i j * b (Pi.single i 1) (Pi.single j 1) := by
  have key (i j : Fin n) : b (L (Pi.single i 1)) (L (Pi.single j 1)) =
      ∑ a, ∑ d, P a i * (P d j * b (Pi.single a 1) (Pi.single d 1)) := by
    simp only [apply_single_eq_sum hL, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
  calc mapTensor L c b = ∑ i, ∑ j, C i j * b (L (Pi.single i 1)) (L (Pi.single j 1)) := hc _
    _ = ∑ i, ∑ j, ∑ a, ∑ d, C i j * (P a i * (P d j * b (Pi.single a 1) (Pi.single d 1))) := by
      simp only [key, Finset.mul_sum]
    _ = ∑ a, ∑ d, ∑ j, ∑ i, C i j * (P a i * (P d j * b (Pi.single a 1) (Pi.single d 1))) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin k)))]
    _ = ∑ a, ∑ d, (P * C * P.transpose) a d * b (Pi.single a 1) (Pi.single d 1) := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

end Kallenberg.Internal.StochasticGeometry
