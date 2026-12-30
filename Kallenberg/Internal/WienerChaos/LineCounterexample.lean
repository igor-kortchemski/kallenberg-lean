/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickIntegrals
public import Kallenberg.WienerChaos.GaussianProcessCompleteness
public import Kallenberg.Internal.WienerChaos.IntegralOrders
public import Kallenberg.Internal.WienerChaos.PureSpan
public import Kallenberg.Internal.WienerChaos.WienerIsometry

/-! # Auxiliary results: Failure of orthogonal uniqueness on the line

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.ChaosExpansion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology unitInterval

universe w

namespace Kallenberg.Internal.WienerChaos

open InnerProductSpace

variable {Ω : Type w} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- A constant pure tensor is symmetric. -/
private theorem isSymmetricTensor_constantTensor (x : ℝ) (n : ℕ) :
    IsSymmetricTensor (constantTensor x n) := by
  intro p h
  unfold constantTensor
  rw [PureSpan.inner_pure, PureSpan.inner_pure]
  exact (Equiv.prod_comp p fun i ↦ inner ℝ x (h i)).symm

/-- On the line, the pure tensor of two orthogonal vectors vanishes. -/
private theorem pureTensor_eq_zero_of_orthogonal {h : Fin 2 → ℝ}
    (hh : Pairwise (fun i j ↦ inner ℝ (h i) (h j) = 0)) : pureTensor h = 0 := by
  have h01 : inner ℝ (h 0) (h 1) = 0 := hh Fin.zero_ne_one
  rw [Real.inner_apply] at h01
  rw [← inner_self_eq_zero (𝕜 := ℝ), PureSpan.inner_pure, Fin.prod_univ_two, Real.inner_apply,
    Real.inner_apply]
  linear_combination (h 0 * h 1) * h01

/-- The order-two canonical integral on the line has squared norm two at the unit square tensor. -/
private theorem norm_sq_integral_constantTensor {ζ : ℝ → Ω → ℝ} (hζ : IsIsonormal ζ P) :
    ‖hζ.multipleWienerItoIntegral 2 (constantTensor 1 2)‖ ^ 2 = 2 := by
  have hnorm : ‖(constantTensor 1 2 : HilbertTensorPower ℝ 2)‖ ^ 2 = 1 := by
    unfold constantTensor
    rw [← real_inner_self_eq_norm_sq, PureSpan.inner_pure]
    simp
  rw [multipleWienerItoIntegral_norm_sq hζ,
    symmetrization_idempotent (isSymmetricTensor_constantTensor 1 2), hnorm]
  norm_num

/-- [kallenberg2021], Theorem 14.21: without infinite dimension, the orthogonal-pure-tensor identity
does not determine the order-two integral. In dimension one two orthogonal vectors include a zero
vector, so the identity only asks for the value zero: a nonzero map with the displayed Hermite value
and the zero map both satisfy it. -/
theorem exists_extension_of_orthogonal_product_not_unique {ζ : ℝ → Ω → ℝ} (hζ : IsIsonormal ζ P) :
    ∃ 𝒥 : HilbertTensorPower ℝ 2 →L[ℝ] Lp ℝ 2 P, 𝒥 ≠ 0 ∧
      (𝒥 (constantTensor 1 2) =ᵐ[P] fun ω ↦ (ζ 1 ω) ^ 2 - 1) ∧
      (∀ h : Fin 2 → ℝ, Pairwise (fun i j ↦ inner ℝ (h i) (h j) = 0) →
        𝒥 (pureTensor h) =ᵐ[P] fun ω ↦ ∏ i, ζ (h i) ω) ∧
      (∀ h : Fin 2 → ℝ, Pairwise (fun i j ↦ inner ℝ (h i) (h j) = 0) →
        (0 : HilbertTensorPower ℝ 2 →L[ℝ] Lp ℝ 2 P) (pureTensor h) =ᵐ[P]
          fun ω ↦ ∏ i, ζ (h i) ω) := by
  refine ⟨hζ.multipleWienerItoIntegral 2, fun h0 ↦ ?_,
    multipleWienerItoIntegral_two_constantTensor hζ norm_one,
    fun h hh ↦ hζ.multipleWienerItoIntegral_pureTensor 2 h hh, fun h hh ↦ ?_⟩
  · have hnorm := norm_sq_integral_constantTensor hζ
    rw [h0, zero_apply, norm_zero] at hnorm
    norm_num at hnorm
  · have hprod := hζ.multipleWienerItoIntegral_pureTensor 2 h hh
    rw [pureTensor_eq_zero_of_orthogonal hh, map_zero] at hprod ⊢
    exact hprod

end Kallenberg.Internal.WienerChaos
