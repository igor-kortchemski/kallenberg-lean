/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickIntegrals
public import Kallenberg.WienerChaos.GaussianProcessCompleteness

/-! # Auxiliary results: Order orthogonality and the factorial isometry

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.ChaosExpansion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology unitInterval

universe u v w

namespace Kallenberg.Internal.WienerChaos

open InnerProductSpace

variable {Ω : Type w} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)

/-- The pairing of two pure Wick integrals of different orders vanishes. -/
private theorem orthogonal_pure {m n : ℕ} (hmn : m ≠ n)
    (a : Fin m → H) (b : Fin n → H) :
    inner ℝ (hζ.multipleWienerItoIntegral m (pureTensor a))
      (hζ.multipleWienerItoIntegral n (pureTensor b)) = 0 := by
  rw [L2.inner_def]
  refine (integral_congr_ae ?_).trans (WickMoments.integral_mul_eq_zero_of_order_ne hζ a b hmn)
  filter_upwards [hζ.multipleWienerItoIntegral_pureTensor_wickProduct m a,
    hζ.multipleWienerItoIntegral_pureTensor_wickProduct n b] with ω haω hbω
  rw [Real.inner_apply, haω, hbω]

/-- Orthogonality against a fixed pure tensor, extended to the completed tensor power. -/
private theorem orthogonal_right {m n : ℕ} (hmn : m ≠ n) (a : Fin m → H)
    (g : HilbertTensorPower H n) :
    inner ℝ (hζ.multipleWienerItoIntegral m (pureTensor a))
      (hζ.multipleWienerItoIntegral n g) = 0 := by
  refine PureSpan.induction (C := fun g ↦
    inner ℝ (hζ.multipleWienerItoIntegral m (pureTensor a))
      (hζ.multipleWienerItoIntegral n g) = 0) ?_ ?_ ?_ ?_ ?_ g
  · exact isClosed_eq
      (Continuous.inner continuous_const (hζ.multipleWienerItoIntegral n).continuous)
      continuous_const
  · intro b
    exact orthogonal_pure hζ hmn a b
  · simp
  · intro x y hx hy
    rw [map_add, inner_add_right, hx, hy, add_zero]
  · intro c x hx
    rw [map_smul, real_inner_smul_right, hx, mul_zero]

/-- Orthogonality against a fixed tensor, extended to the completed tensor power on the left. -/
private theorem orthogonal_left {m n : ℕ} (hmn : m ≠ n)
    (f : HilbertTensorPower H m) (g : HilbertTensorPower H n) :
    inner ℝ (hζ.multipleWienerItoIntegral m f)
      (hζ.multipleWienerItoIntegral n g) = 0 := by
  refine PureSpan.induction (C := fun f ↦
    inner ℝ (hζ.multipleWienerItoIntegral m f)
      (hζ.multipleWienerItoIntegral n g) = 0) ?_ ?_ ?_ ?_ ?_ f
  · exact isClosed_eq
      (Continuous.inner (hζ.multipleWienerItoIntegral m).continuous continuous_const)
      continuous_const
  · intro a
    exact orthogonal_right hζ hmn a g
  · simp
  · intro x y hx hy
    rw [map_add, inner_add_left, hx, hy, add_zero]
  · intro c x hx
    rw [map_smul, real_inner_smul_left, hx, mul_zero]

/-- [kallenberg2021], Lemma 14.22: canonical integrals of different orders are orthogonal. -/
theorem multipleWienerItoIntegral_orthogonal {m n : ℕ}
    (f : HilbertTensorPower H m) (g : HilbertTensorPower H n) (hmn : m ≠ n) :
    inner ℝ (hζ.multipleWienerItoIntegral m f) (hζ.multipleWienerItoIntegral n g) = 0 :=
  orthogonal_left hζ hmn f g

/-- [kallenberg2021], Lemma 14.22: the squared norm at order `n` is `n!` times the squared norm of
the symmetrized kernel. -/
theorem multipleWienerItoIntegral_norm_sq (n : ℕ) (f : HilbertTensorPower H n) :
    ‖hζ.multipleWienerItoIntegral n f‖ ^ 2 = n.factorial * ‖symmetrization f‖ ^ 2 :=
  WickExtension.norm_sq_of_spec hζ n (hζ.multipleWienerItoIntegral n)
    (fun h ↦ hζ.multipleWienerItoIntegral_pureTensor_wickProduct n h) f

/-- [kallenberg2021], Lemma 14.22: the squared norm is at most `n!` times the squared kernel norm.
-/
theorem multipleWienerItoIntegral_norm_sq_le (n : ℕ) (f : HilbertTensorPower H n) :
    ‖hζ.multipleWienerItoIntegral n f‖ ^ 2 ≤ n.factorial * ‖f‖ ^ 2 := by
  have hle : ‖symmetrization f‖ ≤ ‖f‖ :=
    (symmetricTensorClosedSubmodule (H := H) n).toSubmodule.norm_starProjection_apply_le f
  calc
    ‖hζ.multipleWienerItoIntegral n f‖ ^ 2 = n.factorial * ‖symmetrization f‖ ^ 2 :=
      multipleWienerItoIntegral_norm_sq hζ n f
    _ ≤ n.factorial * ‖f‖ ^ 2 := by
      gcongr

/-- Symmetrization does not change the canonical multiple Wiener--Itô integral. -/
theorem WienerIsometry.symm (n : ℕ) (f : HilbertTensorPower H n) :
    hζ.multipleWienerItoIntegral n (symmetrization f) =
      hζ.multipleWienerItoIntegral n f := by
  have hsym : IsSymmetricTensor (symmetrization f) := isSymmetricTensor_symmetrization f
  have hidem : symmetrization (symmetrization f) = symmetrization f :=
    symmetrization_idempotent hsym
  have hsub : symmetrization (symmetrization f - f) = 0 := by
    rw [map_sub, hidem, sub_self]
  have hnorm := multipleWienerItoIntegral_norm_sq hζ n (symmetrization f - f)
  rw [hsub, norm_zero, zero_pow two_ne_zero, mul_zero] at hnorm
  have hzero : hζ.multipleWienerItoIntegral n (symmetrization f - f) = 0 := by
    have hnorm' : ‖hζ.multipleWienerItoIntegral n (symmetrization f - f)‖ = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp hnorm
    exact norm_eq_zero.mp hnorm'
  rw [map_sub] at hzero
  exact sub_eq_zero.mp hzero

/-- Reindexing a pure tensor by a permutation does not change its canonical multiple integral. -/
theorem WienerIsometry.perm {n : ℕ} (h : Fin n → H) (p : Equiv.Perm (Fin n)) :
    hζ.multipleWienerItoIntegral n (pureTensor (h ∘ p)) =
      hζ.multipleWienerItoIntegral n (pureTensor h) := by
  rw [← WienerIsometry.symm hζ n (pureTensor (h ∘ p)),
    ← WienerIsometry.symm hζ n (pureTensor h)]
  have hsum : (∑ q : Equiv.Perm (Fin n), pureTensor ((h ∘ p) ∘ q)) =
      ∑ q : Equiv.Perm (Fin n), pureTensor (h ∘ q) :=
    Equiv.sum_comp (Equiv.mulLeft p)
      (fun r : Equiv.Perm (Fin n) ↦ pureTensor (h ∘ r))
  rw [symmetrization_pureTensor (h ∘ p), symmetrization_pureTensor h, hsum]

end Kallenberg.Internal.WienerChaos
