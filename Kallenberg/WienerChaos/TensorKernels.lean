/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.WienerChaos.BoxTests
public import Kallenberg.Internal.WienerChaos.GramLift
public import Kallenberg.Internal.WienerChaos.ProductKernels
public import Kallenberg.Internal.WienerChaos.PureSpan
public import Kallenberg.Internal.WienerChaos.SymmetricSpace
public import Kallenberg.Internal.WienerChaos.TensorPermutations
public import Kallenberg.WienerChaos.TensorPowers

/-! # Symmetric tensors and products of kernels

[kallenberg2021], 14.21 to 14.24. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal TensorProduct

universe u v w

namespace InnerProductSpace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Check of `pureTensor`: adding a last factor agrees with `tensorRight`. -/
theorem pureTensor_snoc {n : ℕ} (h : Fin n → H) (g : H) :
    pureTensor (Fin.snoc h g) = tensorRight n g (pureTensor h) := by
  exact Kallenberg.Internal.WienerChaos.pureTensor_snoc h g

/-- Check of `tensorContract`: on a pure tensor it contracts the last factor against `g`. -/
theorem tensorContract_pureTensor {n : ℕ} (h : Fin n → H) (g k : H) :
    tensorContract n g (pureTensor (Fin.snoc h k)) = inner ℝ k g • pureTensor h := by
  exact Kallenberg.Internal.WienerChaos.tensorContract_pureTensor h g k

/-- Check of `symmetricTensorClosedSubmodule`: membership is exactly the pairing characterization.
-/
theorem mem_symmetricTensorClosedSubmodule_iff {n : ℕ} (f : HilbertTensorPower (H := H) n) :
    f ∈ symmetricTensorClosedSubmodule n ↔ IsSymmetricTensor f := by
  exact Kallenberg.Internal.WienerChaos.mem_symmetricTensorClosedSubmodule_iff f

/-- Check of `symmetrization`: its values are symmetric. -/
theorem isSymmetricTensor_symmetrization {n : ℕ} (f : HilbertTensorPower (H := H) n) :
    IsSymmetricTensor (symmetrization f) := by
  exact Kallenberg.Internal.WienerChaos.isSymmetricTensor_symmetrization f

/-- Check of `symmetrization`: it fixes symmetric tensors. -/
theorem symmetrization_idempotent {n : ℕ} {f : HilbertTensorPower (H := H) n}
    (hf : IsSymmetricTensor f) : symmetrization f = f := by
  exact Kallenberg.Internal.WienerChaos.symmetrization_idempotent hf

/-- Symmetrization of a pure tensor is its average over all permutations, in every order. -/
theorem symmetrization_pureTensor {n : ℕ} (h : Fin n → H) :
    symmetrization (pureTensor h) =
      (n.factorial : ℝ)⁻¹ • ∑ p : Equiv.Perm (Fin n), pureTensor (h ∘ p) := by
  exact Kallenberg.Internal.WienerChaos.symmetrization_pureTensor h

/-- Check of `symmetrization`: in order two it averages the two coordinate orders. -/
theorem inner_symmetrization_two (f : HilbertTensorPower (H := H) 2) (h : Fin 2 → H) :
    inner ℝ (symmetrization f) (pureTensor h) =
      (inner ℝ f (pureTensor h) + inner ℝ f (pureTensor (h ∘ Equiv.swap 0 1))) / 2 := by
  exact Kallenberg.Internal.WienerChaos.inner_symmetrization_two f h

section LpTensorBridge

variable {S : Type u} [MeasurableSpace S] {μ : Measure S} [SigmaFinite μ]

/-- For `H = L²(μ)`, the `n`-fold Hilbert tensor power is `L²` for the product measure on
`Fin n → S`, and pure tensors become pointwise products. -/
theorem exists_hilbertTensorPower_linearIsometryEquiv_lp (n : ℕ) :
    ∃ e : HilbertTensorPower (H := Lp ℝ 2 μ) n ≃ₗᵢ[ℝ]
        Lp ℝ 2 (Measure.pi (fun _ : Fin n ↦ μ)),
      ∀ h : Fin n → Lp ℝ 2 μ,
        e (pureTensor h) =ᵐ[Measure.pi (fun _ : Fin n ↦ μ)] fun x ↦ ∏ i, h i (x i) := by
  exact Kallenberg.Internal.WienerChaos.exists_hilbertTensorPower_linearIsometryEquiv_lp n

/-- The canonical product-kernel identification of a Hilbert tensor power of `L²(μ)`. -/
noncomputable def hilbertTensorPowerLinearIsometryEquivLp (n : ℕ) :
    HilbertTensorPower (H := Lp ℝ 2 μ) n ≃ₗᵢ[ℝ] Lp ℝ 2 (Measure.pi (fun _ : Fin n ↦ μ)) :=
  (exists_hilbertTensorPower_linearIsometryEquiv_lp (μ := μ) n).choose

/-- Under the product-kernel identification, pure tensors become pointwise products. -/
theorem hilbertTensorPowerLinearIsometryEquivLp_pureTensor (n : ℕ) (h : Fin n → Lp ℝ 2 μ) :
    hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n (pureTensor h) =ᵐ[
      Measure.pi (fun _ : Fin n ↦ μ)] fun x ↦ ∏ i, h i (x i) :=
  (exists_hilbertTensorPower_linearIsometryEquiv_lp (μ := μ) n).choose_spec h

end LpTensorBridge

end InnerProductSpace
