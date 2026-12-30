/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.TensorPowers
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule

/-! # Auxiliary results: Pairing kernels and orthogonal projection

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.TensorKernels`. -/

@[expose] public section

open InnerProductSpace

universe u

namespace Kallenberg.Internal.WienerChaos

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Check of `symmetricTensorClosedSubmodule`: membership is exactly the pairing characterization.
-/
theorem mem_symmetricTensorClosedSubmodule_iff {n : ℕ} (f : HilbertTensorPower (H := H) n) :
    f ∈ symmetricTensorClosedSubmodule n ↔ IsSymmetricTensor f := by
  simp only [symmetricTensorClosedSubmodule, permutationPairing, ClosedSubmodule.mem_iInf,
    ClosedSubmodule.mem_comap, ClosedSubmodule.mem_bot]
  refine forall_congr' fun p ↦ forall_congr' fun h ↦ ?_
  rw [sub_apply, innerSLFlip_apply_apply, innerSLFlip_apply_apply, sub_eq_zero]

/-- Check of `symmetrization`: its values are symmetric. -/
theorem isSymmetricTensor_symmetrization {n : ℕ} (f : HilbertTensorPower (H := H) n) :
    IsSymmetricTensor (symmetrization f) := by
  rw [← mem_symmetricTensorClosedSubmodule_iff]
  exact Submodule.starProjection_apply_mem _ f

/-- Check of `symmetrization`: it fixes symmetric tensors. -/
theorem symmetrization_idempotent {n : ℕ} {f : HilbertTensorPower (H := H) n}
    (hf : IsSymmetricTensor f) : symmetrization f = f := by
  rw [← mem_symmetricTensorClosedSubmodule_iff] at hf
  exact Submodule.starProjection_eq_self_iff.mpr hf

end Kallenberg.Internal.WienerChaos
