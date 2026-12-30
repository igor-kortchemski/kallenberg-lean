/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.HilbertTensorPower

/-! # Auxiliary results: Evaluation on the lifted scalar line

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.TensorPowers`. -/

@[expose] public section

open InnerProductSpace

universe u

namespace Kallenberg.Internal.WienerChaos

/-- The scalar identification of the order-zero tensor power, normalized by the empty pure tensor.
-/
theorem exists_hilbertTensorPower_zero_linearIsometryEquiv
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ∃ e : HilbertTensorPower (H := H) 0 ≃ₗᵢ[ℝ] ℝ,
      ∀ c : ℝ, e (c • pureTensor (Fin.elim0 : Fin 0 → H)) = c := by
  change ∃ e : EuclideanSpace ℝ (ULift.{u} Unit) ≃ₗᵢ[ℝ] ℝ,
    ∀ c : ℝ, e (c • EuclideanSpace.single (ULift.up () : ULift.{u} Unit) (1 : ℝ)) = c
  let b : OrthonormalBasis (ULift.{u} Unit) ℝ ℝ :=
    OrthonormalBasis.singleton (ULift.{u} Unit) ℝ
  refine ⟨b.repr.symm, fun c => ?_⟩
  apply b.repr.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext i
  change (c • EuclideanSpace.single (ULift.up () : ULift.{u} Unit) (1 : ℝ)).ofLp i =
    ((OrthonormalBasis.singleton (ULift.{u} Unit) ℝ).repr c).ofLp i
  simp

end Kallenberg.Internal.WienerChaos
