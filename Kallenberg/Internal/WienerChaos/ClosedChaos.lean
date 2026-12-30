/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickIntegrals
public import Kallenberg.WienerChaos.GaussianProcessCompleteness
public import Kallenberg.Internal.WienerChaos.WienerIsometry

/-! # Auxiliary results: Closed range on symmetric tensors

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.ChaosExpansion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology unitInterval

universe u v w

namespace Kallenberg.Internal.WienerChaos

open InnerProductSpace

variable {Ω : Type w} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)

/-- On symmetric tensors, the canonical integral does not decrease the norm. -/
private theorem norm_le_of_isSymmetricTensor (n : ℕ) {f : HilbertTensorPower H n}
    (hf : IsSymmetricTensor f) : ‖f‖ ≤ ‖hζ.multipleWienerItoIntegral n f‖ := by
  have hnorm := multipleWienerItoIntegral_norm_sq hζ n f
  rw [symmetrization_idempotent hf] at hnorm
  have hfact : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [hnorm]
  exact le_mul_of_one_le_left (sq_nonneg _) hfact

/-- The canonical integral restricted to symmetric tensors is antilipschitz with constant one. -/
private theorem antilipschitzWith_symmetric (n : ℕ) :
    AntilipschitzWith 1 (fun f : (symmetricTensorClosedSubmodule (H := H) n).toSubmodule ↦
      hζ.multipleWienerItoIntegral n (f : HilbertTensorPower H n)) := by
  refine AntilipschitzWith.of_le_mul_dist fun f g ↦ ?_
  have hsym : IsSymmetricTensor ((f : HilbertTensorPower H n) - (g : HilbertTensorPower H n)) :=
    (mem_symmetricTensorClosedSubmodule_iff _).mp
      ((symmetricTensorClosedSubmodule (H := H) n).toSubmodule.sub_mem f.2 g.2)
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_le_of_isSymmetricTensor hζ n hsym

/-- Symmetric tensors already give the full range of the canonical integral. -/
private theorem range_symmetric (n : ℕ) :
    Set.range (fun f : (symmetricTensorClosedSubmodule (H := H) n).toSubmodule ↦
      hζ.multipleWienerItoIntegral n (f : HilbertTensorPower H n)) =
      Set.range (hζ.multipleWienerItoIntegral n) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨f, rfl⟩
    exact ⟨f, rfl⟩
  · rintro _ ⟨f, rfl⟩
    exact ⟨⟨symmetrization f, (mem_symmetricTensorClosedSubmodule_iff _).mpr
      (isSymmetricTensor_symmetrization f)⟩, WienerIsometry.symm hζ n f⟩

/-- The range of the canonical integral of a given order is closed. -/
private theorem isClosed_range_integral (n : ℕ) :
    IsClosed (Set.range (hζ.multipleWienerItoIntegral n)) := by
  have : CompleteSpace (symmetricTensorClosedSubmodule (H := H) n).toSubmodule :=
    (symmetricTensorClosedSubmodule (H := H) n).isClosed.completeSpace_coe
  rw [← range_symmetric hζ n]
  exact (antilipschitzWith_symmetric hζ n).isClosed_range
    ((hζ.multipleWienerItoIntegral n).uniformContinuous.comp uniformContinuous_subtype_val)

/-- Check of `isonormalHomogeneousChaos`: its elements are exactly the canonical multiple integrals
of that order, not merely limits which fail to be integrals. -/
theorem mem_isonormalHomogeneousChaos_iff (n : ℕ) (X : IsonormalL2 ζ P) :
    X ∈ isonormalHomogeneousChaos hζ n ↔
      ∃ f : HilbertTensorPower H n, (X : Lp ℝ 2 P) = hζ.multipleWienerItoIntegral n f := by
  have hclosed : IsClosed ((LinearMap.range (hζ.multipleWienerItoIntegral n :
      HilbertTensorPower H n →L[ℝ] Lp ℝ 2 P).toLinearMap : Submodule ℝ (Lp ℝ 2 P)) :
        Set (Lp ℝ 2 P)) :=
    isClosed_range_integral hζ n
  change (X : Lp ℝ 2 P) ∈ (LinearMap.range (hζ.multipleWienerItoIntegral n :
    HilbertTensorPower H n →L[ℝ] Lp ℝ 2 P).toLinearMap).topologicalClosure ↔ _
  rw [hclosed.submodule_topologicalClosure_eq]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f, hf.symm⟩, fun ⟨f, hf⟩ ↦ ⟨f, hf.symm⟩⟩

/-- Elements of homogeneous chaoses of different orders are orthogonal. -/
theorem ClosedChaos.orthogonal {i j : ℕ} (hne : i ≠ j)
    {X Y : IsonormalL2 ζ P} (hx : X ∈ isonormalHomogeneousChaos hζ i)
    (hy : Y ∈ isonormalHomogeneousChaos hζ j) : inner ℝ X Y = 0 := by
  obtain ⟨f, hf⟩ := (mem_isonormalHomogeneousChaos_iff hζ i X).mp hx
  obtain ⟨g, hg⟩ := (mem_isonormalHomogeneousChaos_iff hζ j Y).mp hy
  rw [Submodule.coe_inner, hf, hg]
  exact multipleWienerItoIntegral_orthogonal hζ f g hne

end Kallenberg.Internal.WienerChaos
