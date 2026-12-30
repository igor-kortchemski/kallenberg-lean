/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickIntegrals
public import Kallenberg.WienerChaos.GaussianProcessCompleteness

/-! # Auxiliary results: Constants, singletons and quadratic normalization

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.ChaosExpansion`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InnerProductSpace

universe u w

namespace Kallenberg.Internal.WienerChaos

variable {Ω : Type w} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- [kallenberg2021], Theorem 14.21, consistency at order zero: the canonical integral is the
natural embedding of constants into `L²(P)`. -/
theorem multipleWienerItoIntegral_zero {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (c : ℝ) :
    hζ.multipleWienerItoIntegral 0 (c • pureTensor (Fin.elim0 : Fin 0 → H)) =ᵐ[P] fun _ ↦ c := by
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul c
      (hζ.multipleWienerItoIntegral 0 (pureTensor (Fin.elim0 : Fin 0 → H))),
    hζ.multipleWienerItoIntegral_pureTensor_wickProduct 0 (Fin.elim0 : Fin 0 → H)] with ω hc hw
  rw [hc, Pi.smul_apply, hw, wickProduct_empty]
  simp

/-- [kallenberg2021], Theorem 14.21, in particular: the order-one canonical integral is the original
isonormal process. -/
theorem multipleWienerItoIntegral_one {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (h : H) :
    hζ.multipleWienerItoIntegral 1 (constantTensor h 1) =ᵐ[P] ζ h := by
  unfold constantTensor
  filter_upwards [hζ.multipleWienerItoIntegral_pureTensor_wickProduct 1 (fun _ : Fin 1 ↦ h)] with ω hw
  rw [hw, wickProduct_singleton]

/-- Normalization check of the recursion in order two: for a unit vector, the second canonical
integral is the second probabilists' Hermite polynomial of the first integral. -/
theorem multipleWienerItoIntegral_two_constantTensor {ζ : H → Ω → ℝ}
    {h : H} (hζ : IsIsonormal ζ P) (hh : ‖h‖ = 1) :
    hζ.multipleWienerItoIntegral 2 (constantTensor h 2) =ᵐ[P] fun ω ↦ (ζ h ω) ^ 2 - 1 := by
  unfold constantTensor
  filter_upwards [hζ.multipleWienerItoIntegral_pureTensor_wickProduct 2 (fun _ : Fin 2 ↦ h)] with ω hw
  rw [hw, wickProduct_pair]
  have hnorm : inner ℝ h h = 1 := by
    rw [real_inner_self_eq_norm_sq, hh, one_pow]
  rw [hnorm]
  ring

end Kallenberg.Internal.WienerChaos
