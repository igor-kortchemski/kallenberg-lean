/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickIntegrals
public import Kallenberg.WienerChaos.GaussianProcessCompleteness
public import Kallenberg.Internal.WienerChaos.BlockFactor
public import Kallenberg.Internal.WienerChaos.HermitePowers

/-! # Auxiliary results: Orthonormal block formula

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.ChaosExpansion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory

universe u w

namespace Kallenberg.Internal.WienerChaos

open InnerProductSpace

variable {Ω : Type w} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)

/-- [kallenberg2021], Theorem 14.25: on orthonormal vectors, the canonical integral of a
repeated-block pure tensor is the product of the monic probabilists' Hermite polynomials in the
coordinates. -/
theorem multipleWienerItoIntegral_blockTensor_hermiteReal
    {m : ℕ} (h : Fin m → H) (hh : Orthonormal ℝ h) (n : Fin m → ℕ) :
    hζ.multipleWienerItoIntegral (∑ j, n j) (blockTensor h n) =ᵐ[P] fun ω ↦
      ∏ j, (Polynomial.hermiteReal (n j)).eval (ζ (h j) ω) := by
  have horth : Pairwise (fun i j ↦ inner ℝ (h i) (h j) = 0) :=
    fun i j hij ↦ hh.inner_eq_zero hij
  have hfactor := multipleWienerItoIntegral_blockTensor_factor hζ h horth n
  have hblocks : ∀ᵐ ω ∂P, ∀ j : Fin m,
      hζ.multipleWienerItoIntegral (n j) (constantTensor (h j) (n j)) ω =
        (Polynomial.hermiteReal (n j)).eval (ζ (h j) ω) := by
    refine ae_all_iff.2 fun j ↦ ?_
    filter_upwards [hζ.multipleWienerItoIntegral_pureTensor_wickProduct (n j)
      (fun _ : Fin (n j) ↦ h j)] with ω hω
    change hζ.multipleWienerItoIntegral (n j) (pureTensor (fun _ : Fin (n j) ↦ h j)) ω =
      (Polynomial.hermiteReal (n j)).eval (ζ (h j) ω)
    rw [hω]
    exact HermitePowers.unit_wick ζ (n j) (hh.norm_eq_one j) ω
  filter_upwards [hfactor, hblocks] with ω hω hωs
  rw [hω]
  exact Finset.prod_congr rfl fun j _ ↦ hωs j

end Kallenberg.Internal.WienerChaos
