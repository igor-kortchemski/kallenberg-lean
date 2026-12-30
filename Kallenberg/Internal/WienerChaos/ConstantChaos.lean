/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickIntegrals
public import Kallenberg.WienerChaos.GaussianProcessCompleteness
public import Kallenberg.Internal.WienerChaos.ClosedChaos
public import Kallenberg.Internal.WienerChaos.FiniteChaos
public import Kallenberg.Internal.WienerChaos.IntegralOrders

/-! # Auxiliary results: Zeroth chaos and constants

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.ChaosExpansion`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InnerProductSpace

universe u w

namespace Kallenberg.Internal.WienerChaos

variable {Ω : Type w} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)

/-- [kallenberg2021], Theorem 14.26: the zeroth homogeneous and polynomial chaoses coincide. -/
theorem isonormalHomogeneousChaos_zero :
    isonormalHomogeneousChaos hζ 0 = isonormalPolynomialChaos ζ P 0 := by
  rw [FiniteChaos.isonormalPolynomialChaos_eq_iSup hζ 0]
  apply le_antisymm
  · exact le_iSup (fun k : Fin 1 ↦ isonormalHomogeneousChaos hζ (k : ℕ)) 0
  · exact iSup_le fun k ↦ by
      have hk : (k : ℕ) = 0 := by omega
      rw [hk]

/-- [kallenberg2021], Theorem 14.26: the zeroth homogeneous chaos consists of the constants. -/
theorem mem_isonormalHomogeneousChaos_zero_iff (X : IsonormalL2 ζ P) :
    X ∈ isonormalHomogeneousChaos hζ 0 ↔ ∃ c : ℝ, (X : Lp ℝ 2 P) =ᵐ[P] fun _ ↦ c := by
  constructor
  · intro hX
    obtain ⟨f, hf⟩ := (mem_isonormalHomogeneousChaos_iff hζ 0 X).mp hX
    let e := hilbertTensorPowerZeroLinearIsometryEquiv (H := H)
    refine ⟨e f, ?_⟩
    have hf' : f = e f • pureTensor (Fin.elim0 : Fin 0 → H) := by
      apply e.injective
      rw [hilbertTensorPowerZeroLinearIsometryEquiv_smul_pureTensor]
    have hXf : (X : Lp ℝ 2 P) =
        hζ.multipleWienerItoIntegral 0 (e f • pureTensor (Fin.elim0 : Fin 0 → H)) :=
      hf.trans (congrArg _ hf')
    rw [hXf]
    exact multipleWienerItoIntegral_zero hζ (e f)
  · rintro ⟨c, hc⟩
    apply (mem_isonormalHomogeneousChaos_iff hζ 0 X).mpr
    refine ⟨c • pureTensor (Fin.elim0 : Fin 0 → H), ?_⟩
    apply Lp.ext
    exact hc.trans (multipleWienerItoIntegral_zero hζ c).symm

end Kallenberg.Internal.WienerChaos
