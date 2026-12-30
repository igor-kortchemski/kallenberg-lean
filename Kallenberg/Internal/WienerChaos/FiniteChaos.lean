/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickIntegrals
public import Kallenberg.WienerChaos.GaussianProcessCompleteness
public import Kallenberg.Internal.WienerChaos.PolynomialWords
public import Kallenberg.Internal.WienerChaos.ProcessVersions
public import Kallenberg.Internal.WienerChaos.PureSpan
public import Kallenberg.Internal.WienerChaos.RawIntegrals

/-! # Auxiliary results: Finite polynomial decomposition

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.ChaosExpansion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u w

namespace Kallenberg.Internal.WienerChaos

open InnerProductSpace

variable {Ω : Type w} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)

/-- Every canonical multiple integral of order `k ≤ n` lies in the polynomial chaos of degree at
most `n`. -/
theorem FiniteChaos.multipleWienerItoIntegral_mem_polynomialChaos {k n : ℕ} (hkn : k ≤ n)
    (f : HilbertTensorPower H k) :
    hζ.multipleWienerItoIntegral k f ∈ polynomialChaos ζ P n := by
  refine PureSpan.induction
    (C := fun x ↦ hζ.multipleWienerItoIntegral k x ∈ polynomialChaos ζ P n)
    ((polynomialChaos ζ P n).isClosed.preimage (hζ.multipleWienerItoIntegral k).continuous)
    ?_ ?_ ?_ ?_ f
  · intro h
    obtain ⟨p, hp, hpe⟩ := PolynomialWords.wick_eval ζ h
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    refine ⟨k, h, p, hp.trans hkn, ?_⟩
    filter_upwards [hζ.multipleWienerItoIntegral_pureTensor_wickProduct k h] with ω hω
    rw [hω, hpe ω]
  · rw [map_zero]
    exact zero_mem _
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro c x hx
    rw [map_smul]
    exact SMulMemClass.smul_mem c hx

/-- The homogeneous chaos of order `k ≤ n` is contained in the polynomial chaos of degree at most
`n`. -/
theorem FiniteChaos.homogeneousChaos_le_polynomialChaos {k n : ℕ} (hkn : k ≤ n) :
    homogeneousChaos hζ k ≤ polynomialChaos ζ P n := by
  rw [homogeneousChaos, Submodule.closure_le]
  rintro _ ⟨f, rfl⟩
  exact FiniteChaos.multipleWienerItoIntegral_mem_polynomialChaos hζ hkn f

/-- Every canonical multiple integral, regarded as an element of `L²(σ(ζ), P)`, lies in the
homogeneous chaos of its order. -/
theorem FiniteChaos.multipleWienerItoIntegral_mem_isonormalHomogeneousChaos (k : ℕ)
    (f : HilbertTensorPower H k) :
    (⟨hζ.multipleWienerItoIntegral k f, RawIntegrals.multipleWienerItoIntegral_mem_lpMeas hζ k f⟩ :
      IsonormalL2 ζ P) ∈ isonormalHomogeneousChaos hζ k := by
  change hζ.multipleWienerItoIntegral k f ∈ homogeneousChaos hζ k
  exact Submodule.le_topologicalClosure _ ⟨f, rfl⟩

/-- A closed subspace of `L²(σ(ζ), P)` which contains the homogeneous chaoses through order `n` has
an image in `L²(P)` which contains the polynomial chaos of degree at most `n`. -/
theorem FiniteChaos.polynomialChaos_le_map {n : ℕ} (S : ClosedSubmodule ℝ (IsonormalL2 ζ P))
    (hS : ∀ k ≤ n, isonormalHomogeneousChaos hζ k ≤ S) :
    (polynomialChaos ζ P n).toSubmodule ≤
      S.toSubmodule.map (GaussianLp ζ ℝ 2 P).subtype := by
  set R : Submodule ℝ (Lp ℝ 2 P) := S.toSubmodule.map (GaussianLp ζ ℝ 2 P).subtype with hR
  have hRclosed : IsClosed (R : Set (Lp ℝ 2 P)) := by
    have hcl : IsClosed (GaussianLp ζ ℝ 2 P : Set (Lp ℝ 2 P)) :=
      ProcessVersions.closed (processMeasurableSpace ζ) P
    exact hcl.isClosedMap_subtype_val _ S.isClosed
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hRclosed
  rintro X ⟨d, h, p, hp, hX⟩
  have key : ∃ Y : Lp ℝ 2 P, Y ∈ R ∧ Y =ᵐ[P] fun ω ↦ p.eval (fun i ↦ ζ (h i) ω) := by
    refine Submodule.span_induction
      (p := fun f _ ↦ ∃ Y : Lp ℝ 2 P, Y ∈ R ∧ Y =ᵐ[P] f) ?_ ?_ ?_ ?_
      (PolynomialWords.eval_mem ζ h p hp)
    · rintro f ⟨k, hkn, b, rfl⟩
      exact ⟨hζ.multipleWienerItoIntegral k (pureTensor b),
        ⟨_, hS k hkn (FiniteChaos.multipleWienerItoIntegral_mem_isonormalHomogeneousChaos hζ k
          (pureTensor b)), rfl⟩,
        hζ.multipleWienerItoIntegral_pureTensor_wickProduct k b⟩
    · exact ⟨0, zero_mem _, Lp.coeFn_zero ℝ 2 P⟩
    · rintro f g - - ⟨Y, hY, hYf⟩ ⟨Z, hZ, hZg⟩
      exact ⟨Y + Z, add_mem hY hZ, (Lp.coeFn_add Y Z).trans (hYf.add hZg)⟩
    · rintro c f - ⟨Y, hY, hYf⟩
      exact ⟨c • Y, Submodule.smul_mem _ c hY, (Lp.coeFn_smul c Y).trans (hYf.const_smul c)⟩
  obtain ⟨Y, hY, hYp⟩ := key
  have hXY : X = Y := Lp.ext (hX.trans hYp.symm)
  exact hXY ▸ hY

/-- [kallenberg2021], Theorem 14.26 (i): the polynomial chaos of degree at most `n` is the direct
sum of the homogeneous chaoses through order `n`. -/
theorem isonormalPolynomialChaos_eq_iSup (n : ℕ) :
    isonormalPolynomialChaos ζ P n = ⨆ k : Fin (n + 1), isonormalHomogeneousChaos hζ (k : ℕ) := by
  apply le_antisymm
  · intro X hX
    have hle := FiniteChaos.polynomialChaos_le_map hζ (n := n)
      (⨆ k : Fin (n + 1), isonormalHomogeneousChaos hζ (k : ℕ))
      (fun k hk ↦ le_iSup (fun k : Fin (n + 1) ↦ isonormalHomogeneousChaos hζ (k : ℕ))
        ⟨k, by omega⟩)
    obtain ⟨Y, hY, hYX⟩ := hle (show (X : Lp ℝ 2 P) ∈ (polynomialChaos ζ P n).toSubmodule from hX)
    have hYX' : Y = X := Subtype.val_injective hYX
    exact hYX' ▸ hY
  · refine iSup_le fun k X hX ↦ ?_
    exact FiniteChaos.homogeneousChaos_le_polynomialChaos hζ (Nat.lt_succ_iff.mp k.isLt) hX

/-- The polynomial chaos of degree at most `n` is the closed supremum of the homogeneous chaoses
through order `n`. -/
theorem FiniteChaos.isonormalPolynomialChaos_eq_iSup (n : ℕ) :
    isonormalPolynomialChaos ζ P n = ⨆ k : Fin (n + 1), isonormalHomogeneousChaos hζ (k : ℕ) :=
  Kallenberg.Internal.WienerChaos.isonormalPolynomialChaos_eq_iSup hζ n

end Kallenberg.Internal.WienerChaos
