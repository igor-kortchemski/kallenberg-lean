/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickIntegrals
public import Kallenberg.WienerChaos.GaussianProcessCompleteness
public import Kallenberg.Internal.WienerChaos.ClosedChaos
public import Kallenberg.Internal.WienerChaos.HilbertChaos
public import Kallenberg.Internal.WienerChaos.WienerIsometry
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Auxiliary results: Existence and uniqueness of symmetric kernels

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

/-- The canonical integral of a given order is injective on symmetric tensors. -/
theorem SymmetricSeries.eq_of_integral_eq {n : ℕ} {f g : HilbertTensorPower H n}
    (hf : IsSymmetricTensor f) (hg : IsSymmetricTensor g)
    (h : hζ.multipleWienerItoIntegral n f = hζ.multipleWienerItoIntegral n g) : f = g := by
  have hsym : IsSymmetricTensor (f - g) :=
    (mem_symmetricTensorClosedSubmodule_iff _).mp
      ((symmetricTensorClosedSubmodule (H := H) n).toSubmodule.sub_mem
        ((mem_symmetricTensorClosedSubmodule_iff _).mpr hf)
        ((mem_symmetricTensorClosedSubmodule_iff _).mpr hg))
  have hnorm := multipleWienerItoIntegral_norm_sq hζ n (f - g)
  rw [symmetrization_idempotent hsym, map_sub, h, sub_self, norm_zero, zero_pow two_ne_zero]
    at hnorm
  have hfact : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hzero : ‖f - g‖ = 0 :=
    (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp hnorm.symm).resolve_left hfact)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Two series of canonical integrals with the same sum in `L²(P)` have the same terms. The kernels
need not be symmetric. -/
theorem SymmetricSeries.integral_eq_of_hasSum {f g : ∀ n : ℕ, HilbertTensorPower H n}
    {X : Lp ℝ 2 P} (hf : HasSum (fun n ↦ hζ.multipleWienerItoIntegral n (f n)) X)
    (hg : HasSum (fun n ↦ hζ.multipleWienerItoIntegral n (g n)) X) (k : ℕ) :
    hζ.multipleWienerItoIntegral k (f k) = hζ.multipleWienerItoIntegral k (g k) := by
  have hsub : HasSum (fun n ↦ hζ.multipleWienerItoIntegral n (f n - g n)) 0 := by
    simpa only [map_sub, sub_self] using hf.sub hg
  let v : Lp ℝ 2 P := hζ.multipleWienerItoIntegral k (f k - g k)
  have h0 : HasSum (fun n ↦ inner ℝ (hζ.multipleWienerItoIntegral n (f n - g n)) v) 0 := by
    simpa using hsub.mapL (innerSLFlip ℝ v)
  have h1 : HasSum (fun n ↦ inner ℝ (hζ.multipleWienerItoIntegral n (f n - g n)) v)
      (inner ℝ v v) :=
    hasSum_single k fun n hn ↦ multipleWienerItoIntegral_orthogonal hζ _ _ hn
  have hv : v = 0 := inner_self_eq_zero.mp (h1.unique h0)
  exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans hv)

/-- Every element of `L²(σ(ζ), P)` is the sum in `L²(P)` of a series of canonical integrals with
symmetric kernels. -/
theorem SymmetricSeries.exists_symmetric_kernels (ξ : IsonormalL2 ζ P) :
    ∃ f : ∀ n : ℕ, HilbertTensorPower H n, (∀ n, IsSymmetricTensor (f n)) ∧
      HasSum (fun n ↦ hζ.multipleWienerItoIntegral n (f n)) (ξ : Lp ℝ 2 P) := by
  have := completeSpace_isonormalL2 ζ P
  have D := isonormalHomogeneousChaos_isHilbertSum hζ
  let w := D.linearIsometryEquiv ξ
  have hw : HasSum (fun n ↦ ((w n : isonormalHomogeneousChaos hζ n) : IsonormalL2 ζ P)) ξ := by
    have h := D.hasSum_linearIsometryEquiv_symm w
    rwa [D.linearIsometryEquiv.symm_apply_apply] at h
  have hw' : HasSum (fun n ↦ (((w n : isonormalHomogeneousChaos hζ n) : IsonormalL2 ζ P) :
      Lp ℝ 2 P)) (ξ : Lp ℝ 2 P) :=
    hw.mapL (GaussianLp ζ ℝ 2 P).subtypeL
  choose f hf using fun n ↦ (mem_isonormalHomogeneousChaos_iff hζ n _).mp (w n).2
  refine ⟨fun n ↦ symmetrization (f n), fun n ↦ isSymmetricTensor_symmetrization (f n), ?_⟩
  simpa only [WienerIsometry.symm, ← hf] using hw'

/-- [kallenberg2021], Theorem 14.26 (ii): every element of `L²(σ(ζ), P)` has a unique expansion with
symmetric kernels. `HasSum` is convergence in the ambient Hilbert space `L²(P)`; almost-sure
convergence alone would not determine the kernels. -/
theorem existsUnique_symmetric_kernels_hasSum_multipleWienerItoIntegral (ξ : IsonormalL2 ζ P) :
    ∃! f : ∀ n : ℕ, HilbertTensorPower H n,
      (∀ n, IsSymmetricTensor (f n)) ∧
        HasSum (fun n ↦ hζ.multipleWienerItoIntegral n (f n)) (ξ : Lp ℝ 2 P) := by
  obtain ⟨f, hf, hfs⟩ := SymmetricSeries.exists_symmetric_kernels hζ ξ
  refine ⟨f, ⟨hf, hfs⟩, fun g ⟨hg, hgs⟩ ↦ funext fun k ↦ ?_⟩
  exact SymmetricSeries.eq_of_integral_eq hζ (hg k) (hf k)
    (SymmetricSeries.integral_eq_of_hasSum hζ hgs hfs k)

end Kallenberg.Internal.WienerChaos
