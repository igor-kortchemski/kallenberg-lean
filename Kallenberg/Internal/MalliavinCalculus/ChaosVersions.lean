/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.MalliavinCalculus.ProcessExpansions
import Kallenberg.Internal.MalliavinCalculus.CoordinateVersions

/-! # Auxiliary results: Change of Gaussian coordinate versions

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.AdaptedChaos`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

namespace Kallenberg.Internal.MalliavinCalculus

/-- If two processes have almost surely equal coordinates, their finite Wick products agree almost
surely. -/
private theorem wickProduct_congr_ae {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ζ Z : H → Ω → ℝ} (e : ∀ h, ζ h =ᵐ[P] Z h) {n : ℕ} (h : Fin n → H) :
    wickProduct ζ h =ᵐ[P] wickProduct Z h := by
  filter_upwards [ae_all_iff.2 fun i ↦ e (h i)] with ω hω
  simp only [wickProduct, hω]

/-- The canonical multiple Wiener--Itô integral does not change when the isonormal process is
replaced by a process with almost surely equal coordinates. -/
private theorem multipleWienerItoIntegral_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ζ Z : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (hZ : IsIsonormal Z P)
    (e : ∀ h, ζ h =ᵐ[P] Z h) (n : ℕ) :
    hZ.multipleWienerItoIntegral n = hζ.multipleWienerItoIntegral n := by
  refine Kallenberg.Internal.WienerChaos.WickExtension.eq_of_spec (ζ := ζ)
    (J := hZ.multipleWienerItoIntegral n) (K := hζ.multipleWienerItoIntegral n) ?_ ?_
  · intro h
    exact (hZ.multipleWienerItoIntegral_pureTensor_wickProduct n h).trans
      (wickProduct_congr_ae e h).symm
  · intro h
    exact hζ.multipleWienerItoIntegral_pureTensor_wickProduct n h

/-- The kernel integral of a kernel of order `n` does not depend on the choice of isonormal process
among processes with the same coordinates almost surely. -/
private theorem kernelIntegral_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ζ Z : Lp ℝ 2 lebesgueNNReal → Ω → ℝ}
    (hζ : IsIsonormal ζ P) (hZ : IsIsonormal Z P) (e : ∀ h, ζ h =ᵐ[P] Z h)
    {n : ℕ} (g : (Fin n → ℝ≥0) → ℝ) :
    hZ.kernelIntegral g = hζ.kernelIntegral g := by
  unfold IsIsonormal.kernelIntegral
  rw [multipleWienerItoIntegral_eq hζ hZ e n]

/-- If `X` has the chaos expansion `X t = ∑ₙ ζⁿ fₙ(·, t)` with respect to an isonormal process `ζ`,
then it has the same expansion with respect to any isonormal process `Z` with almost surely equal
coordinates. -/
theorem ChaosVersions.transport {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ζ Z : Lp ℝ 2 lebesgueNNReal → Ω → ℝ}
    (hζ : IsIsonormal ζ P) (hZ : IsIsonormal Z P) (e : ∀ h, ζ h =ᵐ[P] Z h) {X : ℝ≥0 → Ω → ℝ}
    {f : ∀ n : ℕ, (Fin (n+1) → ℝ≥0) → ℝ} (hf : HasProcessChaosExpansion hζ X f) : HasProcessChaosExpansion hZ X f := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hXmem, hsym, V, hV, hconv⟩ := hf
  refine ⟨hXmem, hsym, V, fun n ↦ ?_, hconv⟩
  obtain ⟨hfn, hVmem, hVmeas, hVeq⟩ := hV n
  refine ⟨hfn, hVmem, ?_, ?_⟩
  · exact (CoordinateVersions.prod e).1 hVmeas
  · filter_upwards [hVeq] with t ht
    rw [kernelIntegral_eq hζ hZ e (fun x ↦ f n (Fin.snoc x t))]
    exact ht

end Kallenberg.Internal.MalliavinCalculus
