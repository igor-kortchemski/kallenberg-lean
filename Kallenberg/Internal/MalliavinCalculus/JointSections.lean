/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.IteratedKernels
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.MalliavinCalculus.BrownianIntegration
import Kallenberg.Internal.MalliavinCalculus.SectionIsometry
import Kallenberg.Internal.MalliavinCalculus.KernelPermutation

/-! # Auxiliary results: A jointly measurable family of multiple integrals

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.IteratedIntegrals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Topology

universe u v

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

namespace Kallenberg.Internal.MalliavinCalculus

local notation "L" => lebesgueNNReal
local notation "πₗ" => (fun n : ℕ ↦ Measure.pi fun _ : Fin n ↦ lebesgueNNReal)

/-- A jointly square integrable family `g` of kernels indexed by `s` has a jointly square integrable
family of multiple Wiener–Itô integrals `X` such that, for almost every `s`, the section `X s` is
almost surely the multiple integral of `g s`. -/
theorem JointSections.realize {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ζ : Lp ℝ 2 L → Ω → ℝ} (hζ : IsIsonormal ζ P)
    {S : Type v} [MeasurableSpace S] {ρ : Measure S} [SigmaFinite ρ] {k : ℕ}
    {g : S → (Fin k → ℝ≥0) → ℝ}
    (hg : MemLp (Function.uncurry g) 2 (ρ.prod (πₗ k))) :
    ∃ X : S → Ω → ℝ, MemLp (Function.uncurry X) 2 (ρ.prod P) ∧
      ∀ᵐ s ∂ρ, MemLp (g s) 2 (πₗ k) ∧ X s =ᵐ[P] hζ.kernelIntegral (g s) := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨e, he⟩ := SectionIsometry.sections ρ (πₗ k)
  obtain ⟨d, hd⟩ := SectionIsometry.sections ρ P
  let b := hilbertTensorPowerLinearIsometryEquivLp (μ := L) k
  let I : Lp ℝ 2 (πₗ k) →L[ℝ] Lp ℝ 2 P :=
    (hζ.multipleWienerItoIntegral k).comp b.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let F : Lp ℝ 2 (ρ.prod (πₗ k)) := hg.toLp (Function.uncurry g)
  let W : Lp (Lp ℝ 2 (πₗ k)) 2 ρ := e F
  let Z : Lp (Lp ℝ 2 P) 2 ρ := I.compLp W
  let Y : Lp ℝ 2 (ρ.prod P) := d.symm Z
  let X : S → Ω → ℝ := fun s ω ↦ Y (s, ω)
  refine ⟨X, ?_, ?_⟩
  · change MemLp (fun p : S × Ω ↦ Y p) 2 (ρ.prod P)
    exact Lp.memLp Y
  · filter_upwards [he F, Measure.ae_ae_of_ae_prod hg.coeFn_toLp, hd Y,
      I.coeFn_compLp W] with s hsecF hsecFg hsecY hsecI
    have hF_eq : (fun x ↦ F (s, x)) =ᵐ[πₗ k] g s := hsecFg
    have hW_eq : g s =ᵐ[πₗ k] ⇑(W s) := by
      refine hF_eq.symm.trans ?_
      simpa [W] using hsecF
    have hmem : MemLp (g s) 2 (πₗ k) :=
      (memLp_congr_ae hW_eq).2 (Lp.memLp (W s))
    refine ⟨hmem, ?_⟩
    have hd_eq : d Y = Z := by
      dsimp [Y]
      exact d.apply_symm_apply Z
    have hdY : X s =ᵐ[P] ⇑(Z s) := by
      simpa [X, hd_eq] using hsecY
    have hZI : Z s = I (W s) := by
      simpa [Z] using hsecI
    have hX_eq : X s =ᵐ[P] ⇑(I (W s)) := by
      rw [hZI] at hdY
      exact hdY
    have hW_toLp : W s = hmem.toLp (g s) :=
      (Lp.ext (hmem.coeFn_toLp.trans hW_eq)).symm
    have hsymm : b.symm (W s) = tensorOfKernel L (g s) := by
      apply b.injective
      rw [b.apply_symm_apply, KernelPermutation.equiv_tensorOfKernel hmem]
      exact hW_toLp
    have hI_eq : I (W s) = hζ.kernelIntegral (g s) := by
      change hζ.multipleWienerItoIntegral k (b.symm (W s)) =
        hζ.multipleWienerItoIntegral k (tensorOfKernel L (g s))
      rw [hsymm]
    simpa only [hI_eq] using hX_eq

end Kallenberg.Internal.MalliavinCalculus
