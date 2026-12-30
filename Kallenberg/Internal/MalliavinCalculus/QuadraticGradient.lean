/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GaussianEvolution
public import Kallenberg.MalliavinCalculus.IntegralGradients
public import Kallenberg.Internal.MalliavinCalculus.CylinderCutoff
public import Kallenberg.Internal.WienerChaos.WickMean
import all Kallenberg.Internal.WienerChaos.WickMean -- private `holderTriple_two_mul`
import Mathlib.Algebra.BigOperators.Fin

/-! # Auxiliary results: Two derivatives of a coordinate product

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GaussianDynamics`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ}

private lemma partialDeriv_zero_coordMul (x : Fin 2 → ℝ) :
    partialDeriv 0 (fun z : Fin 2 → ℝ => z 0 * z 1) x = x 1 := by
  have h0 : HasFDerivAt (fun z : Fin 2 → ℝ => z 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) x :=
    hasFDerivAt_apply (𝕜 := ℝ) 0 x
  have h1 : HasFDerivAt (fun z : Fin 2 → ℝ => z 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) x :=
    hasFDerivAt_apply (𝕜 := ℝ) 1 x
  have hfun : (fun z : Fin 2 → ℝ => z 0 * z 1) =
      (fun z : Fin 2 → ℝ => z 0) * (fun z : Fin 2 → ℝ => z 1) := by
    funext z
    rfl
  change (fderiv ℝ (fun z : Fin 2 → ℝ => z 0 * z 1) x) (Pi.single 0 1) = x 1
  rw [hfun, (h0.mul h1).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
  simp

private lemma partialDeriv_one_coordMul (x : Fin 2 → ℝ) :
    partialDeriv 1 (fun z : Fin 2 → ℝ => z 0 * z 1) x = x 0 := by
  have h0 : HasFDerivAt (fun z : Fin 2 → ℝ => z 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) x :=
    hasFDerivAt_apply (𝕜 := ℝ) 0 x
  have h1 : HasFDerivAt (fun z : Fin 2 → ℝ => z 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) x :=
    hasFDerivAt_apply (𝕜 := ℝ) 1 x
  have hfun : (fun z : Fin 2 → ℝ => z 0 * z 1) =
      (fun z : Fin 2 → ℝ => z 0) * (fun z : Fin 2 → ℝ => z 1) := by
    funext z
    rfl
  change (fderiv ℝ (fun z : Fin 2 → ℝ => z 0 * z 1) x) (Pi.single 1 1) = x 0
  rw [hfun, (h0.mul h1).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
  simp

private lemma memGaussianLp_coordinate_smul_add (hζ : IsIsonormal ζ P) {p : ℝ≥0∞} (hp : p ≠ ∞) (h k : H) :
    MemGaussianLp ζ (fun ω ↦ ζ k ω • h + ζ h ω • k) p P := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  constructor
  · have h1 : MemLp (fun ω ↦ ζ k ω • h) p P :=
      ((hζ.isGaussianProcess.hasGaussianLaw_eval k).memLp hp).smul (memLp_const (p := ∞) h)
    have h2 : MemLp (fun ω ↦ ζ h ω • k) p P :=
      ((hζ.isGaussianProcess.hasGaussianLaw_eval h).memLp hp).smul (memLp_const (p := ∞) k)
    convert h1.add h2 using 1
  · have hζ_process (b : H) : Measurable[processMeasurableSpace ζ] (ζ b) := by
      rw [measurable_iff_comap_le]
      exact le_iSup (fun q : H => MeasurableSpace.comap (ζ q) inferInstance) b
    have h1 : AEStronglyMeasurable[processMeasurableSpace ζ] (fun ω ↦ ζ k ω • h) P :=
      (hζ_process k).aestronglyMeasurable.smul_const h
    have h2 : AEStronglyMeasurable[processMeasurableSpace ζ] (fun ω ↦ ζ h ω • k) P :=
      (hζ_process h).aestronglyMeasurable.smul_const k
    convert h1.add h2 using 1

/-- Check of `HasSecondMalliavinDerivative`: the product of two coordinates has the first derivative
`ζ k • h + ζ h • k` and the constant second derivative `k ⊗ h + h ⊗ k`, in `L^p` for every finite
`p ≥ 1`. -/
theorem hasSecondMalliavinDerivative_coordinate_mul {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) {p : ℝ≥0∞}
    (hp₁ : 1 ≤ p) (hp : p ≠ ∞) (h k : H) :
    HasSecondMalliavinDerivative ζ P p (fun ω ↦ ζ h ω * ζ k ω) (fun ω ↦ ζ k ω • h + ζ h ω • k)
      (fun _ ↦ ((k ⊗ₜ[ℝ] h + h ⊗ₜ[ℝ] k : H ⊗[ℝ] H) : UniformSpace.Completion (H ⊗[ℝ] H))) := by
  unfold HasSecondMalliavinDerivative
  constructor
  · let a : Fin 2 → H := ![h, k]
    let f : (Fin 2 → ℝ) → ℝ := fun x => x 0 * x 1
    have hf : ContDiff ℝ 1 f := by
      have h0 : ContDiff ℝ 1 (fun x : Fin 2 → ℝ => x 0) :=
        contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0
      have h1 : ContDiff ℝ 1 (fun x : Fin 2 → ℝ => x 1) :=
        contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1
      simpa [f] using h0.mul h1
    have h2p_ne_top : (2 * p : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hp
    have hcoord2 (b : H) : MemLp (fun ω ↦ ζ b ω) (2 * p) P :=
      (hζ.isGaussianProcess.hasGaussianLaw_eval b).memLp h2p_ne_top
    have hv : MemLp (fun ω ↦ f (fun i ↦ ζ (a i) ω)) p P := by
      have hpqr : ENNReal.HolderTriple (2 * p) (2 * p) p :=
        Kallenberg.Internal.WienerChaos.WickMean.holderTriple_two_mul p
      have hprod : MemLp (fun ω ↦ ζ h ω * ζ k ω) p P := (hcoord2 h).mul (hcoord2 k)
      simpa [f, a] using hprod
    have hd : ∀ i : Fin 2, MemLp (fun ω ↦ partialDeriv i f (fun j ↦ ζ (a j) ω)) p P := by
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · have h : (fun ω ↦ partialDeriv 0 f (fun j ↦ ζ (a j) ω)) = (fun ω ↦ ζ k ω) := by
          funext ω
          simpa [f, a] using partialDeriv_zero_coordMul (x := fun j ↦ ζ (a j) ω)
        rw [h]
        exact (hζ.isGaussianProcess.hasGaussianLaw_eval k).memLp hp
      · have h_eq : (fun ω ↦ partialDeriv 1 f (fun j ↦ ζ (a j) ω)) = (fun ω ↦ ζ h ω) := by
          funext ω
          simpa [f, a] using partialDeriv_one_coordMul (x := fun j ↦ ζ (a j) ω)
        rw [h_eq]
        exact (hζ.isGaussianProcess.hasGaussianLaw_eval h).memLp hp
    have hderiv : HasMalliavinDerivative ζ P p (fun ω ↦ f (fun i ↦ ζ (a i) ω))
        (fun ω ↦ ∑ i, partialDeriv i f (fun j ↦ ζ (a j) ω) • a i) :=
      CylinderCutoff.graph hζ hp₁ hp a f hf hv hd
    have hξ_eq : (fun ω ↦ f (fun i ↦ ζ (a i) ω)) = (fun ω ↦ ζ h ω * ζ k ω) := by
      funext ω
      simp [f, a]
    have hU_eq : (fun ω ↦ ∑ i, partialDeriv i f (fun j ↦ ζ (a j) ω) • a i)
        = (fun ω ↦ ζ k ω • h + ζ h ω • k) := by
      funext ω
      rw [Fin.sum_univ_two]
      have hx0 : partialDeriv 0 f (fun j ↦ ζ (a j) ω) = ζ k ω := by
        simpa [f, a] using partialDeriv_zero_coordMul (x := fun j ↦ ζ (a j) ω)
      have hx1 : partialDeriv 1 f (fun j ↦ ζ (a j) ω) = ζ h ω := by
        simpa [f, a] using partialDeriv_one_coordMul (x := fun j ↦ ζ (a j) ω)
      rw [hx0, hx1]
      simp [a]
    rw [hξ_eq, hU_eq] at hderiv
    exact hderiv
  · let U : Ω → H := fun ω ↦ ζ k ω • h + ζ h ω • k
    let W : Ω → UniformSpace.Completion (H ⊗[ℝ] H) :=
      fun _ ↦ ((k ⊗ₜ[ℝ] h + h ⊗ₜ[ℝ] k : H ⊗[ℝ] H) : UniformSpace.Completion (H ⊗[ℝ] H))
    have hU_mem : MemGaussianLp ζ U p P :=
      memGaussianLp_coordinate_smul_add hζ hp h k
    have hW_mem : MemGaussianLp ζ W p P := by
      have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
      exact ⟨memLp_const _, aestronglyMeasurable_const⟩
    have hsmooth : IsSmoothHilbertValuedDerivative ζ U W := by
      refine ⟨2, ![ζ k, ζ h], ![fun _ : Ω => k, fun _ : Ω => h], ![h, k], ?_, ?_, ?_⟩
      · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · exact isSmoothCylinderDerivative_coordinate ζ k
        · exact isSmoothCylinderDerivative_coordinate ζ h
      · funext ω
        rw [Fin.sum_univ_two]
        simp [U]
      · funext ω
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← UniformSpace.Completion.coe_add]
    refine ⟨hU_mem, hW_mem, fun _ => U, fun _ => W, fun _ => hsmooth, ?_, ?_⟩
    · have hzero : (fun n : ℕ ↦ eLpNorm (fun ω ↦ U ω - U ω) p P) = fun _ => (0 : ℝ≥0∞) := by
        funext n
        simp
      rw [hzero]
      exact tendsto_const_nhds
    · have hzero : (fun n : ℕ ↦ eLpNorm (fun ω ↦ W ω - W ω) p P) = fun _ => (0 : ℝ≥0∞) := by
        funext n
        simp
      rw [hzero]
      exact tendsto_const_nhds

end

end Kallenberg.Internal.MalliavinCalculus
