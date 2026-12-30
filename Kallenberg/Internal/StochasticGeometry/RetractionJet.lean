/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData

import Kallenberg.Internal.StochasticGeometry.SmoothProjection
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! # Auxiliary results: Differential of an orthogonal retraction

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.TangentProjections`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section RetractionJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Check of `IsOrthogonalRetractionOn`: at a point of `S`, the derivative of the projection is the
linear orthogonal projection onto the tangent space. -/
theorem IsOrthogonalRetractionOn_fderiv_eq {φ : S → F} (hφ : IsSmoothEmbedding I 𝓘(ℝ, F) ∞ φ) {U : Set F} {π : F → S}
    (hπ : IsOrthogonalRetractionOn I φ U π) (x : S) :
    fderiv ℝ (fun y ↦ φ (π y)) (φ x) = (embeddedTangentSpace I φ x).starProjection := by
  have : FiniteDimensional ℝ E := TangentLift.modelFinite hφ.isImmersion x
  let R : F → F := fun y ↦ φ (π y)
  let P : S → F →L[ℝ] F := fun z ↦ (embeddedTangentSpace I φ z).starProjection
  have hφx_in_U : φ x ∈ U := hπ.range_subset ⟨x, rfl⟩
  have hπ_at : ContMDiffAt 𝓘(ℝ, F) I ∞ π (φ x) :=
    hπ.contMDiffOn.contMDiffAt (hπ.isOpen.mem_nhds hφx_in_U)
  have hφ_mdiff : MDifferentiableAt I 𝓘(ℝ, F) φ x :=
    (hφ.isImmersion.contMDiff.mdifferentiable (by simp)) x
  have hπ_mdiff : MDifferentiableAt 𝓘(ℝ, F) I π (φ x) :=
    hπ_at.mdifferentiableAt (by simp)
  have hchain : mvfderiv 𝓘(ℝ, F) R (φ x) =
      (mvfderiv I φ x).comp (mfderiv 𝓘(ℝ, F) I π (φ x)) := by
    have h := mvfderiv_comp_of_eq (g := φ) (f := π) (y := x) hφ_mdiff hπ_mdiff (hπ.apply_embedding x)
    rw [hπ.apply_embedding x] at h
    simpa only [R, Function.comp_def] using h
  have hR_mem : ∀ w : F, fderiv ℝ R (φ x) w ∈ embeddedTangentSpace I φ x := by
    intro w
    let e : TangentSpace 𝓘(ℝ, F) (φ x) ≃L[ℝ] F := NormedSpace.fromTangentSpace (φ x)
    have hv : fderiv ℝ R (φ x) w = mvfderiv 𝓘(ℝ, F) R (φ x) (e.symm w) := by
      simp [e]
    rw [hv, hchain]
    exact ⟨mfderiv 𝓘(ℝ, F) I π (φ x) (e.symm w), rfl⟩
  have hP_smooth : ContMDiff I 𝓘(ℝ, F →L[ℝ] F) ∞ P := SmoothProjection.smooth hφ.isImmersion
  have hc_smooth : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F →L[ℝ] F) ∞ (fun y => P (π y)) (φ x) :=
    ContMDiffAt.comp (φ x) hP_smooth.contMDiffAt hπ_at
  have hc_diff : DifferentiableAt ℝ (fun y => P (π y)) (φ x) :=
    (hc_smooth.mdifferentiableAt (by simp)).differentiableAt
  have hR_smooth : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ R (φ x) :=
    ContMDiffAt.comp (φ x) (hφ.isImmersion.contMDiff.contMDiffAt) hπ_at
  have hR_diff : DifferentiableAt ℝ R (φ x) :=
    (hR_smooth.mdifferentiableAt (by simp)).differentiableAt
  have hu_diff : DifferentiableAt ℝ (fun y => y - R y) (φ x) :=
    differentiableAt_id.sub hR_diff
  have hQzero : (fun y => P (π y) (y - R y)) =ᶠ[𝓝 (φ x)] (fun _ => (0 : F)) := by
    filter_upwards [hπ.isOpen.mem_nhds hφx_in_U] with y hy
    have horth : y - R y ∈ (embeddedTangentSpace I φ (π y))ᗮ := hπ.orthogonal y hy
    change (embeddedTangentSpace I φ (π y)).starProjection (y - R y) = 0
    exact (Submodule.starProjection_apply_eq_zero_iff _).2 horth
  have hQfderiv : fderiv ℝ (fun y => P (π y) (y - R y)) (φ x) = 0 := by
    rw [hQzero.fderiv_eq]
    simp
  have hprod : ∀ w : F, fderiv ℝ (fun y => P (π y) (y - R y)) (φ x) w = P x (w - fderiv ℝ R (φ x) w) := by
    intro w
    have hclm := fderiv_clm_apply (𝕜 := ℝ) hc_diff hu_diff
    have hsub : fderiv ℝ (fun y => y - R y) (φ x) = (ContinuousLinearMap.id ℝ F) - fderiv ℝ R (φ x) := by
      simpa [Pi.sub_def] using fderiv_fun_sub (𝕜 := ℝ) differentiableAt_id hR_diff
    have hpt : π (φ x) = x := hπ.apply_embedding x
    have hzero : φ x - R (φ x) = 0 := by
      simp [R, hpt]
    rw [hsub, hpt] at hclm
    have h := congrArg (fun T => T w) hclm
    simp [hzero] at h ⊢
    exact h
  have hP_orth : ∀ w : F, P x (w - fderiv ℝ R (φ x) w) = 0 := by
    intro w
    rw [← hprod w, hQfderiv]
    rfl
  refine ContinuousLinearMap.ext fun w => ?_
  change fderiv ℝ R (φ x) w = P x w
  have hPw : P x w = P x (fderiv ℝ R (φ x) w) := by
    have h := hP_orth w
    rw [map_sub, sub_eq_zero] at h
    exact h
  have hfix : P x (fderiv ℝ R (φ x) w) = fderiv ℝ R (φ x) w :=
    (Submodule.starProjection_eq_self_iff).2 (hR_mem w)
  exact (hPw.trans hfix).symm

/-- For a smooth orthogonal retraction `π` and a smooth function `f` on `S`, the derivative of
`f ∘ π` at `φ x` is the derivative of `f` composed with the tangential projection. -/
theorem RetractionJet.fderiv_comp_apply {φ : S → F} (hφ : IsSmoothEmbedding I 𝓘(ℝ, F) ∞ φ) {U : Set F} {π : F → S}
    (hπ : IsOrthogonalRetractionOn I φ U π) (x : S) (f : C^∞⟮I, S; ℝ⟯) (w : F) :
    fderiv ℝ (fun y ↦ f (π y)) (φ x) w = mvfderiv I f x (tangentialProjection I φ x w) := by
  have : FiniteDimensional ℝ E := TangentLift.modelFinite hφ.isImmersion x
  have hφx_in_U : φ x ∈ U := hπ.range_subset ⟨x, rfl⟩
  have hπ_at : ContMDiffAt 𝓘(ℝ, F) I ∞ π (φ x) :=
    hπ.contMDiffOn.contMDiffAt (hπ.isOpen.mem_nhds hφx_in_U)
  have hπ_mdiff : MDifferentiableAt 𝓘(ℝ, F) I π (φ x) :=
    hπ_at.mdifferentiableAt (by simp)
  have hf_mdiff : MDifferentiableAt I 𝓘(ℝ, ℝ) (f : S → ℝ) x :=
    (f.contMDiff.mdifferentiable (by simp)) x
  let R : F → F := fun y ↦ φ (π y)
  have hchain : mvfderiv 𝓘(ℝ, F) R (φ x) =
      (mvfderiv I φ x).comp (mfderiv 𝓘(ℝ, F) I π (φ x)) := by
    have hφ_mdiff : MDifferentiableAt I 𝓘(ℝ, F) φ x :=
      (hφ.isImmersion.contMDiff.mdifferentiable (by simp)) x
    have h := mvfderiv_comp_of_eq (g := φ) (f := π) (y := x) hφ_mdiff hπ_mdiff (hπ.apply_embedding x)
    rw [hπ.apply_embedding x] at h
    simpa only [R, Function.comp_def] using h
  let mfπ : TangentSpace 𝓘(ℝ, F) (φ x) →L[ℝ] TangentSpace I x := mfderiv 𝓘(ℝ, F) I π (φ x)
  let e : TangentSpace 𝓘(ℝ, F) (φ x) ≃L[ℝ] F := NormedSpace.fromTangentSpace (φ x)
  have hdπ : mfπ (e.symm w) = tangentialProjection I φ x w := by
    apply TangentLift.mvfderiv_injective hφ.isImmersion x
    calc mvfderiv I φ x (mfπ (e.symm w))
        = mvfderiv 𝓘(ℝ, F) R (φ x) (e.symm w) := by rw [hchain]; rfl
      _ = fderiv ℝ R (φ x) w := by simp [e]
      _ = (embeddedTangentSpace I φ x).starProjection w := by rw [IsOrthogonalRetractionOn_fderiv_eq hφ hπ x]
      _ = mvfderiv I φ x (tangentialProjection I φ x w) := ((mvfderiv_tangentialProjection hφ.isImmersion x).1 w).symm
  have hchain_f : mvfderiv 𝓘(ℝ, F) (fun y ↦ f (π y)) (φ x) =
      (mvfderiv I (f : S → ℝ) x).comp mfπ := by
    have h := mvfderiv_comp_of_eq (g := (f : S → ℝ)) (f := π) (y := x) hf_mdiff hπ_mdiff (hπ.apply_embedding x)
    rw [hπ.apply_embedding x] at h
    simpa only [Function.comp_def, mfπ] using h
  have hv : fderiv ℝ (fun y ↦ f (π y)) (φ x) w = mvfderiv 𝓘(ℝ, F) (fun y ↦ f (π y)) (φ x) (e.symm w) := by
    simp [e]
  rw [hv, hchain_f, ContinuousLinearMap.comp_apply, hdπ]

end RetractionJet

end Kallenberg.Internal.StochasticGeometry
