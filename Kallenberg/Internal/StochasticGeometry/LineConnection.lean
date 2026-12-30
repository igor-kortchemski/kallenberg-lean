/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ConnectionCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! # Auxiliary results: The flat Hessian and line connections

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ConnectionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-- Check of `flatConnection`: `∇f(u, v)` is the second derivative of `f` in the directions `u` and
`v`. -/
theorem flatConnection_hessian_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : C^∞⟮𝓘(ℝ, F), F; ℝ⟯) (x u v : F) :
    (flatConnection F).hessian f x u v = iteratedFDeriv ℝ 2 f x ![u, v] := by
  change fderiv ℝ (fderiv ℝ f) x u v = iteratedFDeriv ℝ 2 f x ![u, v]
  rw [iteratedFDeriv_two_apply]
  simp

namespace LineConnection

/-- Evaluation of the flat Hessian on `ℝ`: `∇f(u, v) = f''(x) u v`. -/
theorem real_eval (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (x u v : ℝ) :
    (flatConnection ℝ).hessian f x u v = deriv (deriv f) x * (u * v) := by
  change fderiv ℝ (fderiv ℝ f) x u v = deriv (deriv f) x * (u * v)
  let L : ℝ → (ℝ →L[ℝ] ℝ) := fderiv ℝ f
  let B : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := fderiv ℝ L x
  have hf : ContDiff ℝ ∞ f := f.contMDiff.contDiff
  have hLd : DifferentiableAt ℝ L x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hdiff : HasFDerivAt (fun y : ℝ => (L y) 1) (B.flip 1) x := by
    have h := hLd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x)
    simpa [B] using h
  have hfun : (fun y : ℝ => (L y) 1) = deriv f := by
    funext y
    simp [L]
  rw [hfun] at hdiff
  have h11 : B 1 1 = deriv (deriv f) x := by
    have h := congrArg (fun T : ℝ →L[ℝ] ℝ => T 1) hdiff.fderiv
    rw [fderiv_apply_one_eq_deriv, ContinuousLinearMap.flip_apply] at h
    exact h.symm
  have hscale : B u v = B 1 1 * (u * v) := by
    have hBu : B u = u • B 1 := by
      simpa using map_smul B u (1 : ℝ)
    have hB1 : (B 1) v = v * (B 1 1) := by
      simpa using map_smul (B 1) v (1 : ℝ)
    rw [hBu, smul_apply, hB1, smul_eq_mul]
    ring
  rw [hscale, h11]

end LineConnection

set_option backward.isDefEq.respectTransparency false in
/-- Smoothness of the correction section `x ↦ Γ x • (deriv f x • mul)`. -/
private lemma contMDiff_lineCorrection (Γ : ℝ → ℝ) (hΓ : ContDiff ℝ ∞ Γ)
    (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) ∞
      fun x : ℝ ↦ Bundle.TotalSpace.mk' (ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
        (E := fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ) x
        (Γ x • (deriv f x • ContinuousLinearMap.mul ℝ ℝ)) := by
  have hf : ContDiff ℝ ∞ f := f.contMDiff.contDiff
  have hderiv : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have h2 : ContDiff ℝ ∞ (fun x : ℝ ↦ Γ x • (deriv f x • ContinuousLinearMap.mul ℝ ℝ)) :=
    hΓ.smul (hderiv.smul_const (ContinuousLinearMap.mul ℝ ℝ))
  intro x
  rw [Bundle.contMDiffAt_section]
  convert! h2.contMDiff.contMDiffAt (x := x)
  ext
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]

set_option backward.isDefEq.respectTransparency false in
/-- The scalar correction section for a smooth `Γ` and a smooth function `f`. -/
private noncomputable def lineCorrectionFun (Γ : ℝ → ℝ) (hΓ : ContDiff ℝ ∞ Γ)
    (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) : SmoothBilinearForm 𝓘(ℝ, ℝ) ℝ :=
  ⟨fun x ↦ Γ x • (deriv f x • ContinuousLinearMap.mul ℝ ℝ),
    contMDiff_lineCorrection Γ hΓ f⟩

private lemma lineCorrectionFun_apply (Γ : ℝ → ℝ) (hΓ : ContDiff ℝ ∞ Γ)
    (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (x : ℝ) :
    lineCorrectionFun Γ hΓ f x = Γ x • (deriv f x • ContinuousLinearMap.mul ℝ ℝ) := rfl

/-- The linear correction to the flat connection associated with `Γ`. -/
private noncomputable def lineCorrection (Γ : ℝ → ℝ) (hΓ : ContDiff ℝ ∞ Γ) :
    C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ →ₗ[ℝ] SmoothBilinearForm 𝓘(ℝ, ℝ) ℝ where
  toFun := lineCorrectionFun Γ hΓ
  map_add' := by
    intro f g
    apply ContMDiffSection.ext
    intro x
    rw [lineCorrectionFun_apply, ContMDiffSection.coe_add, Pi.add_apply,
      lineCorrectionFun_apply, lineCorrectionFun_apply]
    have hf : DifferentiableAt ℝ f x := (f.contMDiff.contDiff.differentiable (by simp)) x
    have hg : DifferentiableAt ℝ g x := (g.contMDiff.contDiff.differentiable (by simp)) x
    rw [ContMDiffMap.coe_add, deriv_add hf hg]
    rw [add_smul, smul_add]
    rfl
  map_smul' := by
    intro c f
    apply ContMDiffSection.ext
    intro x
    rw [lineCorrectionFun_apply, ContMDiffSection.coe_smul, Pi.smul_apply, lineCorrectionFun_apply]
    have hf : DifferentiableAt ℝ f x := (f.contMDiff.contDiff.differentiable (by simp)) x
    rw [ContMDiffMap.coe_smul, deriv_const_smul c hf]
    calc
      Γ x • ((c • deriv f x) • ContinuousLinearMap.mul ℝ ℝ)
          = (Γ x * (c * deriv f x)) • ContinuousLinearMap.mul ℝ ℝ := by
            rw [smul_eq_mul, smul_smul]
      _ = (c * (Γ x * deriv f x)) • ContinuousLinearMap.mul ℝ ℝ := by
            rw [show Γ x * (c * deriv f x) = c * (Γ x * deriv f x) by ring]
      _ = c • (Γ x • (deriv f x • ContinuousLinearMap.mul ℝ ℝ)) := by
            simp only [smul_smul]

private lemma lineCorrection_apply_apply (Γ : ℝ → ℝ) (hΓ : ContDiff ℝ ∞ Γ)
    (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (x u v : ℝ) :
    lineCorrection Γ hΓ f x u v = (Γ x * deriv f x) * (u * v) := by
  change (Γ x • (deriv f x • ContinuousLinearMap.mul ℝ ℝ)) u v = _
  simp only [smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]
  ring

private lemma lineCorrection_mul_self (Γ : ℝ → ℝ) (hΓ : ContDiff ℝ ∞ Γ)
    (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (x u v : ℝ) :
    lineCorrection Γ hΓ (f * f) x u v = 2 * f x * lineCorrection Γ hΓ f x u v := by
  rw [lineCorrection_apply_apply, lineCorrection_apply_apply]
  have hf : DifferentiableAt ℝ f x := (f.contMDiff.contDiff.differentiable (by simp)) x
  have hderiv : deriv (f * f) x = 2 * f x * deriv f x := by
    rw [ContMDiffMap.coe_mul, deriv_mul hf hf]
    ring
  rw [hderiv]
  ring

private lemma sub_hessian_apply (Γ : ℝ → ℝ) (hΓ : ContDiff ℝ ∞ Γ)
    (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (x u v : ℝ) :
    ((flatConnection ℝ).hessian - lineCorrection Γ hΓ) f x u v =
      (flatConnection ℝ).hessian f x u v - lineCorrection Γ hΓ f x u v := by
  simp only [LinearMap.sub_apply, ContMDiffSection.coe_sub, Pi.sub_apply]
  rfl

private lemma hessian_lineFormula (Γ : ℝ → ℝ) (hΓ : ContDiff ℝ ∞ Γ)
    (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (x u v : ℝ) :
    ((flatConnection ℝ).hessian - lineCorrection Γ hΓ) f x u v =
      (deriv (deriv f) x - Γ x * deriv f x) * (u * v) := by
  rw [sub_hessian_apply, LineConnection.real_eval, lineCorrection_apply_apply, sub_mul]

/-- The connection on `ℝ` associated with `Γ`. -/
private noncomputable def lineHessian (Γ : ℝ → ℝ) (hΓ : ContDiff ℝ ∞ Γ) :
    HessianConnection 𝓘(ℝ, ℝ) ℝ where
  hessian := (flatConnection ℝ).hessian - lineCorrection Γ hΓ
  symm := by
    intro f x u v
    let u' : ℝ := u
    let v' : ℝ := v
    change ((flatConnection ℝ).hessian - lineCorrection Γ hΓ) f x u' v' =
      ((flatConnection ℝ).hessian - lineCorrection Γ hΓ) f x v' u'
    rw [hessian_lineFormula Γ hΓ f x u' v', hessian_lineFormula Γ hΓ f x v' u']
    ring
  hessian_mul_self := by
    intro f x u v
    let u' : ℝ := u
    let v' : ℝ := v
    change ((flatConnection ℝ).hessian - lineCorrection Γ hΓ) (f * f) x u' v' =
      2 * f x * (((flatConnection ℝ).hessian - lineCorrection Γ hΓ) f x u' v') +
        2 * (mvfderiv 𝓘(ℝ, ℝ) f x u' * mvfderiv 𝓘(ℝ, ℝ) f x v')
    have hflat := (flatConnection ℝ).hessian_mul_self f x u' v'
    have hcorr := lineCorrection_mul_self Γ hΓ f x u' v'
    rw [sub_hessian_apply, sub_hessian_apply, hflat, hcorr]
    ring

/-- Check of `HessianConnection` on the line: for every smooth function `Γ` there is exactly one
connection on `ℝ` with `∇f(u, v) = (f'' - Γ f') u v`. So a connection on `ℝ` can differ from
`flatConnection ℝ`, although its curvature is zero. -/
theorem existsUnique_hessianConnection_real {Γ : ℝ → ℝ} (hΓ : ContDiff ℝ ∞ Γ) :
    ∃! D : HessianConnection 𝓘(ℝ, ℝ) ℝ, ∀ (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (x u v : ℝ),
      D.hessian f x u v = (deriv (deriv f) x - Γ x * deriv f x) * (u * v) := by
  refine ⟨lineHessian Γ hΓ, ?_, ?_⟩
  · intro f x u v
    exact hessian_lineFormula Γ hΓ f x u v
  · intro D' hD'
    apply HessianConnection.ext
    apply LinearMap.ext
    intro f
    apply ContMDiffSection.ext
    intro x
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    let u' : ℝ := u
    let v' : ℝ := v
    change D'.hessian f x u' v' =
      ((flatConnection ℝ).hessian - lineCorrection Γ hΓ) f x u' v'
    rw [hD' f x u' v', hessian_lineFormula Γ hΓ f x u' v']

end Kallenberg.Internal.StochasticGeometry
