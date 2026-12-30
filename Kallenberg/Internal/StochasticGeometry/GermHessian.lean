/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.CoordinateDefinitions

/-! # Auxiliary results: Product rule and locality

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldFoundations`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Derivatives of two functions that agree near a point agree at that point. -/
private lemma mvfderiv_congr_of_eventuallyEq {f₁ f₂ : S → ℝ} {x : S}
    (h : f₁ =ᶠ[𝓝 x] f₂) : mvfderiv I f₁ x = mvfderiv I f₂ x := by
  rw [mvfderiv, mvfderiv, h.mfderiv_eq]
  ext v
  rfl

section Mul

variable [IsManifold I ∞ S]

/-- Product rule for a Hessian connection: `∇(fg) = f ∇g + g ∇f + df ⊗ dg + dg ⊗ df`. -/
theorem GermHessian.mul (D : HessianConnection I S) (f g : C^∞⟮I, S; ℝ⟯) (x : S)
    (u v : TangentSpace I x) :
    D.hessian (f * g) x u v =
      f x * D.hessian g x u v + g x * D.hessian f x u v +
        (mvfderiv I f x u * mvfderiv I g x v + mvfderiv I f x v * mvfderiv I g x u) := by
  let H : C^∞⟮I, S; ℝ⟯ →ₗ[ℝ] ℝ :=
    { toFun := fun h => D.hessian h x u v
      map_add' := by intro h₁ h₂; simp [map_add]
      map_smul' := by intro r h; simp [map_smul] }
  have hsquare : ∀ h : C^∞⟮I, S; ℝ⟯,
      H (h * h) = 2 * h x * H h + 2 * (mvfderiv I h x u * mvfderiv I h x v) := by
    intro h
    simpa [H] using D.hessian_mul_self h x u v
  have hmd_f : MDifferentiableAt I 𝓘(ℝ, ℝ) (f : S → ℝ) x :=
    f.contMDiff.mdifferentiableAt (by decide)
  have hmd_g : MDifferentiableAt I 𝓘(ℝ, ℝ) (g : S → ℝ) x :=
    g.contMDiff.mdifferentiableAt (by decide)
  have hmv_fg : mvfderiv I (⇑(f + g) : S → ℝ) x = mvfderiv I f x + mvfderiv I g x := by
    simpa using mvfderiv_add (I := I) (F := ℝ) hmd_f hmd_g
  have hfg_x : (f + g) x = f x + g x := rfl
  have hpq : H ((f + g) * (f + g)) = H (f * f) + (2:ℝ) * H (f * g) + H (g * g) := by
    have hfun : (f + g) * (f + g) = f * f + (2:ℝ) • (f * g) + g * g := by
      ext y
      simp
      ring
    rw [hfun, map_add, map_add, map_smul]
    simp [smul_eq_mul]
  have hsq_fg : H ((f + g) * (f + g)) =
      2 * (f x + g x) * (H f + H g) +
        2 * ((mvfderiv I f x u + mvfderiv I g x u) *
          (mvfderiv I f x v + mvfderiv I g x v)) := by
    rw [hsquare (f + g), map_add H f g, hfg_x]
    have hmu := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L u) hmv_fg
    have hmv := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L v) hmv_fg
    simp only [add_apply] at hmu hmv
    rw [hmu, hmv]
  have hEq : H (f * f) + (2:ℝ) * H (f * g) + H (g * g) =
      2 * (f x + g x) * (H f + H g) +
        2 * ((mvfderiv I f x u + mvfderiv I g x u) *
          (mvfderiv I f x v + mvfderiv I g x v)) := by
    rw [← hpq, hsq_fg]
  rw [hsquare f, hsquare g] at hEq
  have hval : H (f * g) =
      f x * H g + g x * H f +
        (mvfderiv I f x u * mvfderiv I g x v + mvfderiv I f x v * mvfderiv I g x u) := by
    linear_combination (1/2 : ℝ) * hEq
  exact hval

end Mul

section Congr

variable [IsManifold I ∞ S] [FiniteDimensional ℝ E] [T2Space S]

/-- Check of `HessianConnection`: the form `∇f` at `x` depends only on `f` near `x`. -/
theorem HessianConnection_hessian_congr (D : HessianConnection I S) {f g : C^∞⟮I, S; ℝ⟯} {x : S}
    (h : ∀ᶠ y in 𝓝 x, f y = g y) : D.hessian f x = D.hessian g x := by
  have hU : {y : S | f y = g y} ∈ 𝓝 x := h
  obtain ⟨bump, -, hbump_sub⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp hU
  let b : C^∞⟮I, S; ℝ⟯ := ⟨bump, bump.contMDiff⟩
  have hprod : b * (f - g) = 0 := by
    ext y
    change bump y * ((f - g) y) = 0
    have hsub : (f - g) y = f y - g y := rfl
    rw [hsub]
    by_cases hy : bump y = 0
    · simp [hy]
    · have hyts : y ∈ tsupport bump := subset_tsupport bump hy
      have hfg : f y = g y := hbump_sub hyts
      simp [hfg]
  have hbderiv : mvfderiv I (b : S → ℝ) x = 0 := by
    have hev : (b : S → ℝ) =ᶠ[𝓝 x] (fun _ : S => (1 : ℝ)) := by
      filter_upwards [bump.eventuallyEq_one] with y hy
      simpa [b] using hy
    rw [mvfderiv_congr_of_eventuallyEq hev]
    exact mvfderiv_const 1
  ext u v
  have hmul := GermHessian.mul D b (f - g) x u v
  have hprod_eval : D.hessian (b * (f - g)) x u v = 0 := by
    rw [hprod, map_zero]
    simp
  rw [hmul] at hprod_eval
  have hbx : b x = 1 := bump.eq_one
  have hfgx : (f - g) x = 0 := by
    simp [h.self_of_nhds]
  rw [hbx, hfgx, hbderiv] at hprod_eval
  simp at hprod_eval
  exact sub_eq_zero.mp hprod_eval

end Congr

end Kallenberg.Internal.StochasticGeometry
