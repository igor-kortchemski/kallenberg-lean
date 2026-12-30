/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.RestrictConnection
public import Kallenberg.Internal.StochasticGeometry.StraightLines
public import Kallenberg.Internal.StochasticGeometry.LineConnection

/-! # Auxiliary results: Why complete curves do not suffice

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.GeodesicsAndConvexity`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

private lemma isGeodesicOn_subtypeVal (U : TopologicalSpace.Opens ℝ)
    (D : HessianConnection 𝓘(ℝ, ℝ) U)
    (hD : IsAffineMap D (flatConnection ℝ) ⟨((↑) : U → ℝ), contMDiff_subtype_val⟩)
    (γ : ℝ → U) (hγ : IsGeodesicOn D γ Set.univ) :
    IsGeodesicOn (flatConnection ℝ) (fun t ↦ (γ t : ℝ)) Set.univ := by
  let i : C^∞⟮𝓘(ℝ, ℝ), U; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨((↑) : U → ℝ), contMDiff_subtype_val⟩
  have hDi : IsAffineMap D (flatConnection ℝ) i := hD
  have hγsmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ γ :=
    contMDiffOn_univ.mp hγ.2.2.1
  let Γ : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), U⟯ := ⟨γ, hγsmooth⟩
  have hγaff : IsAffineMap (flatConnection ℝ) D Γ :=
    (isAffineMapOn_univ_iff (flatConnection ℝ) D Γ).mp hγ.2.2
  have hcomp : IsAffineMap (flatConnection ℝ) (flatConnection ℝ) (i.comp Γ) := by
    intro F x
    rw [show F.comp (i.comp Γ) = (F.comp i).comp Γ from rfl, hγaff]
    have hDiF : (fun y ↦ D.hessian (F.comp i) y) =
        (fun y ↦ pullbackBilinearForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) i
          (fun z ↦ (flatConnection ℝ).hessian F z) y) := by
      funext y
      exact hDi F y
    rw [hDiF]
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    simp only [pullbackBilinearForm, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.precomp_apply]
    have hderiv (w : TangentSpace 𝓘(ℝ, ℝ) x) :
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (i.comp Γ) x w =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) i (Γ x)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Γ x w) := by
      exact mfderiv_comp_apply x
        (i.contMDiff.mdifferentiableAt (by simp))
        (Γ.contMDiff.mdifferentiableAt (by simp)) w
    rw [hderiv u, hderiv v]
    rfl
  exact ⟨isOpen_univ, Set.ordConnected_univ,
    (isAffineMapOn_univ_iff (flatConnection ℝ) (flatConnection ℝ) (i.comp Γ)).mpr hcomp⟩

private lemma deriv_neg_mul_self (x : ℝ) :
    deriv (deriv fun y : ℝ ↦ -y * y) x = -2 := by
  have hfirst : (deriv fun y : ℝ ↦ -y * y) = fun y ↦ -2 * y := by
    funext y
    have h : HasDerivAt (fun z : ℝ ↦ -z * z) (-2 * y) y := by
      convert (hasDerivAt_id y).neg.mul (hasDerivAt_id y) using 1
      · ext z
        rfl
      · simp only [id_eq, Pi.neg_apply, neg_mul, one_mul, mul_one]
        ring
    exact h.deriv
  rw [hfirst]
  have h : HasDerivAt (fun y : ℝ ↦ -2 * y) (-2) x := by
    convert (hasDerivAt_id x).const_mul (-2 : ℝ) using 1 <;> norm_num
  exact h.deriv

/-- A counterexample for [kallenberg2021], Theorem 35.13 (ii), with only the geodesics defined on
all of `ℝ`. There are a connection on the interval `(0, 1)` and a smooth function `f` that is not
convex, such that `f ∘ γ` is convex on `ℝ` for every geodesic `γ` defined on `ℝ`. Take the flat
connection and `f(x) = -x²`: these geodesics are constant, as they are bounded and of the form
`a + c t`. -/
theorem exists_forall_isGeodesicOn_univ_convexOn_not_isConvex :
    ∃ (D : HessianConnection 𝓘(ℝ, ℝ) (⟨Set.Ioo 0 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
      (f : C^∞⟮𝓘(ℝ, ℝ), (⟨Set.Ioo 0 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ); ℝ⟯),
      (∀ γ, IsGeodesicOn D γ Set.univ → ConvexOn ℝ Set.univ fun t ↦ f (γ t)) ∧ ¬ D.IsConvex f := by
  let U : TopologicalSpace.Opens ℝ := ⟨Set.Ioo 0 1, isOpen_Ioo⟩
  obtain ⟨D, hD, -⟩ := existsUnique_isAffineMap_subtypeVal (flatConnection ℝ) U
  let i : C^∞⟮𝓘(ℝ, ℝ), U; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨((↑) : U → ℝ), contMDiff_subtype_val⟩
  let g : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ :=
    ⟨fun x : ℝ ↦ -x * x, (contDiff_id.neg.mul contDiff_id).contMDiff⟩
  let f : C^∞⟮𝓘(ℝ, ℝ), U; ℝ⟯ := g.comp i
  refine ⟨D, f, ?_, ?_⟩
  · intro γ hγ
    have hγline : IsGeodesicOn (flatConnection ℝ) (fun t ↦ (γ t : ℝ)) Set.univ :=
      isGeodesicOn_subtypeVal U D hD γ hγ
    obtain ⟨a, c, hline⟩ :=
      (isGeodesicOn_flatConnection_iff isOpen_univ Set.ordConnected_univ
        (fun t ↦ (γ t : ℝ))).mp hγline
    have hc : c = 0 := by
      by_contra hc
      have hzero : (γ (-a / c) : ℝ) = 0 := by
        rw [hline (-a / c) (Set.mem_univ _)]
        simp only [smul_eq_mul]
        field_simp
        ring
      exact (γ (-a / c)).property.1.ne' hzero
    have hconst (t : ℝ) : (γ t : ℝ) = (γ 0 : ℝ) := by
      rw [hline t (Set.mem_univ _), hline 0 (Set.mem_univ _), hc]
      simp
    have hfun : (fun t ↦ f (γ t)) = fun _ ↦ f (γ 0) := by
      funext t
      exact congrArg f (Subtype.ext (hconst t))
    rw [hfun]
    exact convexOn_const _ convex_univ
  · intro hconvex
    let x : U := ⟨1 / 2, by norm_num [U]⟩
    obtain ⟨u, hu⟩ := RestrictConnection.mfderiv_subtype_val_surjective U x
      (1 : TangentSpace 𝓘(ℝ, ℝ) (x : ℝ))
    have hui : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) i x u = 1 := hu
    have heval : D.hessian f x u u = (flatConnection ℝ).hessian g (i x) 1 1 := by
      have h := congrArg
        (fun B : TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ ↦ B u u)
        (hD g x)
      simpa only [f, i, pullbackBilinearForm, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.precomp_apply, ContMDiffMap.comp_apply, hui] using h
    have hderiv : deriv (deriv (g : ℝ → ℝ)) (i x) = -2 := by
      change deriv (deriv fun y : ℝ ↦ -y * y) (i x) = -2
      exact deriv_neg_mul_self _
    have hflat : (flatConnection ℝ).hessian g (i x) 1 1 = -2 := by
      calc
        (flatConnection ℝ).hessian g (i x) 1 1 =
            deriv (deriv (g : ℝ → ℝ)) (i x) * ((1 : ℝ) * 1) :=
          LineConnection.real_eval g (i x) 1 1
        _ = -2 := by rw [hderiv]; norm_num
    rw [hflat] at heval
    have hnonneg := hconvex x u
    rw [heval] at hnonneg
    norm_num at hnonneg

end Kallenberg.Internal.StochasticGeometry
