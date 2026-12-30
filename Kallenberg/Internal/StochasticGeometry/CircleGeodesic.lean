/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.CircleVersions
public import Kallenberg.Internal.StochasticGeometry.GeodesicFlow
public import Kallenberg.Internal.StochasticGeometry.RetractionHessian
public import Kallenberg.Internal.StochasticGeometry.RetractionJet
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Uniform rotations

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.TangentProjections`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-- A point of the unit circle, as a vector of `ℂ`, is orthogonal to the tangent space at this
point. -/
theorem CircleGeodesic.coe_mem_orthogonal (x : Circle) :
    (x : ℂ) ∈ (embeddedTangentSpace (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x)ᗮ := by
  have := finrank_real_complex_fact'
  have h : embeddedTangentSpace (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x = (ℝ ∙ (x : ℂ))ᗮ := by
    rw [embeddedTangentSpace, show (fun z : Circle ↦ (z : ℂ)) = Subtype.val from rfl]
    exact range_mvfderiv_subtypeVal (E := ℂ) (n := 1) x
  rw [h]
  exact Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self _)

/-- The curve `s ↦ e^{is}` in `ℂ` has the derivative `i e^{is}`. -/
theorem CircleGeodesic.hasDerivAt_coe_exp (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (Circle.exp r : ℂ)) (Complex.I * (Circle.exp s : ℂ)) s := by
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ (z : ℂ)) := isManifold_circle.2.2.2.2.isImmersion.contMDiff
  have h := CircleVersions.hasDerivAt_comp_exp (r := s) (hc.contMDiffAt.mdifferentiableAt (by simp))
  rwa [CircleVersions.mvfderiv_coe_velocity] at h

/-- For the connection induced on the circle by `ℂ`, the second derivative of a smooth function
along `s ↦ e^{is}` is its Hessian on the velocity. -/
theorem CircleGeodesic.unit {U : Set ℂ} {π : ℂ → Circle} (hπ : IsOrthogonalRetractionOn (𝓡 1) (fun z : Circle ↦ (z : ℂ)) U π)
    {D : HessianConnection (𝓡 1) Circle} (hD : D.IsInducedByEmbedding (fun z : Circle ↦ (z : ℂ)) π) (f : C^∞⟮𝓡 1, Circle; ℝ⟯) (s : ℝ) :
    deriv (deriv fun r : ℝ ↦ f (Circle.exp r)) s =
      D.hessian f (Circle.exp s) (CircleVersions.velocity s) (CircleVersions.velocity s) := by
  let g : ℂ → ℝ := fun y ↦ f (π y)
  have hg : ∀ x : Circle, ContDiffAt ℝ ∞ g (x : ℂ) := RetractionHessian.contDiffAt_comp hπ f
  have hr := CircleGeodesic.hasDerivAt_coe_exp
  have h1 : (deriv fun r : ℝ ↦ f (Circle.exp r)) =
      fun r : ℝ ↦ fderiv ℝ g (Circle.exp r : ℂ) (Complex.I * (Circle.exp r : ℂ)) := by
    funext r
    have h := ((hg (Circle.exp r)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r (hr r)
    rw [← h.deriv]
    refine congrArg (fun q : ℝ → ℝ ↦ deriv q r) (funext fun q ↦ ?_)
    exact congrArg f (hπ.apply_embedding (Circle.exp q)).symm
  have h2 : HasDerivAt (fun r : ℝ ↦ fderiv ℝ g (Circle.exp r : ℂ))
      (fderiv ℝ (fderiv ℝ g) (Circle.exp s : ℂ) (Complex.I * (Circle.exp s : ℂ))) s :=
    (((hg (Circle.exp s)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hr s)
  have h3 : HasDerivAt (fun r : ℝ ↦ Complex.I * (Circle.exp r : ℂ)) (-(Circle.exp s : ℂ)) s := by
    have h := (hr s).const_mul Complex.I
    rwa [← mul_assoc, Complex.I_mul_I, neg_one_mul] at h
  have h4 : fderiv ℝ g (Circle.exp s : ℂ) (Circle.exp s : ℂ) = 0 :=
    RetractionHessian.fderiv_comp_normal isManifold_circle.2.2.2.2 hπ f (Circle.exp s) (CircleGeodesic.coe_mem_orthogonal _)
  rw [h1, (h2.clm_apply h3).deriv, map_neg, h4, neg_zero, add_zero, hD f, CircleVersions.mvfderiv_coe_velocity]

/-- The velocity of the uniform rotation `t ↦ e^{i(at + c)}` is `a` times the velocity of
`s ↦ e^{is}` at `at + c`. -/
theorem CircleGeodesic.mfderiv_rotation (a c t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ ↦ Circle.exp (a * t + c)) t (1 : ℝ) = a • CircleVersions.velocity (a * t + c) := by
  have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (a * t + c) :=
    (contMDiff_circleExp (m := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hl : HasDerivAt (fun t : ℝ ↦ a * t + c) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const c
  have h := (he.hasMFDerivAt.comp t hl.hasFDerivAt.hasMFDerivAt).mfderiv
  let L : ℝ →L[ℝ] TangentSpace (𝓡 1) (Circle.exp (a * t + c)) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (a * t + c)
  have h1 : L ((1 : ℝ) • a) = a • L 1 := by
    rw [← map_smul, smul_eq_mul, smul_eq_mul, one_mul, mul_one]
  exact (congrArg (fun T : ℝ →L[ℝ] TangentSpace (𝓡 1) (Circle.exp (a * t + c)) ↦ T 1) h).trans h1

/-- Check of `IsGeodesicOn` on the circle: for the connection induced by `ℂ`, the uniform rotations
are geodesics. -/
theorem isGeodesicOn_circle {U : Set ℂ} {π : ℂ → Circle} (hπ : IsOrthogonalRetractionOn (𝓡 1) (fun z : Circle ↦ (z : ℂ)) U π)
    {D : HessianConnection (𝓡 1) Circle} (hD : D.IsInducedByEmbedding (fun z : Circle ↦ (z : ℂ)) π) (a c : ℝ) :
    IsGeodesicOn D (fun t ↦ Circle.exp (a * t + c)) Set.univ := by
  have hs : ContDiff ℝ ∞ fun t : ℝ ↦ a * t + c := (contDiff_const.mul contDiff_id).add contDiff_const
  refine (GeodesicFlow.openAffine D isOpen_univ Set.ordConnected_univ).2
    ⟨((contMDiff_circleExp (m := ∞)).comp hs.contMDiff).contMDiffOn, fun t _ f ↦ ?_⟩
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ a * t + c) a t := fun t ↦ by
    simpa using ((hasDerivAt_id t).const_mul a).add_const c
  have hf := CircleVersions.contDiff_comp_exp f
  have hf' : ContDiff ℝ ∞ (deriv fun r : ℝ ↦ f (Circle.exp r)) := (contDiff_infty_iff_deriv.1 hf).2
  have h1 : (deriv fun t : ℝ ↦ f (Circle.exp (a * t + c))) = fun t ↦ deriv (fun r : ℝ ↦ f (Circle.exp r)) (a * t + c) * a :=
    funext fun t ↦ by
      have h := ((hf.differentiable (by simp) (a * t + c)).hasDerivAt.comp t (hl t)).deriv
      exact h
  have h2 := (((hf'.differentiable (by simp) (a * t + c)).hasDerivAt.comp t (hl t)).mul_const a).deriv
  let B : TangentSpace (𝓡 1) (Circle.exp (a * t + c)) →L[ℝ] TangentSpace (𝓡 1) (Circle.exp (a * t + c)) →L[ℝ] ℝ :=
    D.hessian f (Circle.exp (a * t + c))
  have h3 : ∀ v, B (a • v) (a • v) = B v v * a * a := fun v ↦ by
    rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  rw [h1, CircleGeodesic.mfderiv_rotation]
  refine h2.trans (Eq.trans ?_ (h3 _).symm)
  rw [CircleGeodesic.unit hπ hD f]

end Kallenberg.Internal.StochasticGeometry
