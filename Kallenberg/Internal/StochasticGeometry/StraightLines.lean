/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ConnectionCalculus
public import Kallenberg.Internal.StochasticGeometry.FlatConvexity
public import Kallenberg.Internal.StochasticGeometry.LineConnection
public import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # Auxiliary results: Affine curves in normed spaces

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ConnectionChecks`. -/

@[expose] public section

open Filter Set Manifold
open scoped Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-- The flat Hessian of a continuous linear functional vanishes. -/
private lemma hessian_continuousLinearMap_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ℓ : F →L[ℝ] ℝ) (y : F) :
    (flatConnection F).hessian (⟨ℓ, ℓ.contMDiff⟩ : C^∞⟮𝓘(ℝ, F), F; ℝ⟯) y = 0 := by
  ext u v
  change (fderiv ℝ (fderiv ℝ (⇑ℓ)) y) u v = 0
  have h1 : fderiv ℝ (⇑ℓ) = fun _ => ℓ := by
    funext z
    exact ContinuousLinearMap.fderiv ℓ (x := z)
  have h2 : fderiv ℝ (fderiv ℝ (⇑ℓ)) y = 0 := by
    rw [h1]
    exact fderiv_const_apply ℓ
  rw [h2]
  rfl

/-- The derivative of an affine line in a normed space is the linear map `s ↦ s • c`. -/
private lemma fderiv_affine_curve {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a c : F) (t : ℝ) :
    fderiv ℝ (fun s : ℝ => a + s • c) t = ContinuousLinearMap.toSpanSingleton ℝ c := by
  have hder : (ContinuousLinearMap.id ℝ ℝ).smulRight c = ContinuousLinearMap.toSpanSingleton ℝ c := by
    apply ContinuousLinearMap.ext
    intro u
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  have h1 : HasFDerivAt (fun s : ℝ => s • c) ((ContinuousLinearMap.id ℝ ℝ).smulRight c) t :=
    (hasFDerivAt_id t).smul_const c
  rw [hder] at h1
  have h : HasFDerivAt (fun s : ℝ => a + s • c) (ContinuousLinearMap.toSpanSingleton ℝ c) t := by
    simpa using h1.const_add a
  exact h.fderiv

/-- The manifold derivative of an affine line in a normed space is `s ↦ s • c`. -/
private lemma mfderiv_affine_curve {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a c : F) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun s : ℝ => a + s • c) t =
      ContinuousLinearMap.toSpanSingleton ℝ c := by
  rw [mfderiv_eq_fderiv, fderiv_affine_curve]
  apply ContinuousLinearMap.ext
  intro u
  let u' : ℝ := u
  change (NormedSpace.fromTangentSpace (a + t • c)).symm (u' • c) = u' • c
  rfl

/-- The manifold derivative of a curve that locally follows an affine line is `s ↦ s • c`. -/
private lemma mfderiv_affine_curve_eventually {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a c : F} {γ : ℝ → F} {J : Set ℝ} (hJ : IsOpen J) (hγ : ∀ t ∈ J, γ t = a + t • c)
    {x : ℝ} (hx : x ∈ J) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ x = ContinuousLinearMap.toSpanSingleton ℝ c := by
  have hγ_event : γ =ᶠ[𝓝 x] fun s : ℝ => a + s • c := by
    filter_upwards [hJ.mem_nhds hx] with s hs
    exact hγ s hs
  have heq : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ x =
      (tangentSpaceCast 𝓘(ℝ, F) (a + x • c) (γ x)).toContinuousLinearMap ∘SL
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun s : ℝ => a + s • c) x :=
    Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, F)) hγ_event
  rw [heq]
  have hL := mfderiv_affine_curve (F := F) (a := a) (c := c) (t := x)
  rw [hL]
  apply ContinuousLinearMap.ext
  intro u
  let u' : ℝ := u
  change (tangentSpaceCast 𝓘(ℝ, F) (a + x • c) (γ x)).toContinuousLinearMap (u' • c) = u' • c
  rfl

/-- The flat Hessian applied to tangent vectors is the second Fréchet derivative applied to their
images under the canonical identification of the tangent space with the ambient space. -/
private lemma flatConnection_hessian_fromTangentSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : C^∞⟮𝓘(ℝ, F), F; ℝ⟯) (y : F) (v w : TangentSpace 𝓘(ℝ, F) y) :
    (flatConnection F).hessian f y v w =
      fderiv ℝ (fderiv ℝ (f : F → ℝ)) y
        (NormedSpace.fromTangentSpace y v) (NormedSpace.fromTangentSpace y w) := by
  change fderiv ℝ (fderiv ℝ (f : F → ℝ)) y
      (NormedSpace.fromTangentSpace y v) (NormedSpace.fromTangentSpace y w) = _
  rfl

/-- The pull-back of a bilinear form by a curve, evaluated on tangent vectors. -/
private lemma pullbackBilinearForm_apply_real {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : ℝ → F)
    (b : ∀ y : F, TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace 𝓘(ℝ, F) y →L[ℝ] ℝ)
    (x : ℝ) (u v : TangentSpace 𝓘(ℝ, ℝ) x) :
    pullbackBilinearForm 𝓘(ℝ, ℝ) 𝓘(ℝ, F) φ b x u v =
      b (φ x) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) φ x u) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) φ x v) := by
  simp [pullbackBilinearForm]

/-- Check of `IsGeodesicOn`: for the flat connection the geodesics on an open interval are the
uniform motions on straight lines. -/
theorem isGeodesicOn_flatConnection_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {J : Set ℝ} (hJ : IsOpen J) (hJ' : J.OrdConnected)
    (γ : ℝ → F) : IsGeodesicOn (flatConnection F) γ J ↔ ∃ a c : F, ∀ t ∈ J, γ t = a + t • c := by
  constructor
  · intro hgeo
    by_cases hne : J.Nonempty
    · rcases hne with ⟨t₀, ht₀⟩
      have hAff : IsAffineMapOn (flatConnection ℝ) (flatConnection F) γ J := hgeo.2.2
      have hγ_cont : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ γ J := hAff.1
      have hγ_diff : ContDiffOn ℝ ∞ γ J := contMDiffOn_iff_contDiffOn.mp hγ_cont
      have hJ_pre : IsPreconnected J := hJ'.convex.isPreconnected
      have hγ_at : DifferentiableAt ℝ γ t₀ :=
        (hγ_diff.differentiableOn (by simp)).differentiableAt (hJ.mem_nhds ht₀)
      have hγ_deriv : HasDerivAt γ (deriv γ t₀) t₀ := hγ_at.hasDerivAt
      have hsecond : ∀ (ℓ : F →L[ℝ] ℝ), ∀ t ∈ J,
          deriv (deriv (fun s : ℝ => ℓ (γ s))) t = 0 := by
        intro ℓ t ht
        have hφ_contMDiff : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => ℓ (γ s)) J := by
          have h := ℓ.contMDiff.comp_contMDiffOn hγ_cont
          simpa [Function.comp_def] using h
        obtain ⟨g, hg⟩ := exists_contMDiffMap_eventuallyEq 𝓘(ℝ, ℝ) hJ hφ_contMDiff ht
        let fℓ : C^∞⟮𝓘(ℝ, F), F; ℝ⟯ := ⟨ℓ, ℓ.contMDiff⟩
        let oneT : TangentSpace 𝓘(ℝ, ℝ) t := (NormedSpace.fromTangentSpace t).symm (1 : ℝ)
        have hAffEq := hAff.2 fℓ g t ht hg
        have h11 := congrArg (fun B : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] ℝ =>
          B oneT oneT) hAffEq
        have hLHS : (flatConnection ℝ).hessian g t oneT oneT = deriv (deriv g) t := by
          change (flatConnection ℝ).hessian g t (1 : ℝ) 1 = deriv (deriv g) t
          calc
            (flatConnection ℝ).hessian g t (1 : ℝ) 1
                = deriv (deriv g) t * (1 * 1) := LineConnection.real_eval g t 1 1
            _ = deriv (deriv g) t := by norm_num
        have hRHS : (pullbackBilinearForm 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ
            (fun y => (flatConnection F).hessian fℓ y) t) oneT oneT = 0 := by
          rw [pullbackBilinearForm_apply_real]
          have hzero : (flatConnection F).hessian fℓ (γ t) = 0 :=
            hessian_continuousLinearMap_eq_zero ℓ (γ t)
          rw [hzero]
          rfl
        have hz_g : deriv (deriv g) t = 0 := by
          rw [← hLHS, h11, hRHS]
        have hz_φ : deriv (deriv (fun s : ℝ => ℓ (γ s))) t = 0 := by
          have hgE : g =ᶠ[𝓝 t] fun s : ℝ => ℓ (γ s) := hg
          have heq : deriv (deriv g) =ᶠ[𝓝 t]
              deriv (deriv (fun s : ℝ => ℓ (γ s))) := hgE.deriv.deriv
          rw [← heq.eq_of_nhds]
          exact hz_g
        exact hz_φ
      have hderiv_ℓ : ∀ (ℓ : F →L[ℝ] ℝ),
          deriv (fun s : ℝ => ℓ (γ s)) t₀ = ℓ (deriv γ t₀) := by
        intro ℓ
        have h := ℓ.hasFDerivAt.comp_hasDerivAt t₀ hγ_deriv
        simpa [Function.comp_def] using h.deriv
      have hscalar : ∀ (ℓ : F →L[ℝ] ℝ), ∀ t ∈ J,
          ℓ (γ t) = ℓ (γ t₀) + (t - t₀) * ℓ (deriv γ t₀) := by
        intro ℓ t ht
        let φℓ : ℝ → ℝ := fun s => ℓ (γ s)
        have hφ_contMDiff : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ φℓ J := by
          have h := ℓ.contMDiff.comp_contMDiffOn hγ_cont
          simpa [φℓ, Function.comp_def] using h
        have hφ_smooth : ContDiffOn ℝ ∞ φℓ J := contMDiffOn_iff_contDiffOn.mp hφ_contMDiff
        have hφ_diff : DifferentiableOn ℝ φℓ J := hφ_smooth.differentiableOn (by simp)
        have hφ'_smooth : ContDiffOn ℝ ∞ (deriv φℓ) J :=
          hφ_smooth.deriv_of_isOpen hJ (m := ∞) (by simp)
        have hφ'_diff : DifferentiableOn ℝ (deriv φℓ) J :=
          hφ'_smooth.differentiableOn (by simp)
        have hconst_deriv : J.EqOn (deriv φℓ) (fun _ => deriv φℓ t₀) := by
          refine hJ.eqOn_of_deriv_eq hJ_pre hφ'_diff ?_ ?_ ht₀ rfl
          · exact differentiableOn_const (deriv φℓ t₀)
          · intro s hs
            have hz : deriv (deriv φℓ) s = 0 := by
              simpa [φℓ] using hsecond ℓ s hs
            rw [hz, deriv_const]
        let g : ℝ → ℝ := fun s => φℓ t₀ + (s - t₀) * deriv φℓ t₀
        have hg_hasDeriv : ∀ s : ℝ, HasDerivAt g (deriv φℓ t₀) s := by
          intro s
          have h1 : HasDerivAt (fun u : ℝ => u - t₀) (1 : ℝ) s := by
            simpa using (hasDerivAt_id' s).sub_const t₀
          have h2 : HasDerivAt (fun u : ℝ => (u - t₀) * deriv φℓ t₀) (deriv φℓ t₀) s := by
            simpa using h1.mul_const (deriv φℓ t₀)
          simpa [g] using h2.const_add (φℓ t₀)
        have hg_diff : DifferentiableOn ℝ g J := fun s _ =>
          (hg_hasDeriv s).differentiableAt.differentiableWithinAt
        have hline_deriv : J.EqOn (deriv φℓ) (deriv g) := by
          intro s hs
          have h1 : deriv φℓ s = deriv φℓ t₀ := hconst_deriv hs
          have h2 : deriv g s = deriv φℓ t₀ := (hg_hasDeriv s).deriv
          rw [h1, h2]
        have hφ_eq : J.EqOn φℓ g := by
          refine hJ.eqOn_of_deriv_eq hJ_pre hφ_diff hg_diff hline_deriv ht₀ ?_
          simp [g]
        calc
          ℓ (γ t) = φℓ t := rfl
          _ = g t := hφ_eq ht
          _ = ℓ (γ t₀) + (t - t₀) * deriv φℓ t₀ := rfl
          _ = ℓ (γ t₀) + (t - t₀) * ℓ (deriv γ t₀) := by rw [hderiv_ℓ ℓ]
      let c : F := deriv γ t₀
      let a : F := γ t₀ - t₀ • c
      refine ⟨a, c, ?_⟩
      intro t ht
      by_contra hne_t
      have hw : γ t - (a + t • c) ≠ 0 := sub_ne_zero.mpr hne_t
      have hnorm : ‖γ t - (a + t • c)‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      obtain ⟨ℓ, -, hℓw⟩ := exists_dual_vector ℝ (γ t - (a + t • c)) hnorm
      have hsc := hscalar ℓ t ht
      have hline : ℓ (a + t • c) = ℓ (γ t₀) + (t - t₀) * ℓ (deriv γ t₀) := by
        simp only [a, map_add, map_sub, map_smul, smul_eq_mul]
        ring
      have hzero : ℓ (γ t - (a + t • c)) = 0 := by
        rw [map_sub, hsc, hline, sub_self]
      have hpos : (0 : ℝ) < ‖γ t - (a + t • c)‖ := norm_pos_iff.mpr hw
      rw [hℓw] at hzero
      exact hpos.ne' hzero
    · refine ⟨0, 0, ?_⟩
      intro t ht
      exact (hne ⟨t, ht⟩).elim
  · rintro ⟨a, c, hγ⟩
    refine ⟨hJ, hJ', ?_⟩
    refine ⟨?_, ?_⟩
    · have hL_cont : ContDiff ℝ ∞ (fun t : ℝ => a + t • c) := by
        have hL_eq : (⇑(AffineMap.lineMap a (a + c)) : ℝ → F) = fun t : ℝ => a + t • c := by
          funext t
          rw [AffineMap.lineMap_apply_module']
          simp [add_comm]
        rw [← hL_eq]
        exact AffineMap.contDiff_lineMap (n := ∞) a (a + c)
      exact hL_cont.contMDiff.contMDiffOn.congr (fun t ht => hγ t ht)
    · intro f g x hx hg
      ext
      let oneT : TangentSpace 𝓘(ℝ, ℝ) x := (NormedSpace.fromTangentSpace x).symm (1 : ℝ)
      have hone : NormedSpace.fromTangentSpace x oneT = 1 :=
        (NormedSpace.fromTangentSpace x).apply_symm_apply 1
      change (flatConnection ℝ).hessian g x oneT oneT =
        (pullbackBilinearForm 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ
          (fun y => (flatConnection F).hessian f y) x) oneT oneT
      have hγ_mfderiv := mfderiv_affine_curve_eventually (F := F) hJ hγ hx
      have hγ_oneT : NormedSpace.fromTangentSpace (γ x)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ x oneT) = c := by
        have h := congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, F) (γ x) =>
          NormedSpace.fromTangentSpace (γ x) (L oneT)) hγ_mfderiv
        rw [h]
        change (ContinuousLinearMap.toSpanSingleton ℝ c) (NormedSpace.fromTangentSpace x oneT) = c
        rw [hone, ContinuousLinearMap.toSpanSingleton_apply]
        simp
      have hLHS : (flatConnection ℝ).hessian g x oneT oneT = deriv (deriv g) x := by
        change (flatConnection ℝ).hessian g x (1 : ℝ) 1 = deriv (deriv g) x
        calc
          (flatConnection ℝ).hessian g x (1 : ℝ) 1
              = deriv (deriv g) x * (1 * 1) := LineConnection.real_eval g x 1 1
          _ = deriv (deriv g) x := by norm_num
      have hpull : (pullbackBilinearForm 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ
          (fun y => (flatConnection F).hessian f y) x) oneT oneT =
          fderiv ℝ (fderiv ℝ (f : F → ℝ)) (a + x • c) c c := by
        rw [pullbackBilinearForm_apply_real]
        rw [flatConnection_hessian_fromTangentSpace, hγ_oneT, hγ x hx]
      have hγ_event : γ =ᶠ[𝓝 x] fun s : ℝ => a + s • c := by
        filter_upwards [hJ.mem_nhds hx] with s hs
        exact hγ s hs
      have hg_event : g =ᶠ[𝓝 x] fun s : ℝ => f (a + s • c) := by
        filter_upwards [hg, hγ_event] with s hgs hγs
        rw [hgs, hγs]
      have hderiv2 : deriv (deriv g) x =
          deriv (deriv (fun s : ℝ => f (a + s • c))) x :=
        (hg_event.deriv.deriv).eq_of_nhds
      have hf_smooth : ContDiff ℝ ∞ (f : F → ℝ) := f.contMDiff.contDiff
      have hf2 : DifferentiableAt ℝ (fderiv ℝ (f : F → ℝ)) (a + x • c) := by
        have h := (hf_smooth.contDiffAt (x := a + x • c)).fderiv_right (m := ∞) (by simp)
        exact h.differentiableAt (by simp)
      have hfd : ∀ᶠ s in 𝓝 x, DifferentiableAt ℝ (f : F → ℝ) (a + s • c) :=
        Filter.Eventually.of_forall fun s =>
          (hf_smooth.contDiffAt (x := a + s • c)).differentiableAt (by simp)
      have hsecond_line := FlatConvexity.second_deriv_comp_line (f := (f : F → ℝ))
        (x := a) (v := c) (t := x) hf2 hfd
      have h2nd : deriv (deriv g) x =
          fderiv ℝ (fderiv ℝ (f : F → ℝ)) (a + x • c) c c := by
        rw [hderiv2, hsecond_line]
      rw [hLHS, hpull, h2nd]

end Kallenberg.Internal.StochasticGeometry
