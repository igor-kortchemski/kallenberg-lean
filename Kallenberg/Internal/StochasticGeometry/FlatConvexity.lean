/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ConnectionCalculus
public import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Convex.Deriv

/-! # Auxiliary results: Second derivative test on lines

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ConnectionChecks`. -/

@[expose] public section

open Filter Set Manifold
open scoped Topology Manifold

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-- If `f` is differentiable at `x + t • v`, then the derivative of `s ↦ f (x + s • v)` at `t` is
`fderiv ℝ f (x + t • v) v`. -/
theorem FlatConvexity.hasDerivAt_comp_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} {x v : F} {t : ℝ} (hf : DifferentiableAt ℝ f (x + t • v)) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f (x + t • v) v) t := by
  have hy : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt t hy

/-- If `f` is differentiable at `x + s • v` for `s` near `t` and `fderiv ℝ f` is differentiable at
`x + t • v`, then the second derivative of `s ↦ f (x + s • v)` at `t` is
`fderiv ℝ (fderiv ℝ f) (x + t • v) v v`. -/
theorem FlatConvexity.second_deriv_comp_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} {x v : F} {t : ℝ}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) (x + t • v))
    (hfd : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f (x + s • v)) :
    deriv (deriv (fun s : ℝ => f (x + s • v))) t =
      fderiv ℝ (fderiv ℝ f) (x + t • v) v v := by
  have h1 : deriv (deriv (fun s : ℝ => f (x + s • v))) t =
      deriv (fun s : ℝ => fderiv ℝ f (x + s • v) v) t := by
    have h_eq : (deriv fun s : ℝ => f (x + s • v)) =ᶠ[𝓝 t]
        fun s : ℝ => fderiv ℝ f (x + s • v) v := by
      filter_upwards [hfd] with s hs
      exact (FlatConvexity.hasDerivAt_comp_line hs).deriv
    exact Filter.EventuallyEq.deriv_eq h_eq
  rw [h1]
  let c : F → (F →L[ℝ] ℝ) := fderiv ℝ f
  let u : ℝ → F := fun s => x + s • v
  let L : ℝ →L[ℝ] F := ContinuousLinearMap.toSpanSingleton ℝ v
  have hu : HasDerivAt u v t := by
    simpa [u] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hc : HasFDerivAt c (fderiv ℝ c (u t)) (u t) := hf.hasFDerivAt
  have hcomp : HasFDerivAt (fun s : ℝ => c (u s)) ((fderiv ℝ c (u t)).comp L) t := by
    simpa only [L, Function.comp_def] using hc.comp t hu.hasFDerivAt
  have happly := hcomp.clm_apply (hasFDerivAt_const (v : F) t)
  have hderiv : HasDerivAt (fun s : ℝ => c (u s) v)
      (((fderiv ℝ c (u t)).comp L).flip v 1) t := by
    simpa using happly.hasDerivAt
  have hval : ((fderiv ℝ c (u t)).comp L).flip v 1 = fderiv ℝ c (u t) v v := by
    simp [L, ContinuousLinearMap.comp_apply]
  rw [hval] at hderiv
  have hfun : (fun s : ℝ => c (u s) v) = (fun s : ℝ => fderiv ℝ f (x + s • v) v) := rfl
  rw [← hfun]
  exact hderiv.deriv

/-- On an open convex subset of `ℝ`, a smooth function is convex if and only if its second
derivative is nonnegative at every point of the set. -/
theorem FlatConvexity.convexOn_iff_deriv2_nonneg {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hc : Convex ℝ U) (hf : ContDiffOn ℝ ∞ f U) :
    ConvexOn ℝ U f ↔ ∀ x ∈ U, 0 ≤ deriv (deriv f) x := by
  constructor
  · intro hcvx x hx
    have hdiff : ∀ y ∈ U, DifferentiableAt ℝ f y := fun y hy =>
      (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hmono : MonotoneOn (deriv f) U := hcvx.monotoneOn_deriv hdiff
    have hnonneg : 0 ≤ derivWithin (deriv f) U x := hmono.derivWithin_nonneg
    rwa [derivWithin_of_mem_nhds (hU.mem_nhds hx)] at hnonneg
  · intro h
    have hf_diff : DifferentiableOn ℝ f U := hf.differentiableOn (by simp)
    have hderiv_diff : DifferentiableOn ℝ (deriv f) U :=
      (hf.deriv_of_isOpen hU (m := ∞) (by simp)).differentiableOn (by simp)
    refine convexOn_of_deriv2_nonneg' hc hf_diff hderiv_diff ?_
    intro x hx
    simpa [Function.iterate_succ, Function.iterate_zero, Function.comp_def] using h x hx

/-- On an open convex subset of a normed space, a smooth function is convex if and only if its
second Fréchet derivative is nonnegative in every direction at every point of the set. -/
theorem FlatConvexity.convexOn_iff_second_fderiv_nonneg {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set F} (hU : IsOpen U) (hc : Convex ℝ U) {f : F → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) :
    ConvexOn ℝ U f ↔ ∀ x ∈ U, ∀ v : F, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  constructor
  · intro hcvx x hx v
    let L : ℝ →ᵃ[ℝ] F := AffineMap.lineMap x (x + v)
    have hL : ∀ t : ℝ, L t = x + t • v := by
      intro t
      rw [AffineMap.lineMap_apply_module']
      simp [add_comm]
    let W : Set ℝ := L ⁻¹' U
    have hW_open : IsOpen W := hU.preimage (AffineMap.contDiff_lineMap (n := ∞) x (x + v)).continuous
    have hW_conv : Convex ℝ W := hc.affine_preimage L
    have h0W : (0 : ℝ) ∈ W := by
      change L 0 ∈ U
      rw [hL]
      simpa using hx
    have hcomp_conv : ConvexOn ℝ W (f ∘ L) := hcvx.comp_affineMap L
    have hcomp_smooth : ContDiffOn ℝ ∞ (f ∘ L) W :=
      hf.comp (AffineMap.contDiff_lineMap (n := ∞) x (x + v)).contDiffOn (fun t ht => ht)
    have hnonneg : 0 ≤ deriv (deriv (f ∘ L)) 0 :=
      (FlatConvexity.convexOn_iff_deriv2_nonneg hW_open hW_conv hcomp_smooth).mp hcomp_conv 0 h0W
    have hfun : (f ∘ L) = (fun s : ℝ => f (x + s • v)) := by
      funext t
      rw [Function.comp_apply, hL]
    have hfd : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (x + s • v) := by
      have hcont : ContinuousAt (fun s : ℝ => x + s • v) 0 := by fun_prop
      have hmem : U ∈ 𝓝 (x + (0 : ℝ) • v) := by simpa using hU.mem_nhds hx
      filter_upwards [hcont.preimage_mem_nhds hmem] with s hs
      exact (hf.contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp)
    have hf2 : DifferentiableAt ℝ (fderiv ℝ f) (x + (0 : ℝ) • v) := by
      have h := (hf.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := ∞) (by simp)
      simpa using h.differentiableAt (by simp)
    have hval : deriv (deriv (fun s : ℝ => f (x + s • v))) 0 =
        fderiv ℝ (fderiv ℝ f) (x + (0 : ℝ) • v) v v :=
      FlatConvexity.second_deriv_comp_line hf2 hfd
    rw [hfun, hval] at hnonneg
    simpa using hnonneg
  · intro h
    refine ⟨hc, ?_⟩
    intro x hx y hy a b ha hb hab
    let L : ℝ →ᵃ[ℝ] F := AffineMap.lineMap x y
    have hL : ∀ t : ℝ, L t = x + t • (y - x) := by
      intro t
      rw [AffineMap.lineMap_apply_module']
      simp [add_comm]
    let W : Set ℝ := L ⁻¹' U
    have hW_open : IsOpen W := hU.preimage (AffineMap.contDiff_lineMap (n := ∞) x y).continuous
    have hW_conv : Convex ℝ W := hc.affine_preimage L
    have h0W : (0 : ℝ) ∈ W := by
      change L 0 ∈ U
      rw [hL]
      simpa using hx
    have h1W : (1 : ℝ) ∈ W := by
      change L 1 ∈ U
      rw [hL]
      simpa using hy
    have hcomp_smooth : ContDiffOn ℝ ∞ (f ∘ L) W :=
      hf.comp (AffineMap.contDiff_lineMap (n := ∞) x y).contDiffOn (fun t ht => ht)
    have h2 : ∀ t ∈ W, 0 ≤ deriv (deriv (f ∘ L)) t := by
      intro t ht
      have htU : x + t • (y - x) ∈ U := by rw [← hL t]; exact ht
      have hfun : (f ∘ L) = (fun s : ℝ => f (x + s • (y - x))) := by
        funext s
        rw [Function.comp_apply, hL]
      have hf2 : DifferentiableAt ℝ (fderiv ℝ f) (x + t • (y - x)) := by
        have hmem : x + t • (y - x) ∈ U := htU
        have h := (hf.contDiffAt (hU.mem_nhds hmem)).fderiv_right (m := ∞) (by simp)
        exact h.differentiableAt (by simp)
      have hfd : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f (x + s • (y - x)) := by
        have hcont : ContinuousAt (fun s : ℝ => x + s • (y - x)) t := by fun_prop
        filter_upwards [hcont.preimage_mem_nhds (hU.mem_nhds htU)] with s hs
        exact (hf.contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp)
      have hval := FlatConvexity.second_deriv_comp_line hf2 hfd
      rw [hfun, hval]
      exact h (x + t • (y - x)) htU (y - x)
    have hcomp_conv : ConvexOn ℝ W (f ∘ L) :=
      (FlatConvexity.convexOn_iff_deriv2_nonneg hW_open hW_conv hcomp_smooth).mpr h2
    have hmain := hcomp_conv.2 h0W h1W ha hb hab
    have hcombo : a • (0 : ℝ) + b • 1 = b := by ring
    have hLb : L b = a • x + b • y := by
      rw [hL b]
      have h1a : 1 - b = a := by linarith
      calc
        x + b • (y - x) = (1 - b) • x + b • y := by module
        _ = a • x + b • y := by rw [h1a]
    have hL0 : L 0 = x := by rw [hL]; simp
    have hL1 : L 1 = y := by rw [hL]; simp
    rw [show (f ∘ L) (a • 0 + b • 1) = f (a • x + b • y) by
      rw [hcombo, Function.comp_apply, hLb],
      show (f ∘ L) 0 = f x by rw [Function.comp_apply, hL0],
      show (f ∘ L) 1 = f y by rw [Function.comp_apply, hL1]] at hmain
    exact hmain

/-- Check of `HessianConnection.IsConvex`: for the flat connection the smooth convex functions are
the usual ones. -/
theorem flatConnection_isConvex_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : C^∞⟮𝓘(ℝ, F), F; ℝ⟯) :
    (flatConnection F).IsConvex f ↔ ConvexOn ℝ Set.univ f := by
  have hf : ContDiffOn ℝ ∞ f Set.univ := f.contMDiff.contDiff.contDiffOn
  have hiff : ConvexOn ℝ Set.univ f ↔ ∀ x : F, ∀ u : F, 0 ≤ fderiv ℝ (fderiv ℝ f) x u u := by
    simpa using FlatConvexity.convexOn_iff_second_fderiv_nonneg isOpen_univ convex_univ hf
  exact hiff.symm

/-- Check of `HessianConnection.IsConvexOn`: for the flat connection, on a convex open set, the
smooth convex functions are the usual ones. -/
theorem flatConnection_isConvexOn_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {U : Set F} (hU : IsOpen U)
    (hc : Convex ℝ U) (f : F → ℝ) : (flatConnection F).IsConvexOn f U ↔ ContDiffOn ℝ ∞ f U ∧ ConvexOn ℝ U f := by
  have hpoint : ∀ (hf : ContDiffOn ℝ ∞ f U),
      (∀ g : C^∞⟮𝓘(ℝ, F), F; ℝ⟯, ∀ x ∈ U, (∀ᶠ y in 𝓝 x, g y = f y) → ∀ u : F, 0 ≤ fderiv ℝ (fderiv ℝ g) x u u) ↔
        (∀ x ∈ U, ∀ u : F, 0 ≤ fderiv ℝ (fderiv ℝ f) x u u) := fun hf => by
    constructor
    · intro h x hx u
      rcases exists_contMDiffMap_eventuallyEq 𝓘(ℝ, F) hU (contMDiffOn_iff_contDiffOn.mpr hf) hx with ⟨g, hg⟩
      have hnonneg := h g x hx hg u
      have hgE : g =ᶠ[𝓝 x] f := hg
      have h1 : fderiv ℝ g =ᶠ[𝓝 x] fderiv ℝ f := hgE.fderiv
      have h2 : fderiv ℝ (fderiv ℝ g) =ᶠ[𝓝 x] fderiv ℝ (fderiv ℝ f) := h1.fderiv
      have h3 : fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ f) x := h2.eq_of_nhds
      simpa [h3] using hnonneg
    · intro h g x hx hg u
      have hgE : g =ᶠ[𝓝 x] f := hg
      have h1 : fderiv ℝ g =ᶠ[𝓝 x] fderiv ℝ f := hgE.fderiv
      have h2 : fderiv ℝ (fderiv ℝ g) =ᶠ[𝓝 x] fderiv ℝ (fderiv ℝ f) := h1.fderiv
      have h3 : fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ f) x := h2.eq_of_nhds
      simpa [h3] using h x hx u
  constructor
  · intro hIs
    have hf : ContDiffOn ℝ ∞ f U := contMDiffOn_iff_contDiffOn.mp hIs.1
    have hP : ∀ x ∈ U, ∀ u : F, 0 ≤ fderiv ℝ (fderiv ℝ f) x u u := (hpoint hf).mp hIs.2
    exact ⟨hf, (FlatConvexity.convexOn_iff_second_fderiv_nonneg hU hc hf).mpr hP⟩
  · rintro ⟨hf, hcvx⟩
    have hIs1 : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f U := contMDiffOn_iff_contDiffOn.mpr hf
    have hP : ∀ x ∈ U, ∀ u : F, 0 ≤ fderiv ℝ (fderiv ℝ f) x u u :=
      (FlatConvexity.convexOn_iff_second_fderiv_nonneg hU hc hf).mp hcvx
    exact ⟨hIs1, (hpoint hf).mpr hP⟩

end Kallenberg.Internal.StochasticGeometry
