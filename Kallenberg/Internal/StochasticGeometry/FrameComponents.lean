/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.CoordinateFrame
public import Kallenberg.Internal.StochasticGeometry.GermHessian
public import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! # Auxiliary results: Local Hessians and smooth frame components

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ConnectionCalculus`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory Bundle
open scoped NNReal Topology Manifold Bundle

universe w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section FrameSmoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The tangent map of the inverse of local coordinates, applied to the standard unit vector of the
model space, is the corresponding coordinate frame vector on the source. -/
private lemma frame_tangentMap_eq {n : ℕ} (z : LocalCoordinates I S n) {y : S}
    (hy : y ∈ z.source) (i : Fin n) :
    tangentMap 𝓘(ℝ, Fin n → ℝ) I (z.toOpenPartialHomeomorph.symm)
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin n → ℝ)).symm (z y, (Pi.single i (1 : ℝ) : Fin n → ℝ))) =
    Bundle.TotalSpace.mk' E (E := TangentSpace I) y (z.coordVector i y) := by
  have hinv : z.coordVector i y =
      mfderiv 𝓘(ℝ, Fin n → ℝ) I z.toOpenPartialHomeomorph.symm (z y) (Pi.single i (1 : ℝ)) := by
    simp only [LocalCoordinates.coordVector]
    rw [CoordinateFrame.mvfderiv_inverse_eq z hy]
    rfl
  rw [hinv]
  change Bundle.TotalSpace.mk' E (E := TangentSpace I) (z.toOpenPartialHomeomorph.symm (z y))
      (mfderiv 𝓘(ℝ, Fin n → ℝ) I z.toOpenPartialHomeomorph.symm (z y) (Pi.single i (1 : ℝ))) =
    Bundle.TotalSpace.mk' E (E := TangentSpace I) y
      (mfderiv 𝓘(ℝ, Fin n → ℝ) I z.toOpenPartialHomeomorph.symm (z y) (Pi.single i (1 : ℝ)))
  rw [z.toOpenPartialHomeomorph.left_inv hy]

variable [IsManifold I ∞ S]

/-- The coordinate frame section `x ↦ ⟨x, ∂_i⟩` is smooth at every point of the source of the
coordinates. -/
private lemma frame_contMDiffAt {n : ℕ} (z : LocalCoordinates I S n) {x₀ : S}
    (hx₀ : x₀ ∈ z.source) (i : Fin n) :
    ContMDiffAt I I.tangent ∞
      (fun y => Bundle.TotalSpace.mk' E (E := TangentSpace I) y (z.coordVector i y)) x₀ := by
  let e := z.toOpenPartialHomeomorph
  have hse : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) I ∞ e.symm (z x₀) :=
    z.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hx₀))
  have hmap : ContMDiffAt I (𝓘(ℝ, Fin n → ℝ).tangent) ∞
      (fun y => ((z y, (Pi.single i (1 : ℝ) : Fin n → ℝ)) : ModelProd (Fin n → ℝ) (Fin n → ℝ))) x₀ := by
    have hz : ContMDiffAt I 𝓘(ℝ, Fin n → ℝ) ∞ z x₀ :=
      z.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hx₀)
    exact hz.prodMk contMDiffAt_const
  have hsymm_prod : ContMDiff (𝓘(ℝ, Fin n → ℝ).tangent) (𝓘(ℝ, Fin n → ℝ).tangent) ∞
      (fun y : (Fin n → ℝ) × (Fin n → ℝ) =>
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin n → ℝ)).symm y) := by
    convert contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, Fin n → ℝ)) using 2
    all_goals first | rfl | (exact chartedSpaceSelf_prod (H := Fin n → ℝ) (H' := Fin n → ℝ))
  have hsymm : ContMDiffAt I (𝓘(ℝ, Fin n → ℝ).tangent) ∞
      (fun y => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin n → ℝ)).symm
        (z y, (Pi.single i (1 : ℝ) : Fin n → ℝ))) x₀ :=
    hsymm_prod.contMDiffAt.comp x₀ hmap
  have htan : ContMDiffAt (𝓘(ℝ, Fin n → ℝ).tangent) I.tangent ∞ (tangentMap 𝓘(ℝ, Fin n → ℝ) I e.symm)
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin n → ℝ)).symm (z x₀, (Pi.single i (1 : ℝ) : Fin n → ℝ))) := by
    refine ContMDiffAt.contMDiffAt_tangentMap (m := ∞) (n := ∞) ?_ ?_
    · simpa using hse
    · simp
  have hcomp : ContMDiffAt I I.tangent ∞
      (fun y => tangentMap 𝓘(ℝ, Fin n → ℝ) I e.symm
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin n → ℝ)).symm (z y, (Pi.single i (1 : ℝ) : Fin n → ℝ)))) x₀ :=
    htan.comp x₀ hsymm
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hx₀] with y hy
  exact (frame_tangentMap_eq z hy i).symm

/-- The component `x ↦ α x (z.coordVector i x)` of a smooth one-form along the coordinate frame is
smooth on the source of the coordinates. -/
theorem FrameComponents.one_component {n : ℕ} (z : LocalCoordinates I S n)
    (α : SmoothOneForm I S) (i : Fin n) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => α x (z.coordVector i x)) z.source := by
  intro x₀ hx₀
  have hframe := frame_contMDiffAt z hx₀ i
  have hα : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun m => Bundle.TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : S => TangentSpace I x →L[ℝ] ℝ) m (α m)) x₀ :=
    α.contMDiff.contMDiffAt
  have happ : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun m => Bundle.TotalSpace.mk' ℝ (E := fun x : S => Bundle.Trivial S ℝ x) m (α m (z.coordVector i m))) x₀ := by
    refine ContMDiffAt.clm_bundle_apply (b := id) (E₁ := TangentSpace I) (E₂ := fun x : S => Bundle.Trivial S ℝ x)
      (F₁ := E) (F₂ := ℝ) (ϕ := fun m => α m) (v := fun m => z.coordVector i m) ?_ ?_
    · simpa using hα
    · simpa using hframe
  have hsec := (Bundle.contMDiffAt_section (F := ℝ) (E := fun x : S => Bundle.Trivial S ℝ x) x₀).mp happ
  have htriv : trivializationAt ℝ (fun x : S => Bundle.Trivial S ℝ x) x₀ = Bundle.Trivial.trivialization S ℝ := rfl
  have heq : (fun x => ((trivializationAt ℝ (fun x : S => Bundle.Trivial S ℝ x) x₀)
      (⟨x, α x (z.coordVector i x)⟩ : TotalSpace ℝ (fun x : S => Bundle.Trivial S ℝ x))).2) =
      fun x => α x (z.coordVector i x) := by
    funext x
    rw [htriv, Bundle.Trivial.trivialization_apply]
  rw [heq] at hsec
  exact hsec.contMDiffWithinAt

/-- The component `x ↦ b x (z.coordVector i x) (z.coordVector j x)` of a smooth bilinear form along
the coordinate frame is smooth on the source of the coordinates. -/
theorem FrameComponents.two_component {n : ℕ} (z : LocalCoordinates I S n)
    (b : SmoothBilinearForm I S) (i j : Fin n) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => b x (z.coordVector i x) (z.coordVector j x)) z.source := by
  intro x₀ hx₀
  have hframe_i := frame_contMDiffAt z hx₀ i
  have hframe_j := frame_contMDiffAt z hx₀ j
  have hb : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun m => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : S => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) m (b m)) x₀ :=
    b.contMDiff.contMDiffAt
  have happ : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun m => Bundle.TotalSpace.mk' ℝ (E := fun x : S => Bundle.Trivial S ℝ x) m
        (b m (z.coordVector i m) (z.coordVector j m))) x₀ := by
    refine ContMDiffAt.clm_bundle_apply₂ (b := id) (E₁ := TangentSpace I) (E₂ := TangentSpace I)
      (E₃ := fun x : S => Bundle.Trivial S ℝ x) (F₁ := E) (F₂ := E) (F₃ := ℝ)
      (ψ := fun m => b m) (v := fun m => z.coordVector i m) (w := fun m => z.coordVector j m) ?_ ?_ ?_
    · simpa using hb
    · simpa using hframe_i
    · simpa using hframe_j
  have hsec := (Bundle.contMDiffAt_section (F := ℝ) (E := fun x : S => Bundle.Trivial S ℝ x) x₀).mp happ
  have htriv : trivializationAt ℝ (fun x : S => Bundle.Trivial S ℝ x) x₀ = Bundle.Trivial.trivialization S ℝ := rfl
  have heq : (fun x => ((trivializationAt ℝ (fun x : S => Bundle.Trivial S ℝ x) x₀)
      (⟨x, b x (z.coordVector i x) (z.coordVector j x)⟩ : TotalSpace ℝ (fun x : S => Bundle.Trivial S ℝ x))).2) =
      fun x => b x (z.coordVector i x) (z.coordVector j x) := by
    funext x
    rw [htriv, Bundle.Trivial.trivialization_apply]
  rw [heq] at hsec
  exact hsec.contMDiffWithinAt

end FrameSmoothness

section PartialDerivCoordinate

/-- The partial derivative of a coordinate projection is `1` in its own direction and `0` in all
other directions. -/
private lemma partialDeriv_coord_apply {n : ℕ} (l k : Fin n) (u : Fin n → ℝ) :
    partialDeriv l (fun v : Fin n → ℝ => v k) u = if l = k then 1 else 0 := by
  rw [partialDeriv, (hasFDerivAt_apply (𝕜 := ℝ) k u).fderiv]
  simp [Pi.single_apply, eq_comm]

end PartialDerivCoordinate

section Targets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- [kallenberg2021], formula (7) of Chapter 35, and a check of
`LocalCoordinates.IsChristoffelSymbol`: on the domain of the coordinates `Γ^k_{ij} = -(∇x^k)_{ij}`.
So the Christoffel symbols are unique there. The coordinate `x^k` is only defined on the domain, and
`∇x^k` at `x` is computed with a smooth function `g` on `S` that agrees with it near `x`; there is
such a function. -/
theorem LocalCoordinates_IsChristoffelSymbol_eq_neg_hessian [T2Space S] {n : ℕ} {z : LocalCoordinates I S n}
    {D : C^∞⟮I, S; ℝ⟯ → SmoothBilinearForm I S} {Γ : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D Γ) {x : S} (hx : x ∈ z.source)
    (k : Fin n) :
    (∃ g : C^∞⟮I, S; ℝ⟯, ∀ᶠ y in 𝓝 x, g y = z y k) ∧ ∀ g : C^∞⟮I, S; ℝ⟯, (∀ᶠ y in 𝓝 x, g y = z y k) →
      ∀ i j, Γ k i j x = -D g x (z.coordVector i x) (z.coordVector j x) := by
  let e := z.toOpenPartialHomeomorph
  have hsource : IsOpen z.source := e.open_source
  have hcoord : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => z y k) z.source := by
    have hproj : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) ∞ (fun v : Fin n → ℝ => v k) :=
      (contDiff_apply ℝ (fun _ : Fin n => ℝ) k).contMDiff
    exact hproj.comp_contMDiffOn z.contMDiffOn
  refine ⟨?_, ?_⟩
  · exact exists_contMDiffMap_eventuallyEq I hsource hcoord hx
  · intro g hg i j
    let F : (Fin n → ℝ) → ℝ := fun u => g (e.symm u)
    have hsymm_cont : ContinuousAt e.symm (e x) :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (e.map_source hx))
    have hsymm_tendsto : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      have h := hsymm_cont.tendsto
      rwa [e.left_inv hx] at h
    have hF_germ : F =ᶠ[𝓝 (e x)] (fun u : Fin n → ℝ => u k) := by
      have h1 : ∀ᶠ u in 𝓝 (e x), g (e.symm u) = z (e.symm u) k :=
        hsymm_tendsto.eventually hg
      filter_upwards [h1, e.open_target.mem_nhds (e.map_source hx)] with u hu hu'
      rw [e.right_inv hu'] at hu
      exact hu
    have hcoordDeriv : ∀ l : Fin n, z.coordDeriv l g x = if l = k then 1 else 0 := by
      intro l
      simp only [LocalCoordinates.coordDeriv]
      change partialDeriv l F (e x) = _
      rw [Kallenberg.Internal.StochasticCalculus.partialDeriv_eq_of_eventuallyEq l hF_germ]
      exact partialDeriv_coord_apply l k (e x)
    have hiter_zero : z.coordDeriv i (z.coordDeriv j g) x = 0 := by
      have hcoord_iter : z.coordDeriv i (z.coordDeriv j g) x = partialDeriv i (partialDeriv j F) (e x) := by
        have hev : (fun u => z.coordDeriv j g (e.symm u)) =ᶠ[𝓝 (e x)] partialDeriv j F := by
          filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with u hu
          simp only [LocalCoordinates.coordDeriv]
          rw [e.right_inv hu]
        simp only [LocalCoordinates.coordDeriv]
        exact Kallenberg.Internal.StochasticCalculus.partialDeriv_eq_of_eventuallyEq i hev
      rw [hcoord_iter]
      have hF2 : F =ᶠ[𝓝ˢ ({e x} : Set (Fin n → ℝ))] (fun u : Fin n → ℝ => u k) := by
        rw [nhdsSet_singleton]
        exact hF_germ
      have h := Kallenberg.Internal.StochasticCalculus.partialDeriv_partialDeriv_eq_of_eventuallyEq i j hF2
        (x := e x) (by simp)
      rw [h]
      have hconst : partialDeriv j (fun u : Fin n → ℝ => u k) = fun _ => (if j = k then (1 : ℝ) else 0) := by
        funext u
        exact partialDeriv_coord_apply j k u
      rw [hconst]
      simp [partialDeriv]
    have happly := hΓ.apply_coordVector g x hx i j
    have hsum : (∑ l, Γ l i j x * z.coordDeriv l g x) = Γ k i j x := by
      rw [Finset.sum_eq_single k]
      · rw [hcoordDeriv k]
        simp
      · intro l _ hlk
        rw [hcoordDeriv l]
        simp [hlk]
      · intro hk
        exact (hk (Finset.mem_univ k)).elim
    rw [hiter_zero, hsum] at happly
    rw [happly]
    ring

/-- Check of `HessianConnection.IsHessianOn`: for a function that is smooth on an open set `U` there
are such forms, and they are determined on `U`. If the function is smooth on `S`, the form `∇g` is
one of them. -/
theorem HessianConnection_exists_isHessianOn [T2Space S] (D : HessianConnection I S) {U : Set S} (hU : IsOpen U) {h : S → ℝ}
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U) :
    (∃ b, D.IsHessianOn h U b) ∧ (∀ b b', D.IsHessianOn h U b → D.IsHessianOn h U b' → ∀ x ∈ U, b x = b' x) ∧
      ∀ g : C^∞⟮I, S; ℝ⟯, D.IsHessianOn g U fun x ↦ D.hessian g x := by
  classical
  have hrep : ∀ x ∈ U, ∃ g : C^∞⟮I, S; ℝ⟯, ∀ᶠ y in 𝓝 x, g y = h y := by
    intro x hx
    exact exists_contMDiffMap_eventuallyEq I hU hh hx
  let b : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := fun x =>
    if hx : x ∈ U then D.hessian (Classical.choose (hrep x hx)) x else 0
  have hb : D.IsHessianOn h U b := by
    intro g x hx hg
    dsimp only [b]
    rw [dite_eq_left hx]
    have hspec := Classical.choose_spec (hrep x hx)
    have hfg : ∀ᶠ y in 𝓝 x, Classical.choose (hrep x hx) y = g y := by
      filter_upwards [hspec, hg] with y h1 h2
      rw [h1, h2]
    exact HessianConnection_hessian_congr D hfg
  refine ⟨⟨b, hb⟩, ?_, ?_⟩
  · intro b b' hb hb' x hx
    have hspec := Classical.choose_spec (hrep x hx)
    have h1 : b x = D.hessian (Classical.choose (hrep x hx)) x := hb _ x hx hspec
    have h2 : b' x = D.hessian (Classical.choose (hrep x hx)) x := hb' _ x hx hspec
    rw [h1, h2]
  · intro g g' x hx hg
    exact (HessianConnection_hessian_congr D hg).symm

end Targets

end Kallenberg.Internal.StochasticGeometry
