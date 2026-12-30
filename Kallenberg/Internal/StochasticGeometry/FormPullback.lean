/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.CoordinateDefinitions

/-! # Auxiliary results: Pulling back nested Hom sections

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldFoundations`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology Manifold
open Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S']
  [IsManifold I' ∞ S']

namespace FormPullback

private lemma pullbackOneForm_triv_apply (φ : C^∞⟮I, S; I', S'⟯) (α : SmoothOneForm I' S') (x₀ y : S)
    (hy' : φ y ∈ (trivializationAt E' (TangentSpace I') (φ x₀)).baseSet) :
    let e := trivializationAt (E →L[ℝ] ℝ) (fun x : S ↦ TangentSpace I x →L[ℝ] ℝ) x₀
    let e' := trivializationAt (E' →L[ℝ] ℝ) (fun y : S' ↦ TangentSpace I' y →L[ℝ] ℝ) (φ x₀)
    let a : S' → E' →L[ℝ] ℝ := fun z ↦ (e' ⟨z, α z⟩).2
    let L : S → E →L[ℝ] E' := fun y ↦ inTangentCoordinates I I' id φ (mfderiv% φ) x₀ y
    (e ⟨y, pullbackOneForm I I' φ α y⟩).2 = (a (φ y)).comp (L y) := by
  intro e e' a L
  simp only [e, e', a, L, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
  simp only [inTangentCoordinates, pullbackOneForm, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_assoc]
  ext v
  simp only [ContinuousLinearMap.comp_apply, id_eq]
  rw [Bundle.Trivialization.symmL_continuousLinearMapAt _ hy']
  simp

private lemma pullbackBilinearForm_triv_apply (φ : C^∞⟮I, S; I', S'⟯) (b : SmoothBilinearForm I' S')
    (x₀ y : S) (hy : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (hy' : φ y ∈ (trivializationAt E' (TangentSpace I') (φ x₀)).baseSet) :
    let eB := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀
    let eB' := trivializationAt (E' →L[ℝ] E' →L[ℝ] ℝ)
      (fun y : S' ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y →L[ℝ] ℝ) (φ x₀)
    let B : S' → E' →L[ℝ] E' →L[ℝ] ℝ := fun z ↦ (eB' ⟨z, b z⟩).2
    let L : S → E →L[ℝ] E' := fun y ↦ inTangentCoordinates I I' id φ (mfderiv% φ) x₀ y
    (eB ⟨y, pullbackBilinearForm I I' φ b y⟩).2 =
      ((L y).precomp ℝ).comp ((B (φ y)).comp (L y)) := by
  intro eB eB' B L
  have hy1 : y ∈ (trivializationAt (E →L[ℝ] ℝ) (fun x : S ↦ TangentSpace I x →L[ℝ] ℝ) x₀).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hy, Set.mem_univ _⟩
  have hy1' : φ y ∈
      (trivializationAt (E' →L[ℝ] ℝ) (fun x : S' ↦ TangentSpace I' x →L[ℝ] ℝ) (φ x₀)).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hy', Set.mem_univ _⟩
  simp only [eB, eB', B, L, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    pullbackBilinearForm, inTangentCoordinates, ContinuousLinearMap.comp_assoc]
  ext u v
  simp only [ContinuousLinearMap.comp_apply]
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hy1,
      Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hy1']
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply]
  have hcancel : ∀ z : TangentSpace I' (φ y),
      Bundle.Trivialization.symmL ℝ (trivializationAt E' (TangentSpace I') (φ x₀)) (φ y)
        (Bundle.Trivialization.linearMapAt ℝ (trivializationAt E' (TangentSpace I') (φ x₀)) (φ y) z) = z := by
    intro z
    change Bundle.Trivialization.symmₗ ℝ (trivializationAt E' (TangentSpace I') (φ x₀)) (φ y)
      (Bundle.Trivialization.linearMapAt ℝ (trivializationAt E' (TangentSpace I') (φ x₀)) (φ y) z) = z
    exact Bundle.Trivialization.symmₗ_linearMapAt _ hy' z
  simp [hcancel, Bundle.Trivial.continuousLinearMapAt_trivialization]

/-- The pull-back of a smooth one-form by a smooth map is a smooth one-form, with values given by
`(φ^* α)(u) = α(φ ∘ u)`. -/
theorem exists_smoothOneForm_eq_pullback (φ : C^∞⟮I, S; I', S'⟯) (α : SmoothOneForm I' S') :
    ∃ α' : SmoothOneForm I S, ∀ x, α' x = pullbackOneForm I I' φ α x ∧
      ∀ u : TangentSpace I x, α' x u = α (φ x) (mfderiv I I' φ x u) := by
  let αfun : ∀ x : S, TangentSpace I x →L[ℝ] ℝ := pullbackOneForm I I' φ α
  have hα_smooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x : S ↦ Bundle.TotalSpace.mk' (E →L[ℝ] ℝ) x (αfun x)) := by
    intro x₀
    rw [Bundle.contMDiffAt_section]
    let e := trivializationAt (E →L[ℝ] ℝ) (fun x : S ↦ TangentSpace I x →L[ℝ] ℝ) x₀
    change ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (fun x ↦ (e ⟨x, αfun x⟩).2) x₀
    let e' := trivializationAt (E' →L[ℝ] ℝ) (fun y : S' ↦ TangentSpace I' y →L[ℝ] ℝ) (φ x₀)
    let a : S' → E' →L[ℝ] ℝ := fun z ↦ (e' ⟨z, α z⟩).2
    let L : S → E →L[ℝ] E' := fun y ↦ inTangentCoordinates I I' id φ (mfderiv% φ) x₀ y
    have hα : ContMDiffAt I' 𝓘(ℝ, E' →L[ℝ] ℝ) ∞ a (φ x₀) := by
      simpa only [a, e'] using
        (Bundle.contMDiffAt_section (E := fun y : S' ↦ TangentSpace I' y →L[ℝ] ℝ) (x₀ := φ x₀)).mp
          (α.contMDiff (φ x₀))
    have hφ : ContMDiffAt I I' ∞ φ x₀ := φ.contMDiff x₀
    have ha_comp : ContMDiffAt I 𝓘(ℝ, E' →L[ℝ] ℝ) ∞ (fun y ↦ a (φ y)) x₀ := by
      simpa only [Function.comp_def] using hα.comp x₀ hφ
    have hL : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E') ∞ L x₀ := by
      simpa only [L] using hφ.mfderiv_const (by simp)
    have h_comp : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (fun y ↦ (a (φ y)).comp (L y)) x₀ := by
      simpa only using ha_comp.clm_comp hL
    have h_eventual : (fun y ↦ (e ⟨y, αfun y⟩).2) =ᶠ[𝓝 x₀] fun y ↦ (a (φ y)).comp (L y) := by
      have h1 : ∀ᶠ y in 𝓝 x₀, y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
        (trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt E (TangentSpace I) x₀)
      have h2 : ∀ᶠ y in 𝓝 x₀, φ y ∈ (trivializationAt E' (TangentSpace I') (φ x₀)).baseSet :=
        hφ.continuousAt.preimage_mem_nhds
          ((trivializationAt E' (TangentSpace I') (φ x₀)).open_baseSet.mem_nhds
            (mem_baseSet_trivializationAt E' (TangentSpace I') (φ x₀)))
      filter_upwards [h1, h2] with y _ hy'
      have h := pullbackOneForm_triv_apply (I := I) (S := S) (I' := I') (S' := S') φ α x₀ y hy'
      simpa only [e, e', a, L, αfun] using h
    exact h_comp.congr_of_eventuallyEq h_eventual
  exact ⟨⟨αfun, hα_smooth⟩, fun x ↦ ⟨rfl, fun u ↦ rfl⟩⟩

/-- The pull-back of a smooth bilinear form by a smooth map is a smooth bilinear form, with values
given by `(φ^{*2} b)(u, v) = b(φ ∘ u, φ ∘ v)`. -/
theorem exists_smoothBilinearForm_eq_pullback (φ : C^∞⟮I, S; I', S'⟯) (b : SmoothBilinearForm I' S') :
    ∃ b' : SmoothBilinearForm I S, ∀ x, b' x = pullbackBilinearForm I I' φ b x ∧
      ∀ u v : TangentSpace I x, b' x u v = b (φ x) (mfderiv I I' φ x u) (mfderiv I I' φ x v) := by
  let bfun : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    pullbackBilinearForm I I' φ b
  have hb_smooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : S ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (bfun x)) := by
    intro x₀
    rw [Bundle.contMDiffAt_section]
    let eB := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀
    change ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (fun x ↦ (eB ⟨x, bfun x⟩).2) x₀
    let eB' := trivializationAt (E' →L[ℝ] E' →L[ℝ] ℝ)
      (fun y : S' ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y →L[ℝ] ℝ) (φ x₀)
    let B : S' → E' →L[ℝ] E' →L[ℝ] ℝ := fun z ↦ (eB' ⟨z, b z⟩).2
    let L : S → E →L[ℝ] E' := fun y ↦ inTangentCoordinates I I' id φ (mfderiv% φ) x₀ y
    have hB : ContMDiffAt I' 𝓘(ℝ, E' →L[ℝ] E' →L[ℝ] ℝ) ∞ B (φ x₀) := by
      simpa only [B, eB'] using
        (Bundle.contMDiffAt_section
          (E := fun y : S' ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y →L[ℝ] ℝ) (x₀ := φ x₀)).mp
          (b.contMDiff (φ x₀))
    have hφ : ContMDiffAt I I' ∞ φ x₀ := φ.contMDiff x₀
    have hB_comp : ContMDiffAt I 𝓘(ℝ, E' →L[ℝ] E' →L[ℝ] ℝ) ∞ (fun y ↦ B (φ y)) x₀ := by
      simpa only [Function.comp_def] using hB.comp x₀ hφ
    have hL : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E') ∞ L x₀ := by
      simpa only [L] using hφ.mfderiv_const (by simp)
    have h_mid : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E' →L[ℝ] ℝ) ∞ (fun y ↦ (B (φ y)).comp (L y)) x₀ := by
      simpa only using hB_comp.clm_comp hL
    have h_pre : ContMDiffAt I 𝓘(ℝ, (E' →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) ∞
        ((fun y ↦ (L y).precomp ℝ) : S → (E' →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) x₀ := by
      simpa only using hL.clm_precomp (F₃ := ℝ)
    have h_final : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
        ((fun y ↦ ((L y).precomp ℝ).comp ((B (φ y)).comp (L y))) : S → E →L[ℝ] E →L[ℝ] ℝ) x₀ := by
      simpa only using h_pre.clm_comp h_mid
    have h_eventual : (fun y ↦ (eB ⟨y, bfun y⟩).2) =ᶠ[𝓝 x₀]
        (fun y ↦ ((L y).precomp ℝ).comp ((B (φ y)).comp (L y)) : S → E →L[ℝ] E →L[ℝ] ℝ) := by
      have h1 : ∀ᶠ y in 𝓝 x₀, y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
        (trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt E (TangentSpace I) x₀)
      have h2 : ∀ᶠ y in 𝓝 x₀, φ y ∈ (trivializationAt E' (TangentSpace I') (φ x₀)).baseSet :=
        hφ.continuousAt.preimage_mem_nhds
          ((trivializationAt E' (TangentSpace I') (φ x₀)).open_baseSet.mem_nhds
            (mem_baseSet_trivializationAt E' (TangentSpace I') (φ x₀)))
      filter_upwards [h1, h2] with y hy hy'
      have h := pullbackBilinearForm_triv_apply (I := I) (S := S) (I' := I') (S' := S') φ b x₀ y hy hy'
      simpa only [eB, eB', B, L, bfun] using h
    exact h_final.congr_of_eventuallyEq h_eventual
  exact ⟨⟨bfun, hb_smooth⟩, fun x ↦ ⟨rfl, fun u v ↦ rfl⟩⟩

end FormPullback

/-- The pull-backs of smooth one-forms and smooth bilinear forms by a smooth map are smooth, and
their values are given by the pull-back formulas. -/
theorem exists_smoothForm_eq_pullback {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S']
    [ChartedSpace H' S'] [IsManifold I' ∞ S'] (φ : C^∞⟮I, S; I', S'⟯) (α : SmoothOneForm I' S')
    (b : SmoothBilinearForm I' S') :
    (∃ α' : SmoothOneForm I S, ∀ x, α' x = pullbackOneForm I I' φ α x ∧
      ∀ u : TangentSpace I x, α' x u = α (φ x) (mfderiv I I' φ x u)) ∧
      ∃ b' : SmoothBilinearForm I S, ∀ x, b' x = pullbackBilinearForm I I' φ b x ∧
        ∀ u v : TangentSpace I x, b' x u v = b (φ x) (mfderiv I I' φ x u) (mfderiv I I' φ x v) := by
  exact ⟨FormPullback.exists_smoothOneForm_eq_pullback φ α,
    FormPullback.exists_smoothBilinearForm_eq_pullback φ b⟩

end Kallenberg.Internal.StochasticGeometry
