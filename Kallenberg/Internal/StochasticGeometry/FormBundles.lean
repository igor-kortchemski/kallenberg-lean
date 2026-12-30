/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.CoordinateDefinitions

/-! # Auxiliary results: Differentials and tensor sections

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldFoundations`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Manifold

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- Bundled scalar multiple of a smooth one-form by a global smooth real function. -/
noncomputable def FormBundles.mulOne (f : C^∞⟮I, S; ℝ⟯) (α : SmoothOneForm I S) : SmoothOneForm I S :=
  ⟨fun x ↦ f x • α x, f.contMDiff.smul_section α.contMDiff⟩

/-- Pointwise formula for `mulOne`. -/
@[local simp]
theorem FormBundles.mulOne_apply (f : C^∞⟮I, S; ℝ⟯) (α : SmoothOneForm I S) (x : S) :
    FormBundles.mulOne f α x = f x • α x := rfl

/-- Bundled scalar multiple of a smooth bilinear form by a global smooth real function. -/
noncomputable def FormBundles.mulTwo (f : C^∞⟮I, S; ℝ⟯) (b : SmoothBilinearForm I S) : SmoothBilinearForm I S :=
  ⟨fun x ↦ f x • b x, f.contMDiff.smul_section b.contMDiff⟩

/-- Pointwise formula for `mulTwo`. -/
@[local simp]
theorem FormBundles.mulTwo_apply (f : C^∞⟮I, S; ℝ⟯) (b : SmoothBilinearForm I S) (x : S) :
    FormBundles.mulTwo f b x = f x • b x := rfl

/-- Check of `SmoothOneForm`: the differential of a smooth function is a form. -/
theorem exists_smoothOneForm_eq_mvfderiv (f : C^∞⟮I, S; ℝ⟯) :
    ∃ α : SmoothOneForm I S, ∀ x, α x = mvfderiv I f x := by
  refine ⟨⟨fun x ↦ mvfderiv I f x, ?_⟩, fun _ ↦ rfl⟩
  intro x₀
  rw [Bundle.contMDiffAt_section]
  have hderiv : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞
      (inTangentCoordinates I 𝓘(ℝ, ℝ) id (⇑f) (mfderiv% (⇑f)) x₀) x₀ :=
    (f.contMDiff.contMDiffAt).mfderiv_const (m := ∞) (n := ∞) (by simp)
  have hpoint : ∀ x : S,
      (trivializationAt (E →L[ℝ] ℝ) (fun x : S ↦ TangentSpace I x →L[ℝ] ℝ) x₀ ⟨x, mvfderiv I f x⟩).2
        = inTangentCoordinates I 𝓘(ℝ, ℝ) id (⇑f) (mfderiv% (⇑f)) x₀ x := by
    intro x
    rw [hom_trivializationAt_apply]
    dsimp only
    have h₁ : Bundle.Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ℝ (fun _ : S ↦ ℝ) x₀) x = ContinuousLinearMap.id ℝ ℝ :=
      Bundle.Trivial.continuousLinearMapAt_trivialization ℝ S ℝ x
    have h₂ := TangentBundle.continuousLinearMapAt_model_space (𝕜 := ℝ) (f x₀) (f x)
    have hfrom : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x) :
        TangentSpace 𝓘(ℝ, ℝ) (f x) →L[ℝ] ℝ) = ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro v
      rfl
    simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates, h₁, h₂, id_eq]
    simp only [mvfderiv, hfrom, ContinuousLinearMap.one_def]
    rfl
  exact hderiv.congr_of_eventuallyEq (Filter.Eventually.of_forall hpoint)

section FormBundlesNormedInstances

/-- The normed group of continuous linear forms, named to help instance search. -/
noncomputable local instance formbundlesNormedAddCommGroupDual :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance

/-- The normed group of continuous bilinear forms, named to help instance search. -/
noncomputable local instance formbundlesNormedAddCommGroupDoubleDual :
    NormedAddCommGroup (E →L[ℝ] (E →L[ℝ] ℝ)) := inferInstance

/-- The normed space of continuous linear forms, named to help instance search. -/
noncomputable local instance formbundlesNormedSpaceDual :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

/-- The normed space of continuous bilinear forms, named to help instance search. -/
noncomputable local instance formbundlesNormedSpaceDoubleDual :
    NormedSpace ℝ (E →L[ℝ] (E →L[ℝ] ℝ)) := inferInstance

/-- Check of `tensorForm`: `α ⊗ β` is a smooth bilinear form, and `(α ⊗ β)(u, v) = α(u) β(v)`. -/
theorem exists_smoothBilinearForm_eq_tensorForm (α β : SmoothOneForm I S) :
    ∃ b : SmoothBilinearForm I S, ∀ x, b x = tensorForm I α β x ∧ ∀ u v : TangentSpace I x, b x u v = α x u * β x v := by
  refine ⟨⟨fun x ↦ tensorForm I α β x, ?_⟩, ?_⟩
  · intro x₀
    rw [Bundle.contMDiffAt_section]
    let e₁ := trivializationAt E (TangentSpace I) x₀
    let e₂ := trivializationAt (E →L[ℝ] ℝ) (fun x : S ↦ TangentSpace I x →L[ℝ] ℝ) x₀
    let A : S → (E →L[ℝ] ℝ) := fun x ↦ (e₂ ⟨x, α x⟩).2
    let B : S → (E →L[ℝ] ℝ) := fun x ↦ (e₂ ⟨x, β x⟩).2
    have hA : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞ A x₀ :=
      (Bundle.contMDiffAt_section (s := fun x ↦ α x) x₀).mp (α.contMDiff x₀)
    have hB : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞ B x₀ :=
      (Bundle.contMDiffAt_section (s := fun x ↦ β x) x₀).mp (β.contMDiff x₀)
    have h₁ : ContMDiffAt I
        𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun x ↦ ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ) (A x)) x₀ :=
      ((ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).contMDiff).contMDiffAt.comp x₀ hA
    have h₂ : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
        (fun x ↦ ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ) (A x) (B x)) x₀ :=
      h₁.clm_apply hB
    refine h₂.congr_of_eventuallyEq ?_
    filter_upwards [e₁.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀)]
      with x hx
    have hx₂ : x ∈ e₂.baseSet := by
      change x ∈ e₁.baseSet ∩ (trivializationAt ℝ (fun _ : S ↦ ℝ) x₀).baseSet
      exact ⟨hx, trivial⟩
    rw [hom_trivializationAt_apply]
    dsimp only
    rw [ContinuousLinearMap.smulRightL_apply_apply]
    rw [ContinuousLinearMap.inCoordinates_eq hx hx₂]
    have hdual (L : TangentSpace I x →L[ℝ] ℝ) :
        (Bundle.Trivialization.continuousLinearEquivAt ℝ
            (trivializationAt (E →L[ℝ] ℝ) (fun x : S ↦ TangentSpace I x →L[ℝ] ℝ) x₀) x hx₂ :
          (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) L =
          L.comp (Bundle.Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x₀) x) := by
      rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq']
      rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ
        (trivializationAt (E →L[ℝ] ℝ) (fun x : S ↦ TangentSpace I x →L[ℝ] ℝ) x₀) hx₂ L]
      change (trivializationAt (E →L[ℝ] ℝ) (fun x : S ↦ TangentSpace I x →L[ℝ] ℝ) x₀ ⟨x, L⟩).2 = _
      rw [hom_trivializationAt_apply]
      dsimp only
      rw [ContinuousLinearMap.inCoordinates]
      have htriv : Bundle.Trivialization.continuousLinearMapAt ℝ
          (trivializationAt ℝ (fun _ : S ↦ ℝ) x₀) x = ContinuousLinearMap.id ℝ ℝ :=
        Bundle.Trivial.continuousLinearMapAt_trivialization ℝ S ℝ x
      rw [htriv]
      rfl
    have hAeq : A x = (Bundle.Trivialization.continuousLinearEquivAt ℝ
        (trivializationAt (E →L[ℝ] ℝ) (fun x : S ↦ TangentSpace I x →L[ℝ] ℝ) x₀) x hx₂ :
          (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) (α x) := by
      rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq']
      exact (Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ
        (trivializationAt (E →L[ℝ] ℝ) (fun x : S ↦ TangentSpace I x →L[ℝ] ℝ) x₀) hx₂ (α x)).symm
    have hBeq : B x = (Bundle.Trivialization.continuousLinearEquivAt ℝ
        (trivializationAt (E →L[ℝ] ℝ) (fun x : S ↦ TangentSpace I x →L[ℝ] ℝ) x₀) x hx₂ :
          (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) (β x) := by
      rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq']
      exact (Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ
        (trivializationAt (E →L[ℝ] ℝ) (fun x : S ↦ TangentSpace I x →L[ℝ] ℝ) x₀) hx₂ (β x)).symm
    ext u v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    rw [tensorForm, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply]
    rw [ContinuousLinearMap.map_smul, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    rw [← hBeq]
    rw [Bundle.Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ)
      (e := trivializationAt E (TangentSpace I) x₀) hx]
    have hα : α x (Bundle.Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x₀) x u) = A x u := by
      rw [hAeq, hdual (α x)]
      rfl
    rw [hα]
  · intro x
    refine ⟨rfl, ?_⟩
    intro u v
    simp [tensorForm, ContinuousLinearMap.smulRight_apply]

end FormBundlesNormedInstances

end Kallenberg.Internal.StochasticGeometry
