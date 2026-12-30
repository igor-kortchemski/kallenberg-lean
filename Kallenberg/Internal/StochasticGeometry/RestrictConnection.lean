/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ConnectionCalculus
public import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
public import Kallenberg.Internal.StochasticGeometry.GermHessian
public import Kallenberg.Internal.StochasticGeometry.FormPullback

/-! # Auxiliary results: Restriction to an open submanifold

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ConnectionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry
open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S']

private lemma contMDiffOn_iff_contMDiff_subtypeVal (φ : S → S') (U : TopologicalSpace.Opens S) :
    ContMDiffOn I I' ∞ φ (U : Set S) ↔ ContMDiff I I' ∞ (fun x : U ↦ φ x) := by
  constructor
  · intro h x
    exact contMDiffAt_subtype_iff.mpr (h.contMDiffAt (U.isOpen.mem_nhds x.2))
  · intro h x hx
    exact (contMDiffAt_subtype_iff.mp (h ⟨x, hx⟩)).contMDiffWithinAt

namespace RestrictConnection

/-- The derivative of the inclusion of an open subset into the ambient manifold is surjective. -/
theorem mfderiv_subtype_val_surjective (U : TopologicalSpace.Opens S) (x : U) :
    Function.Surjective (mfderiv I I ((↑) : U → S) x) := by
  classical
  let lift : S → U := fun y ↦ if hy : y ∈ U then ⟨y, hy⟩ else x
  have hcomp : ContMDiffAt I I ∞ (fun y : U ↦ lift (y : S)) x := by
    have hid : (fun y : U ↦ lift (y : S)) = id := by
      funext y
      simp only [lift, dite_eq_left y.2]
      rfl
    rw [hid]
    exact contMDiffAt_id
  have hlift : ContMDiffAt I I ∞ lift (x : S) := contMDiffAt_subtype_iff.mp hcomp
  have hEq : (fun y : S ↦ ((lift y : U) : S)) =ᶠ[𝓝 (x : S)] id := by
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    have hy' : y ∈ U := hy
    simp only [lift, dite_eq_left hy']
    rfl
  have hderiv1 : mfderiv I I (fun y : S ↦ ((lift y : U) : S)) (x : S) =
      ContinuousLinearMap.id ℝ (TangentSpace I (x : S)) := by
    rw [hEq.mfderiv_eq]
    exact mfderiv_id
  have hlift_x : lift (x : S) = x := by
    simp only [lift, dite_eq_left x.2]
  have hval_diff : MDifferentiableAt I I ((↑) : U → S) x :=
    (contMDiff_subtype_val (n := ∞) (I := I) (U := U)).mdifferentiableAt (by simp)
  have hval_diff' : MDifferentiableAt I I ((↑) : U → S) (lift (x : S)) := by
    rw [hlift_x]
    exact hval_diff
  have hlift_diff : MDifferentiableAt I I lift (x : S) := hlift.mdifferentiableAt (by simp)
  have hcompDeriv : mfderiv I I (fun y : S ↦ ((lift y : U) : S)) (x : S) =
      (mfderiv I I ((↑) : U → S) (lift (x : S))).comp (mfderiv I I lift (x : S)) := by
    simpa [Function.comp_def] using
      (mfderiv_comp (I := I) (I' := I) (I'' := I) (x : S) hval_diff' hlift_diff)
  rw [hlift_x] at hcompDeriv
  rw [hderiv1] at hcompDeriv
  have hright : (mfderiv I I ((↑) : U → S) x).comp (mfderiv I I lift (x : S)) =
      ContinuousLinearMap.id ℝ (TangentSpace I (x : S)) := hcompDeriv.symm
  intro v
  refine ⟨mfderiv I I lift (x : S) v, ?_⟩
  have hv := congrArg (fun L : TangentSpace I (x : S) →L[ℝ] TangentSpace I (x : S) ↦ L v) hright
  change (mfderiv I I ((↑) : U → S) x) ((mfderiv I I lift (x : S)) v) = v
  exact hv

end RestrictConnection

private noncomputable def extendZero (U : TopologicalSpace.Opens S) (f : C^∞⟮I, U; ℝ⟯) : S → ℝ := by
  classical
  exact fun s ↦ if hs : s ∈ U then f ⟨s, hs⟩ else 0

private lemma extendZero_contMDiffOn (U : TopologicalSpace.Opens S) (f : C^∞⟮I, U; ℝ⟯) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (extendZero U f) (U : Set S) := by
  rw [contMDiffOn_iff_contMDiff_subtypeVal]
  simpa [extendZero] using f.contMDiff

private lemma extendZero_eq_of_mem (U : TopologicalSpace.Opens S) (f : C^∞⟮I, U; ℝ⟯)
    {s : S} (hs : s ∈ U) :
    extendZero U f s = f ⟨s, hs⟩ := by
  simp [extendZero, hs]

private lemma extendZero_add (U : TopologicalSpace.Opens S) (f g : C^∞⟮I, U; ℝ⟯) :
    extendZero U (f + g) = extendZero U f + extendZero U g := by
  funext y
  by_cases hy : y ∈ U <;> simp [extendZero, hy]

private lemma extendZero_smul (U : TopologicalSpace.Opens S) (c : ℝ) (f : C^∞⟮I, U; ℝ⟯) :
    extendZero U (c • f) = c • extendZero U f := by
  funext y
  by_cases hy : y ∈ U <;> simp [extendZero, hy]

private lemma extendZero_mul (U : TopologicalSpace.Opens S) (f g : C^∞⟮I, U; ℝ⟯) :
    extendZero U (f * g) = extendZero U f * extendZero U g := by
  funext y
  by_cases hy : y ∈ U <;> simp [extendZero, hy]

private lemma pullbackBilinearForm_comp_subtypeVal (U : TopologicalSpace.Opens S)
    (φ : S → S') (b : ∀ y : S', TangentSpace I' y →L[ℝ] TangentSpace I' y →L[ℝ] ℝ)
    (x : U) (hφ : MDifferentiableAt I I' φ (x : S)) :
    pullbackBilinearForm I I' (φ ∘ ((↑) : U → S)) b x =
      pullbackBilinearForm I I ((↑) : U → S)
        (fun s : S ↦ pullbackBilinearForm I I' φ b s) x := by
  have hi_diff : MDifferentiableAt I I ((↑) : U → S) x :=
    (contMDiff_subtype_val (n := ∞) (I := I) (U := U)).mdifferentiableAt (by simp)
  ext u v
  simp only [pullbackBilinearForm, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply]
  rw [mfderiv_comp_apply x hφ hi_diff u, mfderiv_comp_apply x hφ hi_diff v]
  rfl

private lemma eventuallyEq_subtype_of_eventuallyEq_extendZero (U : TopologicalSpace.Opens S)
    (f : C^∞⟮I, U; ℝ⟯) {g : C^∞⟮I, S; ℝ⟯} (x : U)
    (hg : ∀ᶠ y in 𝓝 (x : S), g y = extendZero U f y) :
    ∀ᶠ y : U in 𝓝 x, g (y : S) = f y := by
  rw [eventually_nhds_iff] at hg
  obtain ⟨W, hWsub, hWopen, hxW⟩ := hg
  filter_upwards [(continuous_subtype_val.continuousAt (x := x)).preimage_mem_nhds
    (hWopen.mem_nhds hxW)] with y hy
  rw [hWsub (y : S) hy, extendZero_eq_of_mem U f y.2]

private lemma mvfderiv_eq_of_eventuallyEq_extendZero (U : TopologicalSpace.Opens S)
    (f : C^∞⟮I, U; ℝ⟯) {g : C^∞⟮I, S; ℝ⟯} (x : U)
    (hg : ∀ᶠ y in 𝓝 (x : S), g y = extendZero U f y) :
    mvfderiv I (f : U → ℝ) x =
      (mvfderiv I (g : S → ℝ) (x : S)).comp (mfderiv I I ((↑) : U → S) x) := by
  have hev : (fun y : U ↦ g (y : S)) =ᶠ[𝓝 x] (f : U → ℝ) :=
    eventuallyEq_subtype_of_eventuallyEq_extendZero U f x hg
  have hval : g (x : S) = f x := hev.self_of_nhds
  have hmf : mfderiv I 𝓘(ℝ, ℝ) (fun y : U ↦ g (y : S)) x = mfderiv I 𝓘(ℝ, ℝ) (f : U → ℝ) x :=
    hev.mfderiv_eq
  have hg_diff : MDifferentiableAt I 𝓘(ℝ, ℝ) (g : S → ℝ) (x : S) :=
    g.contMDiff.mdifferentiableAt (by simp)
  have hi_diff : MDifferentiableAt I I ((↑) : U → S) x :=
    (contMDiff_subtype_val (n := ∞) (I := I) (U := U)).mdifferentiableAt (by simp)
  have hcomp : mfderiv I 𝓘(ℝ, ℝ) (fun y : U ↦ g (y : S)) x =
      (mfderiv I 𝓘(ℝ, ℝ) (g : S → ℝ) (x : S)).comp (mfderiv I I ((↑) : U → S) x) := by
    simpa [Function.comp_def] using
      (mfderiv_comp (I := I) (I' := I) (I'' := 𝓘(ℝ, ℝ)) (x : U) hg_diff hi_diff)
  simp only [mvfderiv]
  rw [← hval, ← hmf, hcomp, ContinuousLinearMap.comp_assoc]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S]

private lemma exists_extendZero_eventuallyEq (U : TopologicalSpace.Opens S) (f : C^∞⟮I, U; ℝ⟯)
    (x : U) :
    ∃ g : C^∞⟮I, S; ℝ⟯, ∀ᶠ y in 𝓝 (x : S), g y = extendZero U f y := by
  exact exists_contMDiffMap_eventuallyEq I U.isOpen (extendZero_contMDiffOn U f) x.2

private noncomputable def restrictedHessianFun (D : HessianConnection I S)
    (U : TopologicalSpace.Opens S) (f : C^∞⟮I, U; ℝ⟯) :
    ∀ x : U, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  fun x ↦
    let g := Classical.choose (exists_extendZero_eventuallyEq (I := I) (S := S) U f x)
    pullbackBilinearForm I I ((↑) : U → S) (fun s ↦ D.hessian g s) x

private lemma restrictedHessianFun_congr (D : HessianConnection I S)
    (U : TopologicalSpace.Opens S) (f : C^∞⟮I, U; ℝ⟯) (x : U) {g₁ g₂ : C^∞⟮I, S; ℝ⟯}
    (h₁ : ∀ᶠ y in 𝓝 (x : S), g₁ y = extendZero U f y)
    (h₂ : ∀ᶠ y in 𝓝 (x : S), g₂ y = extendZero U f y) :
    pullbackBilinearForm I I ((↑) : U → S) (fun s ↦ D.hessian g₁ s) x =
    pullbackBilinearForm I I ((↑) : U → S) (fun s ↦ D.hessian g₂ s) x := by
  have hg : ∀ᶠ y in 𝓝 (x : S), g₁ y = g₂ y := by
    filter_upwards [h₁, h₂] with y h1 h2
    exact h1.trans h2.symm
  have hD := HessianConnection_hessian_congr D hg
  simp [pullbackBilinearForm, hD]

private lemma restrictedHessianFun_apply_of_eventuallyEq (D : HessianConnection I S)
    (U : TopologicalSpace.Opens S) (f : C^∞⟮I, U; ℝ⟯) (x : U) {g : C^∞⟮I, S; ℝ⟯}
    (hg : ∀ᶠ y in 𝓝 (x : S), g y = extendZero U f y) :
    restrictedHessianFun D U f x =
      pullbackBilinearForm I I ((↑) : U → S) (fun s ↦ D.hessian g s) x := by
  exact restrictedHessianFun_congr D U f x
    (Classical.choose_spec (exists_extendZero_eventuallyEq (I := I) (S := S) U f x)) hg

private lemma restrictedHessianFun_contMDiff (D : HessianConnection I S)
    (U : TopologicalSpace.Opens S) (f : C^∞⟮I, U; ℝ⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : U ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (restrictedHessianFun D U f x)) := by
  intro x₀
  let g₀ : C^∞⟮I, S; ℝ⟯ := Classical.choose (exists_extendZero_eventuallyEq U f x₀)
  have hg₀ : ∀ᶠ z in 𝓝 (x₀ : S), g₀ z = extendZero U f z :=
    Classical.choose_spec (exists_extendZero_eventuallyEq U f x₀)
  let i : C^∞⟮I, U; I, S⟯ := ⟨((↑) : U → S), contMDiff_subtype_val⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : SmoothBilinearForm I U,
      ∀ y : U, b₀ y = pullbackBilinearForm I I i (fun s ↦ D.hessian g₀ s) y ∧
        ∀ u v : TangentSpace I y,
          b₀ y u v = D.hessian g₀ (i y) (mfderiv I I i y u) (mfderiv I I i y v) :=
    FormPullback.exists_smoothBilinearForm_eq_pullback i (D.hessian g₀)
  have hb₀_val : ∀ y : U,
      b₀ y = pullbackBilinearForm I I ((↑) : U → S) (fun s ↦ D.hessian g₀ s) y := by
    intro y
    simpa [i] using (hb₀ y).1
  rw [eventually_nhds_iff] at hg₀
  obtain ⟨W, hWsub, hWopen, hxW⟩ := hg₀
  have hpre : ∀ᶠ y : U in 𝓝 x₀, (y : S) ∈ W :=
    (continuous_subtype_val.continuousAt (x := x₀)).preimage_mem_nhds (hWopen.mem_nhds hxW)
  rw [Bundle.contMDiffAt_section]
  have hb₀_coeff : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun y : U ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : U ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀ ⟨y, b₀ y⟩).2) x₀ :=
    (Bundle.contMDiffAt_section (E := fun y : U ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      (x₀ := x₀)).mp b₀.contMDiff.contMDiffAt
  apply ContMDiffAt.congr_of_eventuallyEq hb₀_coeff
  filter_upwards [hpre] with y hy
  have hy_eventually : ∀ᶠ z in 𝓝 (y : S), g₀ z = extendZero U f z :=
    Filter.mem_of_superset (hWopen.mem_nhds hy) hWsub
  have hy_eq : restrictedHessianFun D U f y = b₀ y := by
    rw [restrictedHessianFun_apply_of_eventuallyEq D U f y hy_eventually, hb₀_val y]
  simp only [hy_eq]

private noncomputable def restrictedHessian (D : HessianConnection I S)
    (U : TopologicalSpace.Opens S) (f : C^∞⟮I, U; ℝ⟯) : SmoothBilinearForm I U :=
  ⟨restrictedHessianFun D U f, restrictedHessianFun_contMDiff D U f⟩

private lemma restrictedHessian_apply_of_eventuallyEq (D : HessianConnection I S)
    (U : TopologicalSpace.Opens S) (f : C^∞⟮I, U; ℝ⟯) (x : U) {g : C^∞⟮I, S; ℝ⟯}
    (hg : ∀ᶠ y in 𝓝 (x : S), g y = extendZero U f y) :
    restrictedHessian D U f x =
      pullbackBilinearForm I I ((↑) : U → S) (fun s ↦ D.hessian g s) x :=
  restrictedHessianFun_apply_of_eventuallyEq D U f x hg

private lemma restrictedHessian_add (D : HessianConnection I S) (U : TopologicalSpace.Opens S)
    (f₁ f₂ : C^∞⟮I, U; ℝ⟯) :
    restrictedHessian D U (f₁ + f₂) = restrictedHessian D U f₁ + restrictedHessian D U f₂ := by
  ext x u v
  let g₁ : C^∞⟮I, S; ℝ⟯ := Classical.choose (exists_extendZero_eventuallyEq U f₁ x)
  let g₂ : C^∞⟮I, S; ℝ⟯ := Classical.choose (exists_extendZero_eventuallyEq U f₂ x)
  have hg₁ : ∀ᶠ y in 𝓝 (x : S), g₁ y = extendZero U f₁ y :=
    Classical.choose_spec (exists_extendZero_eventuallyEq U f₁ x)
  have hg₂ : ∀ᶠ y in 𝓝 (x : S), g₂ y = extendZero U f₂ y :=
    Classical.choose_spec (exists_extendZero_eventuallyEq U f₂ x)
  have hg : ∀ᶠ y in 𝓝 (x : S), (g₁ + g₂) y = extendZero U (f₁ + f₂) y := by
    filter_upwards [hg₁, hg₂] with y h1 h2
    change g₁ y + g₂ y = extendZero U (f₁ + f₂) y
    rw [extendZero_add]
    change g₁ y + g₂ y = extendZero U f₁ y + extendZero U f₂ y
    rw [h1, h2]
  simp only [ContMDiffSection.coe_add, Pi.add_apply, add_apply]
  rw [restrictedHessian_apply_of_eventuallyEq D U (f₁ + f₂) x hg,
      restrictedHessian_apply_of_eventuallyEq D U f₁ x hg₁,
      restrictedHessian_apply_of_eventuallyEq D U f₂ x hg₂]
  simp [pullbackBilinearForm, map_add]

private lemma restrictedHessian_smul (D : HessianConnection I S)
    (U : TopologicalSpace.Opens S) (c : ℝ) (f : C^∞⟮I, U; ℝ⟯) :
    restrictedHessian D U (c • f) = c • restrictedHessian D U f := by
  ext x u v
  let g : C^∞⟮I, S; ℝ⟯ := Classical.choose (exists_extendZero_eventuallyEq U f x)
  have hg : ∀ᶠ y in 𝓝 (x : S), g y = extendZero U f y :=
    Classical.choose_spec (exists_extendZero_eventuallyEq U f x)
  have hcg : ∀ᶠ y in 𝓝 (x : S), (c • g) y = extendZero U (c • f) y := by
    filter_upwards [hg] with y hy
    change c * g y = extendZero U (c • f) y
    rw [extendZero_smul]
    change c * g y = c * extendZero U f y
    rw [hy]
  simp only [ContMDiffSection.coe_smul, Pi.smul_apply, smul_apply]
  rw [restrictedHessian_apply_of_eventuallyEq D U (c • f) x hcg,
      restrictedHessian_apply_of_eventuallyEq D U f x hg]
  simp [pullbackBilinearForm, map_smul]

private lemma restrictedHessian_symm (D : HessianConnection I S)
    (U : TopologicalSpace.Opens S) (f : C^∞⟮I, U; ℝ⟯) (x : U) (u v : TangentSpace I x) :
    restrictedHessian D U f x u v = restrictedHessian D U f x v u := by
  let g : C^∞⟮I, S; ℝ⟯ := Classical.choose (exists_extendZero_eventuallyEq U f x)
  have hg : ∀ᶠ y in 𝓝 (x : S), g y = extendZero U f y :=
    Classical.choose_spec (exists_extendZero_eventuallyEq U f x)
  rw [restrictedHessian_apply_of_eventuallyEq D U f x hg]
  simpa [pullbackBilinearForm] using
    D.symm g (x : S) (mfderiv I I ((↑) : U → S) x u) (mfderiv I I ((↑) : U → S) x v)

private lemma restrictedHessian_mul_self (D : HessianConnection I S)
    (U : TopologicalSpace.Opens S) (f : C^∞⟮I, U; ℝ⟯) (x : U) (u v : TangentSpace I x) :
    restrictedHessian D U (f * f) x u v =
      2 * f x * restrictedHessian D U f x u v +
        2 * (mvfderiv I (f : U → ℝ) x u * mvfderiv I (f : U → ℝ) x v) := by
  let g : C^∞⟮I, S; ℝ⟯ := Classical.choose (exists_extendZero_eventuallyEq U f x)
  have hg : ∀ᶠ y in 𝓝 (x : S), g y = extendZero U f y :=
    Classical.choose_spec (exists_extendZero_eventuallyEq U f x)
  have hgg : ∀ᶠ y in 𝓝 (x : S), (g * g) y = extendZero U (f * f) y := by
    filter_upwards [hg] with y hy
    change g y * g y = extendZero U (f * f) y
    rw [extendZero_mul]
    rw [Pi.mul_apply, hy]
  have hgx : g (x : S) = f x := by
    have h := hg.self_of_nhds
    rw [extendZero_eq_of_mem U f x.2] at h
    exact h
  have hmv := mvfderiv_eq_of_eventuallyEq_extendZero U f x hg
  have hmvu : mvfderiv I (f : U → ℝ) x u =
      mvfderiv I (g : S → ℝ) (x : S) (mfderiv I I ((↑) : U → S) x u) := by
    have := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u) hmv
    simpa [ContinuousLinearMap.comp_apply] using this
  have hmvv : mvfderiv I (f : U → ℝ) x v =
      mvfderiv I (g : S → ℝ) (x : S) (mfderiv I I ((↑) : U → S) x v) := by
    have := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v) hmv
    simpa [ContinuousLinearMap.comp_apply] using this
  rw [restrictedHessian_apply_of_eventuallyEq D U (f * f) x hgg,
      restrictedHessian_apply_of_eventuallyEq D U f x hg]
  simp only [pullbackBilinearForm, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply]
  rw [D.hessian_mul_self g (x : S) (mfderiv I I ((↑) : U → S) x u)
        (mfderiv I I ((↑) : U → S) x v),
      hgx, ← hmvu, ← hmvv]

private noncomputable def restrictConnection (D : HessianConnection I S)
    (U : TopologicalSpace.Opens S) : HessianConnection I U where
  hessian :=
    { toFun := fun f ↦ restrictedHessian D U f
      map_add' := fun f₁ f₂ ↦ restrictedHessian_add D U f₁ f₂
      map_smul' := fun c f ↦ restrictedHessian_smul D U c f }
  symm := fun f x u v ↦ restrictedHessian_symm D U f x u v
  hessian_mul_self := fun f x u v ↦ restrictedHessian_mul_self D U f x u v

private lemma restrictConnection_isAffineMap (D : HessianConnection I S)
    (U : TopologicalSpace.Opens S) :
    IsAffineMap (restrictConnection D U) D ⟨((↑) : U → S), contMDiff_subtype_val⟩ := by
  intro F x
  let i : C^∞⟮I, U; I, S⟯ := ⟨((↑) : U → S), contMDiff_subtype_val⟩
  have hF : ∀ᶠ y in 𝓝 (x : S), F y = extendZero U (F.comp i) y := by
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    rw [extendZero_eq_of_mem U (F.comp i) hy]
    rfl
  exact restrictedHessian_apply_of_eventuallyEq D U (F.comp i) x hF

private lemma eq_restrictConnection_of_isAffineMap (D : HessianConnection I S)
    (U : TopologicalSpace.Opens S) {D' : HessianConnection I U}
    (hD' : IsAffineMap D' D ⟨((↑) : U → S), contMDiff_subtype_val⟩) :
    D' = restrictConnection D U := by
  apply HessianConnection.ext
  ext f x u v
  let i : C^∞⟮I, U; I, S⟯ := ⟨((↑) : U → S), contMDiff_subtype_val⟩
  let g : C^∞⟮I, S; ℝ⟯ := Classical.choose (exists_extendZero_eventuallyEq U f x)
  have hg : ∀ᶠ y in 𝓝 (x : S), g y = extendZero U f y :=
    Classical.choose_spec (exists_extendZero_eventuallyEq U f x)
  have hsub : ∀ᶠ y : U in 𝓝 x, g (y : S) = f y :=
    eventuallyEq_subtype_of_eventuallyEq_extendZero U f x hg
  have hloc : ∀ᶠ y : U in 𝓝 x, f y = (g.comp i) y := by
    filter_upwards [hsub] with y hy
    exact hy.symm
  have hcongr : D'.hessian f x = D'.hessian (g.comp i) x :=
    HessianConnection_hessian_congr D' hloc
  have haff : D'.hessian (g.comp i) x =
      pullbackBilinearForm I I ((↑) : U → S) (fun s ↦ D.hessian g s) x := hD' g x
  have hrest : restrictedHessian D U f x =
      pullbackBilinearForm I I ((↑) : U → S) (fun s ↦ D.hessian g s) x :=
    restrictedHessian_apply_of_eventuallyEq D U f x hg
  rw [hcongr, haff]
  change (pullbackBilinearForm I I ((↑) : U → S) (fun s ↦ D.hessian g s) x) u v =
    (restrictedHessian D U f x) u v
  rw [← hrest]

/-- Check of `IsAffineMap` and of `HessianConnection` on an open subset `U` of `S`: there is exactly
one connection on `U` for which the inclusion is affine. It is the restriction of `D`:
`∇(f|_U) = (∇f)|_U`. -/
theorem existsUnique_isAffineMap_subtypeVal (D : HessianConnection I S) (U : TopologicalSpace.Opens S) :
    ∃! D' : HessianConnection I U, IsAffineMap D' D ⟨((↑) : U → S), contMDiff_subtype_val⟩ := by
  refine ⟨restrictConnection D U, restrictConnection_isAffineMap D U, ?_⟩
  intro D' hD'
  exact eq_restrictConnection_of_isAffineMap D U hD'

variable [IsManifold I' ∞ S']

/-- Check of `IsAffineMapOn`: for `U = S` it is `IsAffineMap`. -/
theorem isAffineMapOn_univ_iff (D : HessianConnection I S) (D' : HessianConnection I' S')
    (φ : C^∞⟮I, S; I', S'⟯) :
    IsAffineMapOn D D' φ Set.univ ↔ IsAffineMap D D' φ := by
  constructor
  · intro h f x
    have hg : ∀ᶠ y in 𝓝 x, (f.comp φ) y = f (φ y) := by
      filter_upwards with y
      rfl
    exact h.2 f (f.comp φ) x (Set.mem_univ x) hg
  · intro h
    refine ⟨φ.contMDiff.contMDiffOn, ?_⟩
    intro f g x _ hg
    have hg' : ∀ᶠ y in 𝓝 x, g y = (f.comp φ) y := by
      filter_upwards [hg] with y hy
      simpa using hy
    rw [HessianConnection_hessian_congr D hg']
    exact h f x

/-- Check of `IsAffineMapOn`: on an open subset `U` it is `IsAffineMap` for the restriction of the
connection to `U`. -/
theorem isAffineMapOn_iff_isAffineMap_restrict (D : HessianConnection I S)
    (D' : HessianConnection I' S') (U : TopologicalSpace.Opens S)
    {DU : HessianConnection I U}
    (hDU : IsAffineMap DU D ⟨((↑) : U → S), contMDiff_subtype_val⟩) (φ : S → S') :
    IsAffineMapOn D D' φ U ↔
      ∃ h : ContMDiff I I' ∞ fun x : U ↦ φ x, IsAffineMap DU D' ⟨fun x : U ↦ φ x, h⟩ := by
  constructor
  · intro hOn
    have hφ_smoothOn : ContMDiffOn I I' ∞ φ (U : Set S) := hOn.1
    let h : ContMDiff I I' ∞ (fun x : U ↦ φ x) :=
      (contMDiffOn_iff_contMDiff_subtypeVal φ U).mp hφ_smoothOn
    refine ⟨h, ?_⟩
    let ψ : C^∞⟮I, U; I', S'⟯ := ⟨fun x : U ↦ φ x, h⟩
    let i : C^∞⟮I, U; I, S⟯ := ⟨((↑) : U → S), contMDiff_subtype_val⟩
    intro f y
    let Fbar : C^∞⟮I, U; ℝ⟯ := f.comp ψ
    let F : C^∞⟮I, S; ℝ⟯ := Classical.choose (exists_extendZero_eventuallyEq U Fbar y)
    have hF : ∀ᶠ z in 𝓝 (y : S), F z = extendZero U Fbar z :=
      Classical.choose_spec (exists_extendZero_eventuallyEq U Fbar y)
    have hFφ : ∀ᶠ z in 𝓝 (y : S), F z = f (φ z) := by
      filter_upwards [hF, U.isOpen.mem_nhds y.2] with z hzF hzU
      rw [hzF, extendZero_eq_of_mem U Fbar hzU]
      rfl
    have hD_F : D.hessian F (y : S) =
        pullbackBilinearForm I I' φ (fun z ↦ D'.hessian f z) (y : S) :=
      hOn.2 f F (y : S) y.2 hFφ
    have hDU_F : DU.hessian (F.comp i) y =
        pullbackBilinearForm I I ((↑) : U → S) (fun s ↦ D.hessian F s) y := hDU F y
    have hloc : ∀ᶠ z : U in 𝓝 y, (f.comp ψ) z = (F.comp i) z := by
      have hpre : ∀ᶠ z : U in 𝓝 y, F (z : S) = extendZero U Fbar (z : S) :=
        (continuous_subtype_val.continuousAt (x := y)).preimage_mem_nhds hF
      filter_upwards [hpre] with z hz
      change f (φ (z : S)) = F (z : S)
      rw [hz, extendZero_eq_of_mem U Fbar z.2]
      rfl
    have hcongr : DU.hessian (f.comp ψ) y = DU.hessian (F.comp i) y :=
      HessianConnection_hessian_congr DU hloc
    have hφ_diff : MDifferentiableAt I I' φ (y : S) :=
      (hφ_smoothOn.contMDiffAt (U.isOpen.mem_nhds y.2)).mdifferentiableAt (by simp)
    have hcomp_pull : pullbackBilinearForm I I' (φ ∘ ((↑) : U → S))
        (fun z ↦ D'.hessian f z) y =
        pullbackBilinearForm I I ((↑) : U → S)
          (fun s : S ↦ pullbackBilinearForm I I' φ (fun z ↦ D'.hessian f z) s) y :=
      pullbackBilinearForm_comp_subtypeVal U φ (fun z ↦ D'.hessian f z) y hφ_diff
    have hcomp_pull_ψ : pullbackBilinearForm I I' ψ (fun z ↦ D'.hessian f z) y =
        pullbackBilinearForm I I ((↑) : U → S)
          (fun s : S ↦ pullbackBilinearForm I I' φ (fun z ↦ D'.hessian f z) s) y := by
      change pullbackBilinearForm I I' (fun x : U ↦ φ x) (fun z ↦ D'.hessian f z) y =
        pullbackBilinearForm I I ((↑) : U → S)
          (fun s : S ↦ pullbackBilinearForm I I' φ (fun z ↦ D'.hessian f z) s) y
      exact hcomp_pull
    have hpull_eq : pullbackBilinearForm I I ((↑) : U → S) (fun s ↦ D.hessian F s) y =
        pullbackBilinearForm I I' ψ (fun z ↦ D'.hessian f z) y := by
      rw [hcomp_pull_ψ]
      ext u v
      simp only [pullbackBilinearForm, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.precomp_apply]
      rw [hD_F]
      rfl
    calc
      DU.hessian (f.comp ψ) y = DU.hessian (F.comp i) y := hcongr
      _ = pullbackBilinearForm I I ((↑) : U → S) (fun s ↦ D.hessian F s) y := hDU_F
      _ = pullbackBilinearForm I I' ψ (fun z ↦ D'.hessian f z) y := hpull_eq
  · rintro ⟨h, hAff⟩
    refine ⟨(contMDiffOn_iff_contMDiff_subtypeVal φ U).mpr h, ?_⟩
    intro f g x hx hg
    let y : U := ⟨x, hx⟩
    let ψ : C^∞⟮I, U; I', S'⟯ := ⟨fun z : U ↦ φ z, h⟩
    let i : C^∞⟮I, U; I, S⟯ := ⟨((↑) : U → S), contMDiff_subtype_val⟩
    have hDU_g : DU.hessian (g.comp i) y =
        pullbackBilinearForm I I ((↑) : U → S) (fun s ↦ D.hessian g s) y := hDU g y
    have hAff_f : DU.hessian (f.comp ψ) y =
        pullbackBilinearForm I I' ψ (fun s ↦ D'.hessian f s) y := hAff f y
    have hloc : ∀ᶠ z : U in 𝓝 y, (g.comp i) z = (f.comp ψ) z := by
      have hpre : ∀ᶠ z : U in 𝓝 y, g (z : S) = f (φ (z : S)) :=
        (continuous_subtype_val.continuousAt (x := y)).preimage_mem_nhds hg
      filter_upwards [hpre] with z hz
      exact hz
    have hcongr : DU.hessian (g.comp i) y = DU.hessian (f.comp ψ) y :=
      HessianConnection_hessian_congr DU hloc
    have hpull : pullbackBilinearForm I I ((↑) : U → S) (fun s ↦ D.hessian g s) y =
        pullbackBilinearForm I I' ψ (fun s ↦ D'.hessian f s) y := by
      rw [← hDU_g, hcongr, hAff_f]
    have hφ_diff : MDifferentiableAt I I' φ x := by
      have hc : ContMDiffAt I I' ∞ φ x := contMDiffAt_subtype_iff.mp (h y)
      exact hc.mdifferentiableAt (by simp)
    have hcomp_pull := pullbackBilinearForm_comp_subtypeVal U φ
      (fun s ↦ D'.hessian f s) y hφ_diff
    have hpull_ψ : pullbackBilinearForm I I' ψ (fun s ↦ D'.hessian f s) y =
        pullbackBilinearForm I I ((↑) : U → S)
          (fun s : S ↦ pullbackBilinearForm I I' φ (fun z : S' ↦ D'.hessian f z) s) y := by
      change pullbackBilinearForm I I' (fun x : U ↦ φ x) (fun s ↦ D'.hessian f s) y =
        pullbackBilinearForm I I ((↑) : U → S)
          (fun s : S ↦ pullbackBilinearForm I I' φ (fun z : S' ↦ D'.hessian f z) s) y
      exact hcomp_pull
    have hpull' : pullbackBilinearForm I I ((↑) : U → S) (fun s ↦ D.hessian g s) y =
        pullbackBilinearForm I I ((↑) : U → S)
          (fun s : S ↦ pullbackBilinearForm I I' φ (fun z : S' ↦ D'.hessian f z) s) y := by
      rw [hpull, hpull_ψ]
    have hsurj : Function.Surjective (mfderiv I I ((↑) : U → S) y) :=
      RestrictConnection.mfderiv_subtype_val_surjective U y
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨u', hu'⟩ := hsurj u
    obtain ⟨v', hv'⟩ := hsurj v
    have hp := congrArg (fun L : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ ↦ L u' v') hpull'
    simpa [pullbackBilinearForm, hu', hv', y] using hp

/-- Check of `HessianConnection.IsConvexOn`: for `U = S` it is `HessianConnection.IsConvex`. -/
theorem isConvexOn_univ_iff (D : HessianConnection I S) (f : C^∞⟮I, S; ℝ⟯) :
    D.IsConvexOn f Set.univ ↔ D.IsConvex f := by
  constructor
  · intro h x u
    exact h.2 f x (Set.mem_univ x) (by filter_upwards with y; rfl) u
  · intro h
    refine ⟨f.contMDiff.contMDiffOn, ?_⟩
    intro g x _ hg u
    rw [HessianConnection_hessian_congr D hg]
    exact h x u

end Kallenberg.Internal.StochasticGeometry
