/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.TraceClocks
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.StochasticGeometry.MaximalDiffusions

/-! # Auxiliary results: Translation of a basis and tensor squares

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.InvariantDiffusions`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

private lemma InvariantFrame.mulInvariantVectorField_isLeftInvariant [LieGroup I ∞ G]
    (v : TangentSpace I (1 : G)) :
    IsLeftInvariantVectorField I (mulInvariantVectorField v) := by
  intro g x
  have h1' : MDifferentiableAt I I (fun y => g * y) (x * 1) :=
    (contMDiffAt_mul_left (I := I) (n := ∞) (a := g) (b := x * 1)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I I (fun y => x * y) 1 :=
    (contMDiffAt_mul_left (I := I) (n := ∞) (a := x) (b := 1)).mdifferentiableAt (by simp)
  have hcomp : @Eq (E →L[ℝ] E)
      (mfderiv I I ((fun y => g * y) ∘ (fun y => x * y)) 1)
      ((mfderiv I I (fun y => g * y) (x * 1)).comp (mfderiv I I (fun y => x * y) 1)) :=
    mfderiv_comp (I := I) (I' := I) (I'' := I)
      (f := fun y => x * y) (g := fun y => g * y) (1 : G) h1' h2
  have hpoint : (mfderiv I I (fun y => g * y) x : E →L[ℝ] E) =
      mfderiv I I (fun y => g * y) (x * 1) :=
    mfderiv_congr_point (h := (mul_one x).symm)
  have hfun : (fun y => (g * x) * y) = (fun y => g * y) ∘ (fun y => x * y) := by
    funext y; simp [mul_assoc]
  have hL : (mfderiv I I ((fun y => g * y) ∘ (fun y => x * y)) 1 : E →L[ℝ] E) =
      mfderiv I I (fun y => (g * x) * y) 1 :=
    mfderiv_congr (f' := fun y => (g * x) * y) hfun.symm
  rw [hL, ← hpoint] at hcomp
  have hv := congrArg (fun L : E →L[ℝ] E => L v) hcomp
  exact hv.symm

private lemma InvariantFrame.mulInvariantVectorField_one [LieGroup I ∞ G]
    (v : TangentSpace I (1 : G)) :
    mulInvariantVectorField v 1 = v := by
  unfold mulInvariantVectorField
  have h : (fun y : G => (1 : G) * y) = id := by funext y; simp
  rw [h, mfderiv_id]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private lemma InvariantFrame.contMDiff_mulInvariantVectorField_top [LieGroup I ∞ G]
    (v : TangentSpace I (1 : G)) :
    CMDiff ∞ (T% fun g => mulInvariantVectorField v g) := by
  let fg : G → TangentBundle I G := fun g => Bundle.TotalSpace.mk' E g 0
  have sfg : CMDiff ∞ fg := Bundle.contMDiff_zeroSection ℝ (TangentSpace I)
  let fv : G → TangentBundle I G := fun _ => Bundle.TotalSpace.mk' E 1 v
  have sfv : CMDiff ∞ fv := contMDiff_const
  let F₁ : G → (TangentBundle I G × TangentBundle I G) := fun g => (fg g, fv g)
  have S₁ : CMDiff ∞ F₁ := sfg.prodMk sfv
  let F₂ : (TangentBundle I G × TangentBundle I G) → TangentBundle (I.prod I) (G × G) :=
    (equivTangentBundleProd I G I G).symm
  have S₂ : CMDiff ∞ F₂ := contMDiff_equivTangentBundleProd_symm
  let F₃ : TangentBundle (I.prod I) (G × G) → TangentBundle I G :=
    tangentMap% (fun (p : G × G) => p.1 * p.2)
  have S₃ : CMDiff ∞ F₃ := by
    apply ContMDiff.contMDiff_tangentMap _ (m := ∞) le_rfl
    exact contMDiff_mul I ∞
  let S := (S₃.comp S₂).comp S₁
  convert! S with g
  · simp [F₁, F₂, F₃, fg, fv]
  · simp only [Function.comp_apply, tangentMap, F₃, F₂, F₁, fg, fv]
    rw [mfderiv_prod_eq_add_apply ((contMDiff_mul I ∞).mdifferentiableAt (by simp))]
    simp +instances [mulInvariantVectorField]

/-- Every tangent vector at the identity is the value at the identity of a smooth left-invariant
vector field. -/
theorem InvariantFrame.frame [LieGroup I ∞ G] (v : TangentSpace I (1 : G)) :
    ∃ a : Cₛ^∞⟮I; E, (TangentSpace I : G → Type _)⟯,
      IsLeftInvariantVectorField I a ∧ a 1 = v := by
  let a : Cₛ^∞⟮I; E, (TangentSpace I : G → Type _)⟯ :=
    ⟨fun g => mulInvariantVectorField v g, InvariantFrame.contMDiff_mulInvariantVectorField_top v⟩
  refine ⟨a, ?_, ?_⟩
  · intro g x
    exact InvariantFrame.mulInvariantVectorField_isLeftInvariant v g x
  · exact InvariantFrame.mulInvariantVectorField_one v

/-- Check of `IsLeftInvariantVectorField`: these are the invariant fields of Mathlib. -/
theorem isLeftInvariantVectorField_iff [LieGroup I ∞ G] (a : ∀ x : G, TangentSpace I x) :
    IsLeftInvariantVectorField I a ↔ a = mulInvariantVectorField (a 1) := by
  constructor
  · intro ha
    funext g
    have h1 := ha g 1
    rw [mul_one] at h1
    exact h1.symm
  · intro h g x
    rw [congrFun h x, congrFun h (g * x)]
    exact InvariantFrame.mulInvariantVectorField_isLeftInvariant (a 1) g x

/-- Check of `IsLeftInvariantTensorField`: if the vector field `a` is left-invariant, then so is the
tensor field `a ⊗ a`, that is, `b ↦ b(a, a)`. -/
theorem IsLeftInvariantVectorField_isLeftInvariantTensorField {a : ∀ x : G, TangentSpace I x}
    (ha : IsLeftInvariantVectorField I a)
    {c : ∀ x : G, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hc : ∀ x b, c x b = b (a x) (a x)) :
    IsLeftInvariantTensorField I c := by
  intro g x b
  rw [hc (g * x) b, hc x]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply]
  rw [ha g x]

end Kallenberg.Internal.StochasticGeometry
