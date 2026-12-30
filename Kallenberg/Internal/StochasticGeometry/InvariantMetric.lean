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
public import Kallenberg.Internal.StochasticGeometry.InvariantFrame
import Kallenberg.Internal.StochasticGeometry.FrameCalculus
import Kallenberg.Internal.StochasticGeometry.LieTensor
import Kallenberg.Internal.StochasticGeometry.TensorImage
import Kallenberg.StochasticGeometry.MetricCalculus

/-! # Auxiliary results: Extending an inner product

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.InvariantDiffusions`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- The canonical continuous linear equiv from a tangent space to the model space. -/
private noncomputable def toE (I : ModelWithCorners ℝ E H) (x : G) (u : TangentSpace I x) : E :=
  tangentSpaceCastModel I x u

/-- The canonical continuous linear equiv from the model space to a tangent space. -/
private noncomputable def toT (I : ModelWithCorners ℝ E H) (x : G) (u : E) : TangentSpace I x :=
  (tangentSpaceCastModel I x).symm u

omit [Group G] in
/-- `toT` is the inverse of `toE`. -/
private lemma toT_toE (I : ModelWithCorners ℝ E H) (x : G) (u : TangentSpace I x) :
    toT I x (toE I x u) = u :=
  (tangentSpaceCastModel I x).symm_apply_apply u

omit [Group G] in
/-- `toE` is the inverse of `toT`. -/
private lemma toE_toT (I : ModelWithCorners ℝ E H) (x : G) (u : E) :
    toE I x (toT I x u) = u :=
  (tangentSpaceCastModel I x).apply_symm_apply u

/-- The derivative at `x` of left multiplication by `g`, viewed as a map between the model space `E`
and itself. -/
private noncomputable def dLAt (I : ModelWithCorners ℝ E H) (g x : G) : E →L[ℝ] E :=
  mfderiv I I (fun y : G => g * y) x

/-- The derivative at `1` of left multiplication by `x`, viewed as a map between the model space `E`
and itself. -/
private noncomputable def dL (I : ModelWithCorners ℝ E H) (x : G) : E →L[ℝ] E :=
  dLAt I x 1

/-- The derivative at `x` of left multiplication by `x⁻¹`, viewed as a map between the model space
`E` and itself. -/
private noncomputable def dInvL (I : ModelWithCorners ℝ E H) (x : G) : E →L[ℝ] E :=
  dLAt I x⁻¹ x

/-- At the identity, left multiplication is the identity map. -/
private lemma dLAt_one_left (x : G) : dLAt I 1 x = ContinuousLinearMap.id ℝ E := by
  have h : (fun y : G => (1 : G) * y) = id := by funext y; simp
  change (mfderiv I I (fun y : G => (1 : G) * y) x : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E
  rw [h]
  exact mfderiv_id

/-- At the identity, `dL` is the identity map. -/
private lemma dL_one : dL I (1 : G) = ContinuousLinearMap.id ℝ E :=
  dLAt_one_left (I := I) 1

/-- At the identity, `dInvL` is the identity map. -/
private lemma dInvL_one : dInvL I (1 : G) = ContinuousLinearMap.id ℝ E := by
  change dLAt I (1 : G)⁻¹ 1 = ContinuousLinearMap.id ℝ E
  rw [inv_one]
  exact dLAt_one_left (I := I) 1

/-- A pull-back of a continuous bilinear form on `E` along a continuous linear map. -/
private noncomputable def pullbackE (L : E →L[ℝ] E) (b : E →L[ℝ] E →L[ℝ] ℝ) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  ((L.precomp ℝ).comp (b.comp L))

/-- Evaluation of `pullbackE`. -/
private lemma pullbackE_apply (L : E →L[ℝ] E) (b : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) :
    pullbackE L b u v = b (L u) (L v) := by
  simp [pullbackE, ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply]

/-- Pull-backs of continuous bilinear forms compose contravariantly. -/
private lemma pullbackE_comp (L M : E →L[ℝ] E) (b : E →L[ℝ] E →L[ℝ] ℝ) :
    pullbackE M (pullbackE L b) = pullbackE (L.comp M) b := by
  ext u v
  simp [pullbackE_apply]

section LieGroupHelpers

variable [LieGroup I ∞ G]

/-- The chain rule for left translations: `dL_g(x) ∘ dL_x(1) = dL_{gx}(1)`. -/
private lemma dLAt_comp (g x : G) :
    (dLAt I g x).comp (dL I x) = dL I (g * x) := by
  have h1 : MDifferentiableAt I I (fun y : G => g * y) (x * 1) :=
    (contMDiffAt_mul_left (I := I) (n := ∞) (a := g) (b := x * 1)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I I (fun y : G => x * y) 1 :=
    (contMDiffAt_mul_left (I := I) (n := ∞) (a := x) (b := 1)).mdifferentiableAt (by simp)
  have hcomp : @Eq (E →L[ℝ] E)
      (mfderiv I I ((fun y : G => g * y) ∘ (fun y : G => x * y)) 1)
      ((mfderiv I I (fun y : G => g * y) (x * 1)).comp
        (mfderiv I I (fun y : G => x * y) 1)) :=
    mfderiv_comp (I := I) (I' := I) (I'' := I)
      (f := fun y : G => x * y) (g := fun y : G => g * y) (x := (1 : G)) h1 h2
  have hfun : (fun y : G => (g * x) * y) =
      (fun y : G => g * y) ∘ (fun y : G => x * y) := by
    funext y; simp [mul_assoc]
  have hL : @Eq (E →L[ℝ] E)
      (mfderiv I I ((fun y : G => g * y) ∘ (fun y : G => x * y)) 1)
      (mfderiv I I (fun y : G => (g * x) * y) 1) :=
    mfderiv_congr (f' := fun y : G => (g * x) * y) hfun.symm
  have hpoint : @Eq (E →L[ℝ] E)
      (mfderiv I I (fun y : G => g * y) x)
      (mfderiv I I (fun y : G => g * y) (x * 1)) :=
    mfderiv_congr_point (h := (mul_one x).symm)
  rw [hL, ← hpoint] at hcomp
  exact hcomp.symm

/-- The chain rule for left translations and inverses: `dL_{(gx)⁻¹}(gx) ∘ dL_g(x) = dL_{x⁻¹}(x)`. -/
private lemma dInvL_comp_dLAt_left (g x : G) :
    (dInvL I (g * x)).comp (dLAt I g x) = dInvL I x := by
  have h1 : MDifferentiableAt I I (fun y : G => g * y) x :=
    (contMDiffAt_mul_left (I := I) (n := ∞) (a := g) (b := x)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I I (fun y : G => (g * x)⁻¹ * y) (g * x) :=
    (contMDiffAt_mul_left (I := I) (n := ∞) (a := (g * x)⁻¹) (b := g * x)).mdifferentiableAt (by simp)
  have hcomp : @Eq (E →L[ℝ] E)
      (mfderiv I I ((fun y : G => (g * x)⁻¹ * y) ∘ (fun y : G => g * y)) x)
      ((mfderiv I I (fun y : G => (g * x)⁻¹ * y) (g * x)).comp
        (mfderiv I I (fun y : G => g * y) x)) :=
    mfderiv_comp (I := I) (I' := I) (I'' := I)
      (f := fun y : G => g * y) (g := fun y : G => (g * x)⁻¹ * y) (x := x) h2 h1
  have hfun : (fun y : G => (g * x)⁻¹ * y) ∘ (fun y : G => g * y) =
      (fun y : G => x⁻¹ * y) := by
    funext y
    simp only [Function.comp_apply]
    group
  have hL : @Eq (E →L[ℝ] E)
      (mfderiv I I ((fun y : G => (g * x)⁻¹ * y) ∘ (fun y : G => g * y)) x)
      (mfderiv I I (fun y : G => x⁻¹ * y) x) :=
    mfderiv_congr (f' := fun y : G => x⁻¹ * y) hfun
  rw [hL] at hcomp
  exact hcomp.symm

/-- The chain rule for left translations and inverses: `dL_{x⁻¹}(x) ∘ dL_x(1) = id`. -/
private lemma dInvL_comp_dL (x : G) :
    (dInvL I x).comp (dL I x) = ContinuousLinearMap.id ℝ E := by
  have h1 : MDifferentiableAt I I (fun y : G => x⁻¹ * y) (x * 1) :=
    (contMDiffAt_mul_left (I := I) (n := ∞) (a := x⁻¹) (b := x * 1)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I I (fun y : G => x * y) 1 :=
    (contMDiffAt_mul_left (I := I) (n := ∞) (a := x) (b := 1)).mdifferentiableAt (by simp)
  have hcomp : @Eq (E →L[ℝ] E)
      (mfderiv I I ((fun y : G => x⁻¹ * y) ∘ (fun y : G => x * y)) 1)
      ((mfderiv I I (fun y : G => x⁻¹ * y) (x * 1)).comp
        (mfderiv I I (fun y : G => x * y) 1)) :=
    mfderiv_comp (I := I) (I' := I) (I'' := I)
      (f := fun y : G => x * y) (g := fun y : G => x⁻¹ * y) (x := (1 : G)) h1 h2
  have hfun : (fun y : G => x⁻¹ * y) ∘ (fun y : G => x * y) = id := by
    funext y; simp
  have hL : @Eq (E →L[ℝ] E)
      (mfderiv I I ((fun y : G => x⁻¹ * y) ∘ (fun y : G => x * y)) 1)
      (mfderiv I I (id : G → G) 1) :=
    mfderiv_congr (f' := id) hfun
  have hpoint : @Eq (E →L[ℝ] E)
      (mfderiv I I (fun y : G => x⁻¹ * y) (x * 1))
      (mfderiv I I (fun y : G => x⁻¹ * y) x) :=
    mfderiv_congr_point (h := mul_one x)
  rw [hL, hpoint] at hcomp
  ext w
  have hw := congrArg (fun L : E →L[ℝ] E => L w) hcomp.symm
  have hmf : (mfderiv I I (id : G → G) 1 : E →L[ℝ] E) w = w := by
    rw [show (mfderiv I I (id : G → G) 1 : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E from mfderiv_id]
    exact ContinuousLinearMap.id_apply (w : E)
  dsimp only [dInvL, dL, dLAt, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  exact hw.trans hmf

/-- The chain rule for left translations and inverses: `dL_x(1) ∘ dL_{x⁻¹}(x) = id`. -/
private lemma dL_comp_dInvL (x : G) :
    (dL I x).comp (dInvL I x) = ContinuousLinearMap.id ℝ E := by
  have h1 : MDifferentiableAt I I (fun y : G => x⁻¹ * y) x :=
    (contMDiffAt_mul_left (I := I) (n := ∞) (a := x⁻¹) (b := x)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I I (fun y : G => x * y) (x⁻¹ * x) :=
    (contMDiffAt_mul_left (I := I) (n := ∞) (a := x) (b := x⁻¹ * x)).mdifferentiableAt (by simp)
  have hcomp : @Eq (E →L[ℝ] E)
      (mfderiv I I ((fun y : G => x * y) ∘ (fun y : G => x⁻¹ * y)) x)
      ((mfderiv I I (fun y : G => x * y) (x⁻¹ * x)).comp
        (mfderiv I I (fun y : G => x⁻¹ * y) x)) :=
    mfderiv_comp (I := I) (I' := I) (I'' := I)
      (f := fun y : G => x⁻¹ * y) (g := fun y : G => x * y) (x := x) h2 h1
  have hfun : (fun y : G => x * y) ∘ (fun y : G => x⁻¹ * y) = id := by
    funext y; simp
  have hL : @Eq (E →L[ℝ] E)
      (mfderiv I I ((fun y : G => x * y) ∘ (fun y : G => x⁻¹ * y)) x)
      (mfderiv I I (id : G → G) x) :=
    mfderiv_congr (f' := id) hfun
  have hpoint : @Eq (E →L[ℝ] E)
      (mfderiv I I (fun y : G => x * y) (x⁻¹ * x))
      (mfderiv I I (fun y : G => x * y) 1) :=
    mfderiv_congr_point (h := inv_mul_cancel x)
  rw [hL, hpoint] at hcomp
  ext w
  have hw := congrArg (fun L : E →L[ℝ] E => L w) hcomp.symm
  have hmf : (mfderiv I I (id : G → G) x : E →L[ℝ] E) w = w := by
    rw [show (mfderiv I I (id : G → G) x : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E from mfderiv_id]
    exact ContinuousLinearMap.id_apply (w : E)
  dsimp only [dInvL, dL, dLAt, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  exact hw.trans hmf

/-- The inverse of the derivative at the identity of left multiplication by `x` is the derivative at
`x` of left multiplication by `x⁻¹`. -/
private lemma dL_inverse (x : G) : (dL I x).inverse = dInvL I x :=
  ContinuousLinearMap.inverse_eq (dL_comp_dInvL x) (dInvL_comp_dL x)

omit [LieGroup I ∞ G] in
/-- The pull-back of the inner product `b` at the identity, by left multiplication by `x⁻¹`. -/
private noncomputable def identityPullback
    (I : ModelWithCorners ℝ E H) (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ) (x : G) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (((tangentSpaceCastModel I x : TangentSpace I x →L[ℝ] E).precomp ℝ)).comp
    ((pullbackE (dInvL I x) (b : E →L[ℝ] E →L[ℝ] ℝ)).comp
      (tangentSpaceCastModel I x : TangentSpace I x →L[ℝ] E))

omit [LieGroup I ∞ G] in
/-- Evaluation of `identityPullback`. -/
private lemma identityPullback_apply
    (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ) (x : G)
    (u v : TangentSpace I x) :
    identityPullback I b x u v =
      (b : E →L[ℝ] E →L[ℝ] ℝ) (dInvL I x (toE I x u)) (dInvL I x (toE I x v)) :=
  pullbackE_apply (dInvL I x) (b : E →L[ℝ] E →L[ℝ] ℝ) (toE I x u) (toE I x v)

omit [LieGroup I ∞ G] in
/-- At the identity, `identityPullback` is `b`. -/
private lemma identityPullback_one
    (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ)
    (u v : TangentSpace I (1 : G)) :
    identityPullback I b 1 u v = b u v := by
  rw [identityPullback_apply]
  have hu : dInvL I (1 : G) (toE I 1 u) = (u : E) := by
    rw [dInvL_one]
    exact ContinuousLinearMap.id_apply (toE I 1 u)
  have hv : dInvL I (1 : G) (toE I 1 v) = (v : E) := by
    rw [dInvL_one]
    exact ContinuousLinearMap.id_apply (toE I 1 v)
  rw [hu, hv]

end LieGroupHelpers

section SmoothMetric

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G]

/-- The field `identityPullback b` is smooth as a bilinear form. -/
private lemma identityPullback_exists_smooth
    (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ) :
    ∃ β : SmoothBilinearForm I G, ∀ (x : G) (u v : TangentSpace I x),
      β x u v = identityPullback I b x u v := by
  classical
  obtain ⟨β, hβ⟩ := FrameCalculus.exists_smoothBilinearForm_eq (I := I) (S := G)
    (identityPullback I b) (by
      intro x₀ v w hv hw
      let e := trivializationAt E (TangentSpace I) x₀
      have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
      let eC : G → E →L[ℝ] E := fun x => (e.continuousLinearMapAt ℝ x : E →L[ℝ] E)
      let eS : G → E →L[ℝ] E := fun x => (e.symmL ℝ x : E →L[ℝ] E)
      let basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.finBasis ℝ E
      let frame : Fin (Module.finrank ℝ E) → Cₛ^∞⟮I; E, (TangentSpace I : G → Type _)⟯ :=
        fun i => (InvariantFrame.frame (I := I) (basis i)).choose
      have hframe_left (i : Fin (Module.finrank ℝ E)) :
          IsLeftInvariantVectorField I (frame i) :=
        (InvariantFrame.frame (I := I) (basis i)).choose_spec.1
      have hframe_one (i : Fin (Module.finrank ℝ E)) : frame i 1 = basis i :=
        (InvariantFrame.frame (I := I) (basis i)).choose_spec.2
      have hframe_apply (i : Fin (Module.finrank ℝ E)) (x : G) :
          toE I x (frame i x) = dL I x (basis i) := by
        have h := hframe_left i x (1 : G)
        rw [hframe_one i, mul_one] at h
        exact (congrArg (toE I x) h.symm).trans rfl
      let A : G → E →L[ℝ] E := fun x => (eC x).comp (dL I x)
      have hci (i : Fin (Module.finrank ℝ E)) : ContMDiffAt I 𝓘(ℝ, E) ∞
          (fun x => eC x (toE I x (frame i x))) x₀ := by
        have hsec : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
            (fun x => (⟨x, frame i x⟩ : TangentBundle I G)) x₀ :=
          (frame i).contMDiff x₀
        have h := (e.contMDiffAt_section_iff hx₀).1 hsec
        have heq : (fun x => eC x (toE I x (frame i x))) =ᶠ[𝓝 x₀]
            (fun x => (e ⟨x, frame i x⟩).2) := by
          filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
          have hval := e.continuousLinearMapAt_apply_of_mem ℝ hx (frame i x)
          rw [← hval]
          rfl
        exact h.congr_of_eventuallyEq heq
      have hA_eq : ∀ x, A x = ∑ i, (LinearMap.toContinuousLinearMap (basis.coord i)).smulRight
          (eC x (toE I x (frame i x))) := by
        intro x
        ext w
        calc
          A x w = eC x (dL I x w) := rfl
          _ = eC x (dL I x (∑ i, basis.repr w i • basis i)) := by
                rw [basis.sum_repr w]
          _ = eC x (∑ i, basis.repr w i • dL I x (basis i)) := by
                congr 1
                simp only [map_sum, map_smul]
          _ = eC x (∑ i, basis.repr w i • toE I x (frame i x)) := by
                congr 1
                exact Finset.sum_congr rfl fun i _ => by rw [hframe_apply]
          _ = ∑ i, basis.repr w i • eC x (toE I x (frame i x)) := by
                simp only [map_sum, map_smul]
          _ = (∑ i, (LinearMap.toContinuousLinearMap (basis.coord i)).smulRight
                (eC x (toE I x (frame i x)))) w := by
                simp [ContinuousLinearMap.smulRight_apply, Module.Basis.coord_apply]
      have hA_smooth : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ A x₀ := by
        have hfun : A = fun x => ∑ i, (LinearMap.toContinuousLinearMap (basis.coord i)).smulRight
            (eC x (toE I x (frame i x))) := funext hA_eq
        rw [hfun]
        refine ContMDiffAt.sum fun i _ => ?_
        have hconst : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) ∞
            (fun _ : G => ContinuousLinearMap.smulRightL ℝ E E
              (LinearMap.toContinuousLinearMap (basis.coord i))) x₀ :=
          contMDiffAt_const
        exact hconst.clm_apply (hci i)
      have he_inv (x : G) (hx : x ∈ e.baseSet) : (eC x).IsInvertible := by
        have h_old : (e.continuousLinearMapAt ℝ x).IsInvertible := by
          rw [← e.coe_continuousLinearEquivAt_eq' hx]
          exact ContinuousLinearMap.isInvertible_equiv
        rcases h_old with ⟨A0, hA0⟩
        refine ⟨(tangentSpaceCastModel I x).symm.trans A0, ?_⟩
        ext z
        change (A0 : TangentSpace I x →L[ℝ] E) (toT I x z) = eC x z
        rw [hA0]
        rfl
      have hA_invertible (x : G) (hx : x ∈ e.baseSet) : (A x).IsInvertible := by
        exact (he_inv x hx).comp
          (ContinuousLinearMap.IsInvertible.of_inverse (dL_comp_dInvL (I := I) x)
            (dInvL_comp_dL (I := I) x))
      have heC_eS (x : G) (hx : x ∈ e.baseSet) (z : E) : eC x (eS x z) = z := by
        change e.continuousLinearMapAt ℝ x (e.symmL ℝ x z) = z
        exact e.continuousLinearMapAt_symmL hx z
      have hA_inverse_apply (x : G) (hx : x ∈ e.baseSet) (z : E) :
          (A x).inverse z = dInvL I x (eS x z) := by
        refine ((hA_invertible x hx).inverse_apply_eq).2 ?_
        change z = eC x (dL I x (dInvL I x (eS x z)))
        have hcomp : dL I x (dInvL I x (eS x z)) = eS x z :=
          congrArg (fun L : E →L[ℝ] E => L (eS x z)) (dL_comp_dInvL (I := I) x)
        rw [hcomp]
        exact (heC_eS x hx z).symm
      have hAinv_smooth : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ (fun x => (A x).inverse) x₀ := by
        have : CompleteSpace E := FiniteDimensional.complete ℝ E
        have hinv : ContDiffAt ℝ ∞
            (ContinuousLinearMap.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) (A x₀) :=
          (hA_invertible x₀ hx₀).contDiffAt_map_inverse
        exact hinv.contMDiffAt.comp x₀ hA_smooth
      have hvc : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun x => eC x (toE I x (v x))) x₀ := by
        have h := (e.contMDiffAt_section_iff hx₀).1 hv.self_of_nhds
        have heq : (fun x => eC x (toE I x (v x))) =ᶠ[𝓝 x₀]
            (fun x => (e ⟨x, v x⟩).2) := by
          filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
          have hval := e.continuousLinearMapAt_apply_of_mem ℝ hx (v x)
          rw [← hval]
          rfl
        exact h.congr_of_eventuallyEq heq
      have hwc : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun x => eC x (toE I x (w x))) x₀ := by
        have h := (e.contMDiffAt_section_iff hx₀).1 hw.self_of_nhds
        have heq : (fun x => eC x (toE I x (w x))) =ᶠ[𝓝 x₀]
            (fun x => (e ⟨x, w x⟩).2) := by
          filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
          have hval := e.continuousLinearMapAt_apply_of_mem ℝ hx (w x)
          rw [← hval]
          rfl
        exact h.congr_of_eventuallyEq heq
      have hveq_smooth : ContMDiffAt I 𝓘(ℝ, E) ∞
          (fun x => (A x).inverse (eC x (toE I x (v x)))) x₀ :=
        hAinv_smooth.clm_apply hvc
      have hweq_smooth : ContMDiffAt I 𝓘(ℝ, E) ∞
          (fun x => (A x).inverse (eC x (toE I x (w x)))) x₀ :=
        hAinv_smooth.clm_apply hwc
      let bE : E →L[ℝ] E →L[ℝ] ℝ := b
      have hRHS : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
          (fun x => bE ((A x).inverse (eC x (toE I x (v x))))
            ((A x).inverse (eC x (toE I x (w x))))) x₀ := by
        have hb : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (fun _ : G => bE) x₀ :=
          contMDiffAt_const
        have h1 : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞
            (fun x => bE ((A x).inverse (eC x (toE I x (v x))))) x₀ :=
          hb.clm_apply hveq_smooth
        exact h1.clm_apply hweq_smooth
      have heventual : (fun x => identityPullback I b x (v x) (w x)) =ᶠ[𝓝 x₀]
          (fun x => bE ((A x).inverse (eC x (toE I x (v x))))
            ((A x).inverse (eC x (toE I x (w x))))) := by
        filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
        rw [identityPullback_apply]
        have h1 : (A x).inverse (eC x (toE I x (v x))) = dInvL I x (toE I x (v x)) := by
          rw [hA_inverse_apply x hx]
          congr 1
          have h := e.symmL_continuousLinearMapAt (R := ℝ) hx (v x)
          exact congrArg (toE I x) h
        have h2 : (A x).inverse (eC x (toE I x (w x))) = dInvL I x (toE I x (w x)) := by
          rw [hA_inverse_apply x hx]
          congr 1
          have h := e.symmL_continuousLinearMapAt (R := ℝ) hx (w x)
          exact congrArg (toE I x) h
        rw [← h1, ← h2]
        rfl
      exact hRHS.congr_of_eventuallyEq heventual)
  exact ⟨β, fun x u v => by rw [hβ x]⟩

end SmoothMetric

/-- Every inner product on the tangent space at the identity is that of exactly one left-invariant
metric. -/
theorem existsUnique_isLeftInvariantMetric [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ)
    (hs : ∀ u v, b u v = b v u) (hp : ∀ u, u ≠ 0 → 0 < b u u) :
    ∃! ρ : SmoothRiemannianMetric I G, IsLeftInvariantMetric ρ ∧ ρ.inner 1 = b := by
  classical
  obtain ⟨β, hβ⟩ := identityPullback_exists_smooth (I := I) (G := G) b
  have hβ_symm : ∀ (x : G) (u v : TangentSpace I x), β x u v = β x v u := by
    intro x u v
    rw [hβ x u v, hβ x v u, identityPullback_apply, identityPullback_apply]
    exact hs (toT I (1 : G) (dInvL I x (toE I x u)))
      (toT I (1 : G) (dInvL I x (toE I x v)))
  have hβ_pos : ∀ (x : G) (u : TangentSpace I x), u ≠ 0 → 0 < β x u u := by
    intro x u hu
    rw [hβ x u u, identityPullback_apply]
    have hne : toT I (1 : G) (dInvL I x (toE I x u)) ≠ 0 := by
      intro hzero
      have hzeroE : dInvL I x (toE I x u) = 0 := by
        have h := congrArg (toE I (1 : G)) hzero
        rw [toE_toT] at h
        have h0 : toE I (1 : G) (0 : TangentSpace I (1 : G)) = (0 : E) := rfl
        rwa [h0] at h
      have hleft : dL I x (dInvL I x (toE I x u)) = toE I x u :=
        congrArg (fun L : E →L[ℝ] E => L (toE I x u)) (dL_comp_dInvL (I := I) x)
      rw [hzeroE, map_zero] at hleft
      have huzero : u = 0 := by
        have h := congrArg (toT I x) hleft.symm
        rw [toT_toE] at h
        have h0 : toT I x (0 : E) = (0 : TangentSpace I x) := rfl
        rwa [h0] at h
      exact hu huzero
    exact hp (toT I (1 : G) (dInvL I x (toE I x u))) hne
  obtain ⟨ρ, hρ⟩ := Kallenberg.exists_smoothRiemannianMetric_eq β hβ_symm hβ_pos
  have hρ_inner (x : G) : ρ.inner x = β x := by
    have h := congrArg (fun f : SmoothBilinearForm I G => f x) hρ
    simpa [Bundle.ContMDiffRiemannianMetric.toSmoothBilinearForm] using h
  refine ⟨ρ, ?_, ?_⟩
  · constructor
    · intro g x u v
      rw [hρ_inner (g * x), hρ_inner x]
      rw [hβ (g * x) (mfderiv I I (fun y : G => g * y) x u)
          (mfderiv I I (fun y : G => g * y) x v), hβ x u v]
      simp only [identityPullback_apply]
      rw [show toE I (g * x) (mfderiv I I (fun y : G => g * y) x u) =
          dLAt I g x (toE I x u) from rfl,
        show toE I (g * x) (mfderiv I I (fun y : G => g * y) x v) =
          dLAt I g x (toE I x v) from rfl]
      have hu : dInvL I (g * x) (dLAt I g x (toE I x u)) = dInvL I x (toE I x u) :=
        congrArg (fun L : E →L[ℝ] E => L (toE I x u)) (dInvL_comp_dLAt_left (I := I) g x)
      have hv : dInvL I (g * x) (dLAt I g x (toE I x v)) = dInvL I x (toE I x v) :=
        congrArg (fun L : E →L[ℝ] E => L (toE I x v)) (dInvL_comp_dLAt_left (I := I) g x)
      rw [hu, hv]
    · ext u v
      rw [hρ_inner 1, hβ 1 u v]
      exact identityPullback_one b u v
  · intro ρ' hρ'
    have hρ'_inner : ∀ (x : G) (u v : TangentSpace I x), ρ'.inner x u v = ρ.inner x u v := by
      intro x u v
      have hleft := hρ'.1 x (1 : G) (toT I (1 : G) (dInvL I x (toE I x u)))
        (toT I (1 : G) (dInvL I x (toE I x v)))
      rw [mul_one] at hleft
      change ρ'.inner x (dL I x (toT I (1 : G) (dInvL I x (toE I x u))))
          (dL I x (toT I (1 : G) (dInvL I x (toE I x v)))) =
        ρ'.inner 1 (toT I (1 : G) (dInvL I x (toE I x u)))
          (toT I (1 : G) (dInvL I x (toE I x v))) at hleft
      have hu : dL I x (toT I (1 : G) (dInvL I x (toE I x u))) = u := by
        have h1 : dL I x (toT I (1 : G) (dInvL I x (toE I x u))) =
            toT I x (dL I x (dInvL I x (toE I x u))) := by
          rfl
        have h2 : dL I x (dInvL I x (toE I x u)) = toE I x u :=
          congrArg (fun L : E →L[ℝ] E => L (toE I x u)) (dL_comp_dInvL (I := I) x)
        rw [h1, h2, toT_toE]
      have hv : dL I x (toT I (1 : G) (dInvL I x (toE I x v))) = v := by
        have h1 : dL I x (toT I (1 : G) (dInvL I x (toE I x v))) =
            toT I x (dL I x (dInvL I x (toE I x v))) := by
          rfl
        have h2 : dL I x (dInvL I x (toE I x v)) = toE I x v :=
          congrArg (fun L : E →L[ℝ] E => L (toE I x v)) (dL_comp_dInvL (I := I) x)
        rw [h1, h2, toT_toE]
      rw [hu, hv] at hleft
      rw [hρ'.2] at hleft
      rw [hleft, hρ_inner x, hβ x u v, identityPullback_apply]
      rfl
    have hinner : ρ'.inner = ρ.inner := by
      funext x
      ext u v
      exact hρ'_inner x u v
    cases ρ' with
    | mk i₁ s₁ p₁ v₁ c₁ =>
      cases ρ with
      | mk i₂ s₂ p₂ v₂ c₂ =>
        dsimp only at hinner
        subst hinner
        congr 1

section TensorHelpers

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G]

/-- Any continuous bilinear form on a finite-dimensional space is the sum of its coefficients in a
basis times the coordinate bilinear forms. -/
private lemma bilinearForm_decomp (basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (A : E →L[ℝ] E →L[ℝ] ℝ) :
    A = ∑ i, ∑ j, A (basis i) (basis j) •
      ((LinearMap.toContinuousLinearMap (basis.coord i)).smulRight
        (LinearMap.toContinuousLinearMap (basis.coord j))) := by
  ext u v
  conv_lhs => rw [← basis.sum_repr u]
  conv_lhs => rw [← basis.sum_repr v]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_sum, map_smul, smul_eq_mul]
  simp only [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A linear functional on bilinear forms evaluated on `A` by expanding `A` in a basis. -/
private lemma bilinearForm_apply_decomp (basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (q : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ) (A : E →L[ℝ] E →L[ℝ] ℝ) :
    q A = ∑ i, ∑ j, A (basis i) (basis j) *
      q ((LinearMap.toContinuousLinearMap (basis.coord i)).smulRight
        (LinearMap.toContinuousLinearMap (basis.coord j))) := by
  conv_lhs => rw [bilinearForm_decomp basis A]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- A left-invariant tensor field at the identity extends to a smooth left-invariant tensor field.
-/
theorem InvariantMetric.tensor
    (q : (TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ) →L[ℝ] ℝ) :
    ∃ c : ∀ x : G, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ,
      IsSmoothTensorField I c ∧ IsLeftInvariantTensorField I c ∧ c 1 = q := by
  classical
  let qE : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ := q
  let M : ∀ x : G, E →L[ℝ] TangentSpace I x := fun x =>
    ((tangentSpaceCastModel I x).symm : E →L[ℝ] TangentSpace I x).comp (dL I x)
  let c : ∀ x : G, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ :=
    fun x => mapTensor (M x) qE
  refine ⟨c, ?_, ?_, ?_⟩
  · -- smoothness
    intro β
    let basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.finBasis ℝ E
    let frame : Fin (Module.finrank ℝ E) → Cₛ^∞⟮I; E, (TangentSpace I : G → Type _)⟯ :=
      fun i => (InvariantFrame.frame (I := I) (basis i)).choose
    have hframe_left (i : Fin (Module.finrank ℝ E)) :
        IsLeftInvariantVectorField I (frame i) :=
      (InvariantFrame.frame (I := I) (basis i)).choose_spec.1
    have hframe_one (i : Fin (Module.finrank ℝ E)) : frame i 1 = basis i :=
      (InvariantFrame.frame (I := I) (basis i)).choose_spec.2
    have hframe_applyE (i : Fin (Module.finrank ℝ E)) (x : G) :
        toE I x (frame i x) = dL I x (basis i) := by
      have h := hframe_left i x (1 : G)
      rw [hframe_one i, mul_one] at h
      exact (congrArg (toE I x) h.symm).trans rfl
    have hframe_apply (i : Fin (Module.finrank ℝ E)) (x : G) :
        frame i x = M x (basis i) := by
      have h := congrArg (toT I x) (hframe_applyE i x)
      rw [toT_toE] at h
      exact h
    have hfun : (fun y : G => c y (β y)) = fun y : G =>
        ∑ i, ∑ j, β y (frame i y) (frame j y) *
          qE ((LinearMap.toContinuousLinearMap (basis.coord i)).smulRight
            (LinearMap.toContinuousLinearMap (basis.coord j))) := by
      funext y
      let b' : E →L[ℝ] E →L[ℝ] ℝ :=
        ((M y).precomp ℝ).comp ((β y).comp (M y))
      have hb' : ∀ u v, b' u v = (β y) (M y u) (M y v) := by
        intro u v
        rfl
      have hmap : c y (β y) = qE b' :=
        mapTensor_apply (M y) qE (β y) b' hb'
      calc
        c y (β y) = qE b' := hmap
        _ = ∑ i, ∑ j, b' (basis i) (basis j) *
              qE ((LinearMap.toContinuousLinearMap (basis.coord i)).smulRight
                (LinearMap.toContinuousLinearMap (basis.coord j))) :=
            bilinearForm_apply_decomp basis qE b'
        _ = ∑ i, ∑ j, β y (frame i y) (frame j y) *
              qE ((LinearMap.toContinuousLinearMap (basis.coord i)).smulRight
                (LinearMap.toContinuousLinearMap (basis.coord j))) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            congr 1
            rw [hb', ← hframe_apply i y, ← hframe_apply j y]
    rw [hfun]
    intro x
    refine ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ => ?_
    exact (LieTensor.contMDiffAt_apply β ((frame i).contMDiff x) ((frame j).contMDiff x)).mul
      (contMDiffAt_const (c := qE ((LinearMap.toContinuousLinearMap (basis.coord i)).smulRight
        (LinearMap.toContinuousLinearMap (basis.coord j)))))
  · -- left invariance
    intro g x b
    let b'' : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
      ((mfderiv I I (fun y : G => g * y) x).precomp ℝ).comp
        (b.comp (mfderiv I I (fun y : G => g * y) x))
    change c (g * x) b = c x b''
    let b1 : E →L[ℝ] E →L[ℝ] ℝ :=
      ((M (g * x)).precomp ℝ).comp ((b : E →L[ℝ] E →L[ℝ] ℝ).comp (M (g * x)))
    let b2 : E →L[ℝ] E →L[ℝ] ℝ :=
      ((M x).precomp ℝ).comp ((b'' : E →L[ℝ] E →L[ℝ] ℝ).comp (M x))
    have hb1 : ∀ u v, b1 u v = b (M (g * x) u) (M (g * x) v) := by
      intro u v
      rfl
    have hb2 : ∀ u v, b2 u v = b'' (M x u) (M x v) := by
      intro u v
      rfl
    have hL : c (g * x) b = qE b1 :=
      mapTensor_apply (M (g * x)) qE b (b1 : E →L[ℝ] E →L[ℝ] ℝ) hb1
    have hR : c x b'' = qE b2 :=
      mapTensor_apply (M x) qE b'' (b2 : E →L[ℝ] E →L[ℝ] ℝ) hb2
    have hb12 : b1 = b2 := by
      ext u v
      rw [hb1, hb2]
      change b (M (g * x) u) (M (g * x) v) =
        b (mfderiv I I (fun y : G => g * y) x (M x u))
          (mfderiv I I (fun y : G => g * y) x (M x v))
      have hM (w : E) : mfderiv I I (fun y : G => g * y) x (M x w) = M (g * x) w := by
        have h1 : mfderiv I I (fun y : G => g * y) x (M x w) =
            toT I (g * x) (dLAt I g x (toE I x (M x w))) := rfl
        have h2 : toE I x (M x w) = dL I x w := toE_toT I x (dL I x w)
        have h3 : dLAt I g x (dL I x w) = dL I (g * x) w :=
          congrArg (fun L : E →L[ℝ] E => L w) (dLAt_comp (I := I) g x)
        rw [h1, h2, h3]
        rfl
      rw [hM u, hM v]
    rw [hL, hR, hb12]
  · -- value at the identity
    ext b
    let b1 : E →L[ℝ] E →L[ℝ] ℝ :=
      ((M 1).precomp ℝ).comp ((b : E →L[ℝ] E →L[ℝ] ℝ).comp (M 1))
    have hb1 : ∀ u v, b1 u v = b (M 1 u) (M 1 v) := by
      intro u v
      rfl
    have hL : c 1 b = qE b1 :=
      mapTensor_apply (M 1) qE b (b1 : E →L[ℝ] E →L[ℝ] ℝ) hb1
    rw [hL]
    -- show b1 = (b : E →L E →L ℝ) using M 1 = toT at identity
    have hM1 : ∀ u : E, M 1 u = toT I (1 : G) u := by
      intro u
      change (tangentSpaceCastModel I (1 : G)).symm (((dL I 1) : E →L[ℝ] E) u) =
        (tangentSpaceCastModel I (1 : G)).symm u
      rw [dL_one]
      rfl
    have hb_eq : ∀ u v : E, b1 u v = (b : E →L[ℝ] E →L[ℝ] ℝ) u v := by
      intro u v
      rw [hb1]
      have hu : M 1 u = toT I (1 : G) u := hM1 u
      have hv : M 1 v = toT I (1 : G) v := hM1 v
      rw [hu, hv]
      rfl
    have hb_eq' : b1 = (b : E →L[ℝ] E →L[ℝ] ℝ) := by
      ext u v
      exact hb_eq u v
    rw [hb_eq']
    change qE (b : E →L[ℝ] E →L[ℝ] ℝ) = qE (b : E →L[ℝ] E →L[ℝ] ℝ)
    rfl

end TensorHelpers

end Kallenberg.Internal.StochasticGeometry
