/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.FormBundles
import Kallenberg.Internal.StochasticGeometry.GermHessian
-- opened for the private lemma `mvfderiv_congr_of_eventuallyEq`
import all Kallenberg.Internal.StochasticGeometry.GermHessian
public import Kallenberg.Internal.StochasticGeometry.ProjectionTrace
-- opened for the private lemma `mvfderiv_clm_comp_apply`
import all Kallenberg.Internal.StochasticGeometry.ProjectionTrace
public import Kallenberg.Internal.StochasticGeometry.SliceExtension
public import Kallenberg.Internal.StochasticGeometry.SmoothProjection
-- opened for the private lemmas `contMDiff_oneForm_apply` and `exists_oneForm_inner`
import all Kallenberg.Internal.StochasticGeometry.SmoothProjection
public import Kallenberg.Internal.StochasticGeometry.TangentLift
public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Auxiliary results: Hessians from tangent extensions

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.TangentProjections`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Calculus: chain rule and product rule -/

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The chain rule for a map between normed spaces, composed with a map on a manifold. -/
private lemma mvfderiv_comp_fderiv {φ : S → F} {g : F → G} {x : S} (hg : DifferentiableAt ℝ g (φ x))
    (hφ : MDifferentiableAt I 𝓘(ℝ, F) φ x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ g (φ y)) x u = fderiv ℝ g (φ x) (mvfderiv I φ x u) := by
  refine (mvfderiv_comp_apply (I := 𝓘(ℝ, F)) (I' := I) (f := φ) (g := g) x hg.mdifferentiableAt hφ u).trans ?_
  rw [mvfderiv_eq_fderiv]
  rfl

/-- The product rule for the value of a family of continuous linear maps on a family of vectors. -/
private lemma mvfderiv_clm_apply {c : S → F →L[ℝ] G} {p : S → F} {x : S} (hc : MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] G) c x)
    (hp : MDifferentiableAt I 𝓘(ℝ, F) p x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ c y (p y)) x u = c x (mvfderiv I p x u) + mvfderiv I c x u (p x) := by
  have hq : MDifferentiableAt I 𝓘(ℝ, (F →L[ℝ] G) × F) (fun y ↦ (c y, p y)) x := hc.prodMk_space hp
  have hB : DifferentiableAt ℝ (fun r : (F →L[ℝ] G) × F ↦ r.1 r.2) (c x, p x) :=
    differentiableAt_fst.clm_apply differentiableAt_snd
  have h := mvfderiv_comp_fderiv (φ := fun y ↦ (c y, p y)) hB hq u
  have h1 : mvfderiv I c x u = (ContinuousLinearMap.fst ℝ (F →L[ℝ] G) F) ((mvfderiv I (fun y ↦ (c y, p y)) x) u) := by
    simpa using mvfderiv_clm_comp_apply hq (ContinuousLinearMap.fst ℝ (F →L[ℝ] G) F) u
  have h2 : mvfderiv I p x u = (ContinuousLinearMap.snd ℝ (F →L[ℝ] G) F) ((mvfderiv I (fun y ↦ (c y, p y)) x) u) := by
    simpa using mvfderiv_clm_comp_apply hq (ContinuousLinearMap.snd ℝ (F →L[ℝ] G) F) u
  rw [h, fderiv_clm_apply differentiableAt_fst differentiableAt_snd]
  simp [fderiv_fst, fderiv_snd, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ← h1, ← h2]

end Calculus

section Submanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-! ### The operator `w ↦ df_y(Π_y w)` -/

omit [BoundarylessManifold I S] in
/-- For a smooth immersion `φ` in a Euclidean space and a smooth function `f`, the linear form
`w ↦ df_y(Π_y w)` on the Euclidean space depends smoothly on `y`. -/
theorem ImmersionJet.smooth {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ) (f : C^∞⟮I, S; ℝ⟯) :
    ContMDiff I 𝓘(ℝ, F →L[ℝ] ℝ) ∞ fun y ↦ (mvfderiv I f y).comp (tangentialProjection I φ y) := by
  intro x
  have : FiniteDimensional ℝ E := TangentLift.modelFinite hφ x
  let e := stdOrthonormalBasis ℝ F
  choose V hV using fun i ↦ SmoothProjection.lift hφ (e i)
  obtain ⟨β, hβ⟩ := exists_smoothOneForm_eq_mvfderiv f
  have h : (fun y ↦ (mvfderiv I f y).comp (tangentialProjection I φ y)) = fun y ↦ ∑ i, β y (V i y) • innerSL ℝ (e i) := by
    funext y
    ext w
    conv_lhs => rw [← e.sum_repr' w]
    simp only [ContinuousLinearMap.comp_apply, map_sum, map_smul, smul_eq_mul, hβ, hV, sum_apply, smul_apply, innerSL_apply_apply, mul_comm]
  rw [h]
  exact (ContMDiff.sum fun i _ ↦ (contMDiff_oneForm_apply β (V i)).smul contMDiff_const) x

omit [BoundarylessManifold I S] in
/-- The derivative of `y ↦ df_y(Π_y w)` is the derivative of the operator `y ↦ df_y ∘ Π_y`, applied
to `w`. -/
private lemma mvfderiv_operator_apply {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ) (f : C^∞⟮I, S; ℝ⟯) (x : S) (u : TangentSpace I x) (w : F) :
    mvfderiv I (fun y ↦ mvfderiv I f y (tangentialProjection I φ y w)) x u =
      mvfderiv I (fun y ↦ (mvfderiv I f y).comp (tangentialProjection I φ y)) x u w :=
  mvfderiv_clm_comp_apply ((ImmersionJet.smooth hφ f).mdifferentiable (by simp) x) (ContinuousLinearMap.apply ℝ ℝ w) u

omit [BoundarylessManifold I S] in
/-- For a fixed vector `w`, the function `y ↦ df_y(Π_y w)` is differentiable. -/
private lemma mdifferentiableAt_operator_apply {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ) (f : C^∞⟮I, S; ℝ⟯) (x : S) (w : F) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ mvfderiv I f y (tangentialProjection I φ y w)) x :=
  ((ImmersionJet.smooth hφ f).clm_apply (contMDiff_const (c := w))).mdifferentiable (by simp) x

omit [BoundarylessManifold I S] in
/-- For a smooth immersion `φ` in a Euclidean space and a smooth function `f`, the derivatives of
`y ↦ df_y(Π_y w)` at the vectors `w = dφ_x(v)` are the values of a smooth bilinear form. -/
theorem ImmersionJet.form {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ) (f : C^∞⟮I, S; ℝ⟯) :
    ∃ b : SmoothBilinearForm I S, ∀ (x : S) (u v : TangentSpace I x),
      b x u v = mvfderiv I (fun y ↦ mvfderiv I f y (tangentialProjection I φ y (mvfderiv I φ x v))) x u := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x ↦ isEmptyElim x⟩
  have : FiniteDimensional ℝ E := TangentLift.modelFinite hφ x₀
  let e := stdOrthonormalBasis ℝ F
  let a := fun i ↦ (⟨fun y ↦ mvfderiv I f y (tangentialProjection I φ y (e i)), (ImmersionJet.smooth hφ f).clm_apply contMDiff_const⟩ : C^∞⟮I, S; ℝ⟯)
  choose α hα using fun i ↦ exists_smoothOneForm_eq_mvfderiv (a i)
  choose β hβ using fun i ↦ exists_oneForm_inner hφ.contMDiff (e i)
  choose b hb using fun i ↦ exists_smoothBilinearForm_eq_tensorForm (α i) (β i)
  refine ⟨∑ i, b i, fun x u v ↦ ?_⟩
  have h1 : (∑ i, b i) x = ∑ i, b i x := by
    have h := map_sum (ContMDiffSection.coeAddHom I (E →L[ℝ] E →L[ℝ] ℝ) ∞ fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b Finset.univ
    exact (congrFun h x).trans (Finset.sum_apply x _ _)
  rw [h1, mvfderiv_operator_apply hφ]
  conv_rhs => rw [← e.sum_repr' (mvfderiv I φ x v)]
  simp only [sum_apply, (hb _ x).2, hα, hβ, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, ← mvfderiv_operator_apply hφ]
  rfl

/-! ### Extensions with a tangent gradient -/

omit [BoundarylessManifold I S] in
/-- The derivative of `y ↦ df_y(Π_y w)` at `w = dφ_x(v)` is the second derivative in the Euclidean
space of any local extension `g` of `f` that has derivative `0` at `φ x` in the normal directions.
-/
theorem ImmersionJet.jet {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ) (f : C^∞⟮I, S; ℝ⟯) {g : F → ℝ} {x : S} (hg : ContDiffAt ℝ ∞ g (φ x))
    (hgf : ∀ᶠ y in 𝓝 x, g (φ y) = f y) (hn : ∀ w ∈ (embeddedTangentSpace I φ x)ᗮ, fderiv ℝ g (φ x) w = 0) (u v : TangentSpace I x) :
    mvfderiv I (fun y ↦ mvfderiv I f y (tangentialProjection I φ y (mvfderiv I φ x v))) x u =
      fderiv ℝ (fderiv ℝ g) (φ x) (mvfderiv I φ x u) (mvfderiv I φ x v) := by
  set w := mvfderiv I φ x v with hw
  have hφd : ∀ y, MDifferentiableAt I 𝓘(ℝ, F) φ y := hφ.contMDiff.mdifferentiable (by simp)
  have hg1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g (φ y) :=
    hφ.contMDiff.continuous.continuousAt.eventually
      (((hg.of_le (m := 1) (by simp)).eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by simp))
  have hA : (fun y ↦ mvfderiv I f y (tangentialProjection I φ y w)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ g (φ y) ((embeddedTangentSpace I φ y).starProjection w) := by
    filter_upwards [hg1, hgf.eventually_nhds] with y hy hgy
    have h : mvfderiv I f y = mvfderiv I (fun z ↦ g (φ z)) y := (mvfderiv_congr_of_eventuallyEq hgy).symm
    rw [h, mvfderiv_comp_fderiv hy (hφd y), (mvfderiv_tangentialProjection hφ y).1]
  have hc2 : DifferentiableAt ℝ (fderiv ℝ g) (φ x) := (hg.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hc : MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] ℝ) (fun y ↦ fderiv ℝ g (φ y)) x :=
    hc2.mdifferentiableAt.comp x (hφd x)
  have hp : MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ (embeddedTangentSpace I φ y).starProjection w) x :=
    (mdifferentiableAt_projection hφ x).clm_apply mdifferentiableAt_const
  rw [mvfderiv_congr_of_eventuallyEq hA, mvfderiv_clm_apply hc hp, hn _ (ProjectionTrace.normal hφ x u v), zero_add,
    mvfderiv_comp_fderiv hc2 (hφd x), Submodule.starProjection_eq_self_iff.2 (show w ∈ embeddedTangentSpace I φ x from ⟨v, rfl⟩)]

omit [IsManifold I ∞ S] in
/-- Near each point, a smooth function on an immersed manifold has a smooth extension to the
Euclidean space, with derivative `0` at that point in the normal directions. -/
theorem ImmersionJet.extension {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ) (f : C^∞⟮I, S; ℝ⟯) (x : S) :
    ∃ g : F → ℝ, ContDiffAt ℝ ∞ g (φ x) ∧ (∀ᶠ y in 𝓝 x, g (φ y) = f y) ∧
      ∀ w ∈ (embeddedTangentSpace I φ x)ᗮ, fderiv ℝ g (φ x) w = 0 := by
  obtain ⟨U, r, hU, hxU, hr, hl⟩ := SliceExtension.localLeft hφ x
  have hrx : r (φ x) = x := hl.self_of_nhds
  have hrAt : ContMDiffAt 𝓘(ℝ, F) I ∞ r (φ x) := hr.contMDiffAt (hU.mem_nhds hxU)
  have hg₀ : ContDiffAt ℝ ∞ (fun z ↦ f (r z)) (φ x) := (f.contMDiff.contMDiffAt.comp (φ x) hrAt).contDiffAt
  have hh : ContDiffAt ℝ ∞ (fun z ↦ φ (r z)) (φ x) := (hφ.contMDiff.contMDiffAt.comp (φ x) hrAt).contDiffAt
  let P := (embeddedTangentSpace I φ x).starProjection
  have hT : ∀ w, fderiv ℝ (fun z ↦ φ (r z)) (φ x) w ∈ embeddedTangentSpace I φ x := fun w ↦ by
    have h := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, F)) (I' := I) (I'' := 𝓘(ℝ, F)) (f := r) (g := φ) (x := φ x) (y := x)
      (hφ.contMDiff.mdifferentiable (by simp) x) (hrAt.mdifferentiableAt (by simp)) hrx w
    rw [mfderiv_eq_fderiv] at h
    exact ⟨mfderiv 𝓘(ℝ, F) I r (φ x) w, h.symm⟩
  let l : F →L[ℝ] ℝ := (fderiv ℝ (fun z ↦ f (r z)) (φ x)).comp (ContinuousLinearMap.id ℝ F - P)
  refine ⟨fun z ↦ f (r z) - l (z - φ (r z)), hg₀.sub (l.contDiff.contDiffAt.comp (φ x) (contDiffAt_id.sub hh)), ?_, fun w hw ↦ ?_⟩
  · filter_upwards [hl] with y hy
    rw [hy, sub_self, map_zero, sub_zero]
  · have hd := (hg₀.differentiableAt (by simp)).hasFDerivAt.sub
      (l.hasFDerivAt.comp (φ x) ((hasFDerivAt_id (𝕜 := ℝ) (φ x)).sub (hh.differentiableAt (by simp)).hasFDerivAt))
    have hd' := congrArg (fun T : F →L[ℝ] ℝ ↦ T w) hd.fderiv
    refine hd'.trans ?_
    have h1 : P w = 0 := (Submodule.starProjection_apply_eq_zero_iff _).2 hw
    have h2 : P (fderiv ℝ (fun z ↦ φ (r z)) (φ x) w) = fderiv ℝ (fun z ↦ φ (r z)) (φ x) w := Submodule.starProjection_eq_self_iff.2 (hT w)
    change fderiv ℝ (fun z ↦ f (r z)) (φ x) w - fderiv ℝ (fun z ↦ f (r z)) (φ x)
      ((w - fderiv ℝ (fun z ↦ φ (r z)) (φ x) w) - P (w - fderiv ℝ (fun z ↦ φ (r z)) (φ x) w)) = 0
    rw [map_sub P, h1, h2, zero_sub, sub_neg_eq_add, sub_add_cancel, sub_self]

/-- The connection induced by a smooth immersion `φ` in a Euclidean space, without extensions:
`∇f(u, v)` at `x` is the derivative in the direction `u` of `y ↦ df_y(Π_y w)`, for the fixed vector
`w = dφ_x(v)`. -/
theorem ImmersionJet.formula {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ) {D : HessianConnection I S} (hD : D.IsInducedBy φ) (f : C^∞⟮I, S; ℝ⟯) (x : S)
    (u v : TangentSpace I x) :
    D.hessian f x u v = mvfderiv I (fun y ↦ mvfderiv I f y (tangentialProjection I φ y (mvfderiv I φ x v))) x u := by
  obtain ⟨g, hg, hgf, hn⟩ := ImmersionJet.extension hφ f x
  rw [hD f g x hg hgf hn u v, ImmersionJet.jet hφ f hg hgf hn]

/-! ### The induced connection -/

/-- Check of `HessianConnection.IsInducedBy`: an immersion in a Euclidean space induces exactly one
connection. No projection is supposed to exist. -/
theorem existsUnique_isInducedBy {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ) : ∃! D : HessianConnection I S, D.IsInducedBy φ := by
  choose B hB using ImmersionJet.form hφ
  have hfd : ∀ (f : C^∞⟮I, S; ℝ⟯) (y : S), MDifferentiableAt I 𝓘(ℝ, ℝ) f y := fun f ↦ f.contMDiff.mdifferentiable (by simp)
  let D : HessianConnection I S :=
    { hessian :=
        { toFun := B
          map_add' := fun f g ↦ by
            ext1 x
            refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
            change B (f + g) x u v = B f x u v + B g x u v
            have h : ∀ w, (fun y ↦ mvfderiv I (f + g : C^∞⟮I, S; ℝ⟯) y (tangentialProjection I φ y w)) =
                fun y ↦ mvfderiv I f y (tangentialProjection I φ y w) + mvfderiv I g y (tangentialProjection I φ y w) := fun w ↦ by
              funext y
              rw [ContMDiffMap.coe_add, mvfderiv_add (hfd f y) (hfd g y)]
              rfl
            rw [hB, hB, hB, h, mvfderiv_fun_add (mdifferentiableAt_operator_apply hφ f x _) (mdifferentiableAt_operator_apply hφ g x _)]
            rfl
          map_smul' := fun c f ↦ by
            ext1 x
            refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
            change B (c • f) x u v = c * B f x u v
            have h : ∀ w, (fun y ↦ mvfderiv I (c • f : C^∞⟮I, S; ℝ⟯) y (tangentialProjection I φ y w)) =
                fun y ↦ (c • ContinuousLinearMap.id ℝ ℝ) (mvfderiv I f y (tangentialProjection I φ y w)) := fun w ↦ by
              funext y
              exact mvfderiv_clm_comp_apply (hfd f y) (c • ContinuousLinearMap.id ℝ ℝ) _
            rw [hB, hB, h, mvfderiv_clm_comp_apply (mdifferentiableAt_operator_apply hφ f x _)]
            rfl }
      symm := fun f x u v ↦ by
        obtain ⟨g, hg, hgf, hn⟩ := ImmersionJet.extension hφ f x
        change B f x u v = B f x v u
        rw [hB, hB, ImmersionJet.jet hφ f hg hgf hn, ImmersionJet.jet hφ f hg hgf hn]
        exact hg.isSymmSndFDerivAt (by simp) _ _
      hessian_mul_self := fun f x u v ↦ by
        change B (f * f) x u v = 2 * f x * B f x u v + 2 * (mvfderiv I f x u * mvfderiv I f x v)
        have h : ∀ w, (fun y ↦ mvfderiv I (f * f : C^∞⟮I, S; ℝ⟯) y (tangentialProjection I φ y w)) =
            fun y ↦ (f y * mvfderiv I f y (tangentialProjection I φ y w)) + (f y * mvfderiv I f y (tangentialProjection I φ y w)) := fun w ↦ by
          funext y
          rw [ContMDiffMap.coe_mul, mvfderiv_mul (hfd f y) (hfd f y)]
          rfl
        have hm := mdifferentiableAt_operator_apply hφ f x (mvfderiv I φ x v)
        have hm' : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ f y * mvfderiv I f y (tangentialProjection I φ y (mvfderiv I φ x v))) x := (hfd f x).mul hm
        rw [hB, hB, h, mvfderiv_fun_add hm' hm', mvfderiv_fun_mul (hfd f x) hm, (mvfderiv_tangentialProjection hφ x).2]
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring }
  refine ⟨D, fun f g x hg hgf hn u v ↦ (hB f x u v).trans (ImmersionJet.jet hφ f hg hgf hn u v), fun D' hD' ↦ ?_⟩
  refine HessianConnection.ext (LinearMap.ext fun f ↦ ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_)
  exact (ImmersionJet.formula hφ hD' f x u v).trans (hB f x u v).symm

end Submanifold

end Kallenberg.Internal.StochasticGeometry
