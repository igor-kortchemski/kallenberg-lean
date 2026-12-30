/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.SmoothProjection
-- opened for the private lemmas `contMDiff_oneForm_apply` and `exists_oneForm_inner`
import all Kallenberg.Internal.StochasticGeometry.SmoothProjection
public import Kallenberg.Internal.StochasticGeometry.TangentLift
public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! # Auxiliary results: Differential of the projector and trace cancellation

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.TangentProjections`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Calculus: linear maps and idempotents -/

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The derivative of `l ∘ g`, for a continuous linear map `l`. -/
private lemma mvfderiv_clm_comp_apply {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] {g : S → G}
    {x : S} (hg : MDifferentiableAt I 𝓘(ℝ, G) g x) (l : G →L[ℝ] G') (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ l (g y)) x u = l (mvfderiv I g x u) := by
  refine (mvfderiv_comp_apply (I := 𝓘(ℝ, G)) (I' := I) (f := g) (g := l) x l.differentiableAt.mdifferentiableAt hg u).trans ?_
  rw [mvfderiv_eq_fderiv, l.fderiv]
  rfl

/-- The derivative `D` of a differentiable family `P` of idempotent operators satisfies
`D = P D + D P`. -/
private lemma mvfderiv_idempotent {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {P : S → F →L[ℝ] F} {x : S}
    (hP : MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] F) P x) (hPP : ∀ y, (P y).comp (P y) = P y) (u : TangentSpace I x) (w : F) :
    mvfderiv I P x u w = P x (mvfderiv I P x u w) + mvfderiv I P x u (P x w) := by
  have hq : HasFDerivAt (fun A : F →L[ℝ] F ↦ A.comp A) _ (P x) := (hasFDerivAt_id (𝕜 := ℝ) (P x)).clm_comp (hasFDerivAt_id (P x))
  have h := mvfderiv_comp_apply (I := 𝓘(ℝ, F →L[ℝ] F)) (I' := I) (f := P) (g := fun A : F →L[ℝ] F ↦ A.comp A) x
    hq.differentiableAt.mdifferentiableAt hP u
  have hc : (fun A : F →L[ℝ] F ↦ A.comp A) ∘ P = P := funext hPP
  rw [hc, mvfderiv_eq_fderiv, hq.fderiv] at h
  exact congrArg (fun T : F →L[ℝ] F ↦ T w) h

end Calculus

/-- For a bilinear map `B` and a symmetric operator `A`, the traces of `B(A ·, ·)` and of
`B(·, A ·)` in an orthonormal basis are equal. -/
private lemma sum_bilin_symm {ι F G : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [AddCommGroup G] [Module ℝ G]
    (e : OrthonormalBasis ι ℝ F) (B : F →ₗ[ℝ] F →ₗ[ℝ] G) {A : F →L[ℝ] F} (hA : ∀ v w, inner ℝ (A v) w = inner ℝ v (A w)) :
    ∑ i, B (A (e i)) (e i) = ∑ i, B (e i) (A (e i)) := by
  have h1 : ∀ i, B (A (e i)) (e i) = ∑ j, inner ℝ (e j) (A (e i)) • B (e j) (e i) := fun i ↦ by
    conv_lhs => rw [← e.sum_repr' (A (e i))]
    simp
  have h2 : ∀ i, B (e i) (A (e i)) = ∑ j, inner ℝ (e j) (A (e i)) • B (e i) (e j) := fun i ↦ by
    conv_lhs => rw [← e.sum_repr' (A (e i))]
    simp
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hA, real_inner_comm]

/-! ### The differential of the projector -/

section Submanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

section Projector

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The projection onto the tangent space is differentiable at each point. -/
private lemma mdifferentiableAt_projection {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ) (x : S) :
    MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] F) (fun y ↦ (embeddedTangentSpace I φ y).starProjection) x := by
  have : FiniteDimensional ℝ E := TangentLift.modelFinite hφ x
  exact (SmoothProjection.smooth hφ).mdifferentiable (by simp) x

/-- The derivative of `y ↦ P(y) w`, where `P(y)` is the orthogonal projection onto the tangent space
at `y` of an immersed manifold, is the derivative of the operator `P`, applied to `w`. -/
theorem ProjectionTrace.evalDeriv {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ) (x : S) (u : TangentSpace I x) (w : F) :
    mvfderiv I (fun y ↦ (embeddedTangentSpace I φ y).starProjection w) x u =
      (mvfderiv I (fun y ↦ (embeddedTangentSpace I φ y).starProjection) x u) w :=
  mvfderiv_clm_comp_apply (mdifferentiableAt_projection hφ x) (ContinuousLinearMap.apply ℝ F w) u

/-- For `w` tangent at `x`, the derivative of `y ↦ P(y) w` at `x` is normal. -/
private lemma mvfderiv_projection_mem_orthogonal {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ) (x : S) (u : TangentSpace I x) {w : F}
    (hw : w ∈ embeddedTangentSpace I φ x) :
    mvfderiv I (fun y ↦ (embeddedTangentSpace I φ y).starProjection w) x u ∈ (embeddedTangentSpace I φ x)ᗮ := by
  have h := mvfderiv_idempotent (mdifferentiableAt_projection hφ x)
    (fun y ↦ (embeddedTangentSpace I φ y).isIdempotentElem_starProjection) u w
  rw [Submodule.starProjection_eq_self_iff.2 hw] at h
  rw [ProjectionTrace.evalDeriv hφ, ← Submodule.starProjection_apply_eq_zero_iff]
  exact right_eq_add.1 h

/-- For two tangent vectors `u` and `v` at `x`, the derivative in the direction `u` of the
projection of the fixed vector `dφ(v)` onto the tangent spaces is normal at `x`. -/
theorem ProjectionTrace.normal {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ) (x : S) (u v : TangentSpace I x) :
    mvfderiv I (fun y ↦ (embeddedTangentSpace I φ y).starProjection (mvfderiv I φ x v)) x u ∈ (embeddedTangentSpace I φ x)ᗮ :=
  mvfderiv_projection_mem_orthogonal hφ x u ⟨v, rfl⟩

omit [IsManifold I ∞ S] in
/-- The tangential projection of a normal vector is `0`. -/
private lemma tangentialProjection_eq_zero {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ) (x : S) {w : F} (hw : w ∈ (embeddedTangentSpace I φ x)ᗮ) :
    tangentialProjection I φ x w = 0 :=
  TangentLift.mvfderiv_injective hφ x <| by
    rw [(mvfderiv_tangentialProjection hφ x).1, (Submodule.starProjection_apply_eq_zero_iff _).2 hw, map_zero]

omit [IsManifold I ∞ S] in
/-- The tangential projection does not change if the vector is first projected onto the tangent
space. -/
private lemma tangentialProjection_projection {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ) (x : S) (w : F) :
    tangentialProjection I φ x ((embeddedTangentSpace I φ x).starProjection w) = tangentialProjection I φ x w := by
  rw [← (mvfderiv_tangentialProjection hφ x).1, (mvfderiv_tangentialProjection hφ x).2]

/-- For a smooth immersion `φ` in a Euclidean space, fixed vectors `v` and `w`, and a smooth
function `f`, the derivative of `f` along the tangential correction is a smooth function. -/
theorem ProjectionTrace.smoothCorrection [FiniteDimensional ℝ E] {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ) (v w : F) (f : C^∞⟮I, S; ℝ⟯) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ mvfderiv I f y (tangentialCorrection I φ y v w)) := by
  let e := stdOrthonormalBasis ℝ F
  have hP : ContMDiff I 𝓘(ℝ, F) ∞ fun y ↦ (embeddedTangentSpace I φ y).starProjection w := (SmoothProjection.smooth hφ).clm_apply contMDiff_const
  obtain ⟨V, hV⟩ := SmoothProjection.lift hφ v
  choose W hW using fun i ↦ SmoothProjection.lift hφ (e i)
  choose α hα using fun i ↦ exists_oneForm_inner hP (e i)
  obtain ⟨β, hβ⟩ := exists_smoothOneForm_eq_mvfderiv f
  have h : (fun y ↦ mvfderiv I f y (tangentialCorrection I φ y v w)) = fun y ↦ ∑ i, α i y (V y) * β y (W i y) := by
    funext y
    rw [tangentialCorrection, ← e.sum_repr' (mvfderiv I (fun y ↦ (embeddedTangentSpace I φ y).starProjection w) y (tangentialProjection I φ y v))]
    simp only [map_sum, map_smul, smul_eq_mul, hα, hβ, hV, hW]
  rw [h]
  exact ContMDiff.sum fun i _ ↦ (contMDiff_oneForm_apply (α i) V).mul (contMDiff_oneForm_apply β (W i))

end Projector

/-- Check of `tangentialCorrection`: it is `0` if `w` is tangent, or if `v` is normal, and its trace
is `0`. This is why the projection of an isotropic local martingale has no drift. -/
theorem tangentialCorrection_eq_zero {n : ℕ} {φ : S → EuclideanSpace ℝ (Fin n)} (hφ : IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ) (x : S) :
    (∀ v, ∀ w ∈ embeddedTangentSpace I φ x, tangentialCorrection I φ x v w = 0) ∧
      (∀ v ∈ (embeddedTangentSpace I φ x)ᗮ, ∀ w, tangentialCorrection I φ x v w = 0) ∧
        ∑ i, tangentialCorrection I φ x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0 := by
  have h1 : ∀ v, ∀ w ∈ embeddedTangentSpace I φ x, tangentialCorrection I φ x v w = 0 := fun v w hw ↦
    tangentialProjection_eq_zero hφ x (mvfderiv_projection_mem_orthogonal hφ x _ hw)
  refine ⟨h1, fun v hv w ↦ ?_, ?_⟩
  · rw [tangentialCorrection, tangentialProjection_eq_zero hφ x hv, map_zero, map_zero]
  let B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] TangentSpace I x :=
    LinearMap.mk₂ ℝ (tangentialCorrection I φ x)
      (fun v v' w ↦ by simp only [tangentialCorrection, map_add])
      (fun c v w ↦ by simp only [tangentialCorrection, map_smul])
      (fun v w w' ↦ by simp only [tangentialCorrection, ProjectionTrace.evalDeriv hφ]; simp only [map_add])
      (fun c v w ↦ by simp only [tangentialCorrection, ProjectionTrace.evalDeriv hφ]; simp only [map_smul])
  have hB : ∀ v w, B v w = tangentialCorrection I φ x v w := fun _ _ ↦ rfl
  have h := sum_bilin_symm (EuclideanSpace.basisFun (Fin n) ℝ) B (embeddedTangentSpace I φ x).inner_starProjection_left_eq_right
  simp only [hB, EuclideanSpace.basisFun_apply] at h
  calc ∑ i, tangentialCorrection I φ x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
      = ∑ i, tangentialCorrection I φ x ((embeddedTangentSpace I φ x).starProjection (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1) :=
        Finset.sum_congr rfl fun i _ ↦ by simp only [tangentialCorrection, tangentialProjection_projection hφ]
    _ = 0 := h.trans (Finset.sum_eq_zero fun i _ ↦ h1 _ _ (Submodule.starProjection_apply_mem _ _))

end Submanifold

end Kallenberg.Internal.StochasticGeometry
