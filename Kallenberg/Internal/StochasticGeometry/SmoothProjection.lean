/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.GradientField
public import Kallenberg.Internal.StochasticGeometry.PullMetric
public import Kallenberg.Internal.StochasticGeometry.TangentLift
-- opened for the private lemma `mvfderiv_tangentialProjection_of_immersion`
import all Kallenberg.Internal.StochasticGeometry.TangentLift
public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! # Auxiliary results: Smooth lift and ambient projection

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.TangentProjections`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Evaluation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The value of a smooth one-form on a smooth vector field is a smooth function. -/
private lemma contMDiff_oneForm_apply (α : SmoothOneForm I S) (V : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x ↦ α x (V x) := fun x ↦
  (Bundle.contMDiffAt_section (F := ℝ) (E := Bundle.Trivial S ℝ) x).1
    (ContMDiff.clm_bundle_apply (b := id) (E₁ := TangentSpace I) (E₂ := Bundle.Trivial S ℝ)
      (F₁ := E) (F₂ := ℝ) (ϕ := fun x ↦ α x) (v := fun x ↦ V x) α.contMDiff V.contMDiff x)

end Evaluation

section Projection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The derivative of a linear functional of a smooth map, as the functional of the derivative. -/
private lemma mvfderiv_functional_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : S → F}
    (hφ : ContMDiff I 𝓘(ℝ, F) ∞ φ) (l : F →L[ℝ] ℝ) (x : S) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ l (φ y)) x u = l (mvfderiv I φ x u) := by
  have h := mvfderiv_comp_apply (I := 𝓘(ℝ, F)) (I' := I) (f := φ) (g := l) x
    ((l.contMDiff (n := ∞)).mdifferentiable (by simp) (φ x)) (hφ.mdifferentiable (by simp) x) u
  refine h.trans ?_
  rw [mvfderiv_eq_fderiv, l.fderiv]
  rfl

variable [IsManifold I ∞ S] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- For a fixed vector `w`, the form `u ↦ ⟪w, dφ(u)⟫` is smooth. -/
private lemma exists_oneForm_inner {φ : S → F} (hφ : ContMDiff I 𝓘(ℝ, F) ∞ φ) (w : F) :
    ∃ α : SmoothOneForm I S, ∀ (x : S) (u : TangentSpace I x), α x u = inner ℝ w (mvfderiv I φ x u) := by
  obtain ⟨α, hα⟩ := exists_smoothOneForm_eq_mvfderiv (I := I) (S := S)
    ⟨fun y ↦ innerSL ℝ w (φ y), (innerSL ℝ w).contMDiff.comp hφ⟩
  exact ⟨α, fun x u ↦ by rw [hα]; exact mvfderiv_functional_apply hφ (innerSL ℝ w) x u⟩

variable [FiniteDimensional ℝ E] [BoundarylessManifold I S] [FiniteDimensional ℝ F]

omit [BoundarylessManifold I S] [FiniteDimensional ℝ F] in
/-- For a smooth immersion `φ` in a Euclidean space and a fixed vector `w`, the tangential
projection of `w` is a smooth vector field. -/
theorem SmoothProjection.lift {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ) (w : F) :
    ∃ V : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯, ∀ x, V x = tangentialProjection I φ x w := by
  obtain ⟨ρ, hρ, -⟩ := existsUnique_isInducedMetric hφ (euclideanMetric F)
  obtain ⟨α, hα⟩ := exists_oneForm_inner hφ.contMDiff w
  obtain ⟨V, hV⟩ := GradientField.raiseForm (ρ := ρ) α
  refine ⟨V, fun x ↦ ?_⟩
  have h : α x = ((mvfderiv I φ x).precomp ℝ) (innerSL ℝ w) := ContinuousLinearMap.ext fun u ↦ hα x u
  rw [hV, hρ x, h]
  rfl

omit [BoundarylessManifold I S] in
/-- For a smooth immersion `φ` in a Euclidean space, the orthogonal projection onto the tangent
space at `x` depends smoothly on `x`. -/
theorem SmoothProjection.smooth {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ) :
    ContMDiff I 𝓘(ℝ, F →L[ℝ] F) ∞ fun x ↦ (embeddedTangentSpace I φ x).starProjection := by
  let e := stdOrthonormalBasis ℝ F
  choose α hα using fun i ↦ exists_oneForm_inner hφ.contMDiff (e i)
  choose V hV using fun j ↦ SmoothProjection.lift hφ (e j)
  have h : (fun x ↦ (embeddedTangentSpace I φ x).starProjection) =
      fun x ↦ ∑ j, ∑ i, α i x (V j x) • (innerSL ℝ (e j)).smulRight (e i) := by
    funext x
    refine ContinuousLinearMap.coe_injective (e.toBasis.ext fun k ↦ ?_)
    have hk : ∑ i, α i x (V k x) • e i = (embeddedTangentSpace I φ x).starProjection (e k) := by
      simp_rw [hα, hV, (mvfderiv_tangentialProjection_of_immersion hφ x).1]
      exact e.sum_repr' _
    simp [← hk, orthonormal_iff_ite.1 e.orthonormal, Finset.sum_ite_eq']
  rw [h]
  exact ContMDiff.sum fun j _ ↦ ContMDiff.sum fun i _ ↦
    (contMDiff_oneForm_apply (α i) (V j)).smul contMDiff_const

omit [BoundarylessManifold I S] [FiniteDimensional ℝ F] in
/-- For a smooth immersion `ψ` in `ℝ^n`, a smooth bilinear form is the combination of the products
`dψ^i ⊗ dψ^j`; the smooth coefficients are its values on the tangential projections of the unit
vectors. -/
theorem SmoothProjection.expand {n : ℕ} {ψ : S → EuclideanSpace ℝ (Fin n)}
    (hψ : IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ψ) (b : SmoothBilinearForm I S) :
    let V := fun x (i : Fin n) ↦ tangentialProjection I ψ x (EuclideanSpace.single i 1)
    ∃ a : Fin n → Fin n → C^∞⟮I, S; ℝ⟯,
      (∀ i j x, a i j x = b x (V x i) (V x j)) ∧
      ∀ x u v, b x u v = ∑ i, ∑ j, a i j x *
        (mvfderiv I (fun y ↦ ψ y i) x u * mvfderiv I (fun y ↦ ψ y j) x v) := by
  intro V
  choose W hW using fun i : Fin n ↦ SmoothProjection.lift hψ (EuclideanSpace.single i 1)
  refine ⟨fun i j ↦ ⟨fun x ↦ b x (W i x) (W j x), fun x ↦
    (Bundle.contMDiffAt_section (F := ℝ) (E := Bundle.Trivial S ℝ) x).1
      (ContMDiff.clm_bundle_apply₂ (b := id) (E₁ := TangentSpace I) (E₂ := TangentSpace I)
        (E₃ := Bundle.Trivial S ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ) (ψ := fun x ↦ b x) (v := fun x ↦ W i x)
        (w := fun x ↦ W j x) b.contMDiff (W i).contMDiff (W j).contMDiff x)⟩, fun i j x ↦ ?_, fun x u v ↦ ?_⟩
  · change b x (W i x) (W j x) = _
    rw [hW, hW]
  have hexp : ∀ u : TangentSpace I x, u = ∑ i, mvfderiv I (fun y ↦ ψ y i) x u • W i x := fun u ↦ by
    have hc : ∀ i, mvfderiv I (fun y ↦ ψ y i) x u = mvfderiv I ψ x u i := fun i ↦
      mvfderiv_functional_apply hψ.contMDiff (EuclideanSpace.proj i) x u
    have hs : mvfderiv I ψ x u = ∑ i, mvfderiv I ψ x u i • EuclideanSpace.single i (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    simp_rw [hc, hW, ← map_smul, ← map_sum]
    rw [← hs, (mvfderiv_tangentialProjection_of_immersion hψ x).2 u]
  change _ = ∑ i, ∑ j, b x (W i x) (W j x) * _
  conv_lhs => rw [hexp u, hexp v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)

end Projection

end Kallenberg.Internal.StochasticGeometry
