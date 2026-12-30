/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Auxiliary results: Orthogonal lift and projection matrix

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.TangentProjections`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Linear algebra: the Gram operator of an injective linear map -/

section Gram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The Gram operator `u ↦ (v ↦ ⟪L u, L v⟫)` of an injective linear map `L` on a finite-dimensional
space is invertible. -/
theorem TangentLift.isInvertible_gram [FiniteDimensional ℝ E] {L : E →L[ℝ] F} (hL : Function.Injective L) :
    ((L.precomp ℝ).comp ((innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).comp L)).IsInvertible := by
  set G : E →L[ℝ] E →L[ℝ] ℝ := (L.precomp ℝ).comp ((innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).comp L) with hG
  have hinj : Function.Injective G.toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun u hu ↦ hL ?_
    have h : inner ℝ (L u) (L u) = 0 := congrArg (fun T : E →L[ℝ] ℝ ↦ T u) hu
    rw [inner_self_eq_zero.1 h, map_zero]
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm.trans (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq G.toLinearMap hinj hdim).toContinuousLinearEquiv, by ext u v; rfl⟩

/-- The least squares solution `u = G⁻¹ (v ↦ ⟪w, L v⟫)`, with `G` the Gram operator of the injective
linear map `L`, satisfies `⟪L u, L v⟫ = ⟪w, L v⟫` for all `v`. -/
theorem TangentLift.inner_gram_inverse [FiniteDimensional ℝ E] {L : E →L[ℝ] F} (hL : Function.Injective L) (w : F) (v : E) :
    inner ℝ (L (((L.precomp ℝ).comp ((innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).comp L)).inverse ((L.precomp ℝ) (innerSL ℝ w)))) (L v) = inner ℝ w (L v) :=
  congrArg (fun T : E →L[ℝ] ℝ ↦ T v) ((TangentLift.isInvertible_gram hL).self_apply_inverse ((L.precomp ℝ) (innerSL ℝ w)))

end Gram

section Submanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

section Immersion

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The derivative of a smooth immersion in a Euclidean space is injective at each point. -/
theorem TangentLift.mvfderiv_injective {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ) (x : S) : Function.Injective (mvfderiv I φ x) :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ x)).injective.comp (hφ.mfderiv_injective (by simp) x)

/-- The model space of a nonempty manifold with a smooth immersion in a finite-dimensional space is
finite-dimensional. -/
theorem TangentLift.modelFinite [FiniteDimensional ℝ F] {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ) (x : S) : FiniteDimensional ℝ E :=
  FiniteDimensional.of_injective (V := E) (mvfderiv I φ x).toLinearMap (TangentLift.mvfderiv_injective hφ x)

/-- The vector `Π_x w` has the property that defines it: `⟪dφ(Π_x w), dφ(v)⟫ = ⟪w, dφ(v)⟫` for all
tangent vectors `v`. -/
theorem TangentLift.inner_mvfderiv_tangentialProjection [FiniteDimensional ℝ F] {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ) (x : S) (w : F)
    (v : TangentSpace I x) : inner ℝ (mvfderiv I φ x (tangentialProjection I φ x w)) (mvfderiv I φ x v) = inner ℝ w (mvfderiv I φ x v) := by
  have : FiniteDimensional ℝ E := TangentLift.modelFinite hφ x
  exact TangentLift.inner_gram_inverse (E := E) (L := mvfderiv I φ x) (TangentLift.mvfderiv_injective hφ x) w v

end Immersion

section Targets

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- Check of `embeddedTangentSpace`: its dimension is that of the submanifold. -/
theorem finrank_embeddedTangentSpace {φ : S → F} (hφ : IsSmoothEmbedding I 𝓘(ℝ, F) ∞ φ) (x : S) :
    Module.finrank ℝ (embeddedTangentSpace I φ x) = Module.finrank ℝ E :=
  LinearMap.finrank_range_of_inj (f := (mvfderiv I φ x).toLinearMap) (TangentLift.mvfderiv_injective hφ.isImmersion x)

/-- The matrix `P(x)` acts on the coordinates as the orthogonal projection onto the tangent space.
-/
theorem TangentLift.sum_tangentProjectionMatrix_mul {n : ℕ} (φ : S → EuclideanSpace ℝ (Fin n)) (x : S) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ∑ j, tangentProjectionMatrix I φ x i j * v j = (embeddedTangentSpace I φ x).starProjection v i := by
  have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp [tangentProjectionMatrix, mul_comm]

/-- Check of `tangentProjectionMatrix`: the matrix `P(x)` is symmetric, `P(x)² = P(x)`, and the
vectors fixed by `P(x)` are those of the tangent space. -/
theorem tangentProjectionMatrix_spec {n : ℕ} (φ : S → EuclideanSpace ℝ (Fin n)) (x : S) :
    (tangentProjectionMatrix I φ x).IsSymm ∧ tangentProjectionMatrix I φ x * tangentProjectionMatrix I φ x = tangentProjectionMatrix I φ x ∧
      ∀ v : EuclideanSpace ℝ (Fin n), (∀ i, ∑ j, tangentProjectionMatrix I φ x i j * v j = v i) ↔ v ∈ embeddedTangentSpace I φ x := by
  refine ⟨?_, ?_, fun v ↦ ?_⟩
  · ext i j
    have h := (embeddedTangentSpace I φ x).inner_starProjection_left_eq_right (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1)
    simpa [tangentProjectionMatrix, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using h
  · ext i j
    rw [Matrix.mul_apply]
    refine (TangentLift.sum_tangentProjectionMatrix_mul φ x ((embeddedTangentSpace I φ x).starProjection (EuclideanSpace.single j 1)) i).trans ?_
    rw [Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)]
    rfl
  · simp_rw [TangentLift.sum_tangentProjectionMatrix_mul]
    rw [← Submodule.starProjection_eq_self_iff]
    exact ⟨fun h ↦ by ext i; exact h i, fun h i ↦ by rw [h]⟩

/-- Check of `tangentialProjection`: the image of `Π_x w` in `F` is the orthogonal projection of `w`
onto the tangent space, and `Π_x` is the identity on the tangent vectors. -/
private theorem mvfderiv_tangentialProjection_of_immersion {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ) (x : S) :
    (∀ w : F, mvfderiv I φ x (tangentialProjection I φ x w) = (embeddedTangentSpace I φ x).starProjection w) ∧
      ∀ u : TangentSpace I x, tangentialProjection I φ x (mvfderiv I φ x u) = u := by
  have hmem : ∀ u : TangentSpace I x, mvfderiv I φ x u ∈ embeddedTangentSpace I φ x := fun u ↦ ⟨u, rfl⟩
  have key : ∀ w : F, mvfderiv I φ x (tangentialProjection I φ x w) = (embeddedTangentSpace I φ x).starProjection w := by
    refine fun w ↦ (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hmem _) ?_).symm
    rintro _ ⟨v, rfl⟩
    rw [inner_sub_left, sub_eq_zero]
    exact (TangentLift.inner_mvfderiv_tangentialProjection hφ x w v).symm
  exact ⟨key, fun u ↦ TangentLift.mvfderiv_injective hφ x ((key _).trans (Submodule.starProjection_eq_self_iff.2 (hmem u)))⟩

/-- Check of `tangentialProjection`: the image of `Π_x w` in `F` is the orthogonal projection of `w`
onto the tangent space, and `Π_x` is the identity on the tangent vectors. -/
theorem mvfderiv_tangentialProjection {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ) (x : S) :
    (∀ w : F, mvfderiv I φ x (tangentialProjection I φ x w) = (embeddedTangentSpace I φ x).starProjection w) ∧
      ∀ u : TangentSpace I x, tangentialProjection I φ x (mvfderiv I φ x u) = u :=
  mvfderiv_tangentialProjection_of_immersion hφ x

end Targets

end Submanifold

end Kallenberg.Internal.StochasticGeometry
