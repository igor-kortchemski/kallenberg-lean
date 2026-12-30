/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.MetricConnection
public import Kallenberg.Internal.StochasticGeometry.MetricPairing
public import Kallenberg.Internal.StochasticGeometry.PositiveMetric

/-! # Auxiliary results: Cartesian Levi-Civita Hessian

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.RiemannianConnections`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The gradient of a smooth function on a Euclidean space is differentiable. -/
theorem FlatMetric.differentiableAt_gradient {f : F → ℝ} (hf : ContDiff ℝ ∞ f) (x : F) : DifferentiableAt ℝ (gradient f) x := by
  let L : (F →L[ℝ] ℝ) →ₗ[ℝ] F :=
    { toFun := fun l ↦ (InnerProductSpace.toDual ℝ F).symm l
      map_add' := fun l k ↦ map_add _ l k
      map_smul' := fun c l ↦ by simp }
  have h : DifferentiableAt ℝ (fderiv ℝ f) x := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  exact L.toContinuousLinearMap.differentiableAt.comp x h

/-- The derivative of the gradient on a Euclidean space represents the second derivative of the
function. -/
theorem FlatMetric.inner_fderiv_gradient {f : F → ℝ} (hf : ContDiff ℝ ∞ f) (x u w : F) :
    inner ℝ (fderiv ℝ (gradient f) x u) w = fderiv ℝ (fderiv ℝ f) x u w := by
  have h : DifferentiableAt ℝ (fderiv ℝ f) x := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h1 : (fun y ↦ inner ℝ (gradient f y) w) = fun y ↦ fderiv ℝ f y w := funext fun y ↦ InnerProductSpace.toDual_symm_apply
  have h2 := fderiv_inner_apply ℝ (FlatMetric.differentiableAt_gradient hf x) (differentiableAt_const w) u
  rw [h1, fderiv_clm_apply h (differentiableAt_const w)] at h2
  simpa using h2.symm

/-- The derivative of the inner product of two gradients on a Euclidean space, with the second
derivatives of the two functions. -/
theorem FlatMetric.fderiv_inner_gradient {f g : F → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x u : F) :
    fderiv ℝ (fun y ↦ inner ℝ (gradient f y) (gradient g y)) x u =
      fderiv ℝ (fderiv ℝ f) x u (gradient g x) + fderiv ℝ (fderiv ℝ g) x u (gradient f x) := by
  rw [fderiv_inner_apply ℝ (FlatMetric.differentiableAt_gradient hf x) (FlatMetric.differentiableAt_gradient hg x), add_comm,
    ← FlatMetric.inner_fderiv_gradient hf, ← FlatMetric.inner_fderiv_gradient hg, real_inner_comm (gradient f x)]

/-- The flat connection is the Riemannian connection of the Euclidean metric. -/
theorem FlatMetric.isRiemannianConnection_flatConnection : (flatConnection F).IsRiemannianConnection (euclideanMetric F) := by
  rw [HessianConnection_isRiemannianConnection_iff]
  intro f g x u
  have h : (fun y ↦ (euclideanMetric F).inner y (metricGradient (euclideanMetric F) f y) (metricGradient (euclideanMetric F) g y)) =
      fun y ↦ inner ℝ (gradient f y) (gradient g y) := by
    funext y
    rw [metricGradient_euclideanMetric f y, metricGradient_euclideanMetric g y]
    rfl
  rw [h, mvfderiv_eq_fderiv, metricGradient_euclideanMetric f x, metricGradient_euclideanMetric g x]
  exact FlatMetric.fderiv_inner_gradient f.contMDiff.contDiff g.contMDiff.contDiff x u

/-- [kallenberg2021], Theorem 35.21 (iv): for the Euclidean metric the Riemannian connection is the
flat connection. -/
theorem isRiemannianConnection_euclideanMetric_iff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (D : HessianConnection 𝓘(ℝ, F) F) : D.IsRiemannianConnection (euclideanMetric F) ↔ D = flatConnection F := by
  refine ⟨fun hD ↦ ?_, fun hD ↦ hD ▸ FlatMetric.isRiemannianConnection_flatConnection⟩
  exact (existsUnique_isRiemannianConnection (euclideanMetric F)).unique hD FlatMetric.isRiemannianConnection_flatConnection

end Kallenberg.Internal.StochasticGeometry
