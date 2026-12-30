/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.GradientField
public import Kallenberg.Internal.StochasticGeometry.ImmersionJet
-- opened for the private lemmas `mvfderiv_comp_fderiv` and `mvfderiv_clm_apply`
import all Kallenberg.Internal.StochasticGeometry.ImmersionJet
public import Kallenberg.Internal.StochasticGeometry.MetricConnection
public import Kallenberg.Internal.StochasticGeometry.MetricPairing
public import Kallenberg.Internal.StochasticGeometry.RetractionHessian
public import Kallenberg.Internal.StochasticGeometry.TangentLift
public import Kallenberg.StochasticGeometry.ManifoldFoundations
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Isometric Gauss formula

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.RiemannianConnections`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [FiniteDimensional ℝ E] in
/-- A metric induced by a map `φ` in a Euclidean space is the inner product of the images of the
tangent vectors: `ρ(u, v) = ⟪dφ(u), dφ(v)⟫`. -/
theorem IsometricHessian.inner_eq {ρ : SmoothRiemannianMetric I S} {φ : S → F} (hφ : IsInducedMetric ρ (euclideanMetric F) φ) (x : S)
    (u v : TangentSpace I x) : ρ.inner x u v = inner ℝ (mvfderiv I φ x u) (mvfderiv I φ x v) :=
  congrArg (fun b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ b u v) (hφ x)

variable [FiniteDimensional ℝ F]

/-- For an isometric immersion `φ`, the image `dφ(grad f)` of the gradient represents the linear
form `w ↦ df(Π w)` on the Euclidean space. -/
theorem IsometricHessian.inner_gradient {ρ : SmoothRiemannianMetric I S} {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ)
    (hρ : IsInducedMetric ρ (euclideanMetric F) φ) (f : S → ℝ) (x : S) (w : F) :
    inner ℝ w (mvfderiv I φ x (metricGradient ρ f x)) = mvfderiv I f x (tangentialProjection I φ x w) := by
  rw [← TangentLift.inner_mvfderiv_tangentialProjection hφ, ← IsometricHessian.inner_eq hρ, ρ.symm, MetricPairing.inner_metricGradient]

variable [BoundarylessManifold I S]

omit [BoundarylessManifold I S] in
/-- For an isometric immersion `φ`, the image `dφ(grad f)` of the gradient of a smooth function is a
smooth function with values in the Euclidean space. -/
theorem IsometricHessian.contMDiff_gradient {ρ : SmoothRiemannianMetric I S} {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ)
    (hρ : IsInducedMetric ρ (euclideanMetric F) φ) (f : C^∞⟮I, S; ℝ⟯) :
    ContMDiff I 𝓘(ℝ, F) ∞ fun y ↦ mvfderiv I φ y (metricGradient ρ f y) := by
  let e := stdOrthonormalBasis ℝ F
  have h : (fun y ↦ mvfderiv I φ y (metricGradient ρ f y)) = fun y ↦ ∑ i, mvfderiv I f y (tangentialProjection I φ y (e i)) • e i := by
    funext y
    simp only [← IsometricHessian.inner_gradient hφ hρ]
    exact (e.sum_repr' _).symm
  rw [h]
  exact ContMDiff.sum fun i _ ↦ ((ImmersionJet.smooth hφ f).clm_apply contMDiff_const).smul contMDiff_const

/-- The Gauss formula: for the connection induced by an isometric immersion `φ`, `∇f(u, v)` is the
inner product of `dφ(v)` and of the derivative of `dφ(grad f)` in the direction `u`. -/
theorem IsometricHessian.hessian_eq_inner {ρ : SmoothRiemannianMetric I S} {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ)
    (hρ : IsInducedMetric ρ (euclideanMetric F) φ) {D : HessianConnection I S} (hD : D.IsInducedBy φ) (f : C^∞⟮I, S; ℝ⟯) (x : S)
    (u v : TangentSpace I x) :
    D.hessian f x u v = inner ℝ (mvfderiv I φ x v) (mvfderiv I (fun y ↦ mvfderiv I φ y (metricGradient ρ f y)) x u) := by
  have hG := (IsometricHessian.contMDiff_gradient hφ hρ f).mdifferentiable (by simp) x
  rw [ImmersionJet.formula hφ hD]
  simp only [← IsometricHessian.inner_gradient hφ hρ]
  have h := mvfderiv_comp_fderiv (g := innerSL ℝ (mvfderiv I φ x v)) (innerSL ℝ (mvfderiv I φ x v)).differentiableAt hG u
  rw [ContinuousLinearMap.fderiv] at h
  exact h

/-- The connection induced by an isometric immersion is compatible with the metric:
`u ρ(grad f, grad g) = ∇f(u, grad g) + ∇g(u, grad f)`. -/
theorem IsometricHessian.pairing {ρ : SmoothRiemannianMetric I S} {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ)
    (hρ : IsInducedMetric ρ (euclideanMetric F) φ) {D : HessianConnection I S} (hD : D.IsInducedBy φ) (f g : C^∞⟮I, S; ℝ⟯) (x : S)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ ρ.inner y (metricGradient ρ f y) (metricGradient ρ g y)) x u =
      D.hessian f x u (metricGradient ρ g x) + D.hessian g x u (metricGradient ρ f x) := by
  have hf := (IsometricHessian.contMDiff_gradient hφ hρ f).mdifferentiable (by simp) x
  have hg := (IsometricHessian.contMDiff_gradient hφ hρ g).mdifferentiable (by simp) x
  have hc : MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] ℝ) (fun y ↦ innerSL ℝ (mvfderiv I φ y (metricGradient ρ f y))) x :=
    (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).differentiableAt.mdifferentiableAt.comp x hf
  have h1 := mvfderiv_clm_apply hc hg u
  have h2 := mvfderiv_comp_fderiv (g := (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ)) (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).differentiableAt hf u
  rw [ContinuousLinearMap.fderiv] at h2
  rw [h2] at h1
  simp only [IsometricHessian.inner_eq hρ]
  rw [IsometricHessian.hessian_eq_inner hφ hρ hD, IsometricHessian.hessian_eq_inner hφ hρ hD, add_comm,
    real_inner_comm _ (mvfderiv I φ x (metricGradient ρ g x))]
  exact h1

/-- The connection induced by an isometric immersion in a Euclidean space is the Riemannian
connection of the metric. -/
theorem IsometricHessian.isRiemannianConnection [T2Space S] {ρ : SmoothRiemannianMetric I S} {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ)
    (hρ : IsInducedMetric ρ (euclideanMetric F) φ) {D : HessianConnection I S} (hD : D.IsInducedBy φ) : D.IsRiemannianConnection ρ :=
  (HessianConnection_isRiemannianConnection_iff D ρ).2 (IsometricHessian.pairing hφ hρ hD)

/-- [kallenberg2021], Theorem 35.21 (v): for every isometric embedding `φ` of `(S, ρ)` into a
Euclidean space, the Riemannian connection is the connection induced by `φ`; also in the form of
Theorem 35.8, with a projection `π`. That an isometric embedding exists is a hypothesis and not a
claim. As the left side does not involve `φ`, all isometric embeddings induce the same connection.
-/
theorem IsIsometricEmbedding_isRiemannianConnection_iff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {ρ : SmoothRiemannianMetric I S} {φ : S → F} (hφ : IsIsometricEmbedding ρ (euclideanMetric F) φ) (D : HessianConnection I S) :
    (D.IsRiemannianConnection ρ ↔ D.IsInducedBy φ) ∧
      ∀ (U : Set F) (π : F → S), IsOrthogonalRetractionOn I φ U π → (D.IsRiemannianConnection ρ ↔ D.IsInducedByEmbedding φ π) := by
  obtain ⟨_, _⟩ := Kallenberg.t2Space_and_secondCountableTopology_of_isSmoothEmbedding I hφ.isSmoothEmbedding
  have hi := hφ.isSmoothEmbedding.isImmersion
  have h : D.IsRiemannianConnection ρ ↔ D.IsInducedBy φ := by
    refine ⟨fun hD ↦ ?_, IsometricHessian.isRiemannianConnection hi hφ.isInducedMetric⟩
    obtain ⟨D', hD', -⟩ := existsUnique_isInducedBy hi
    rwa [(existsUnique_isRiemannianConnection ρ).unique hD (IsometricHessian.isRiemannianConnection hi hφ.isInducedMetric hD')]
  exact ⟨h, fun _ _ hπ ↦ h.trans (HessianConnection_isInducedBy_iff_isInducedByEmbedding hφ.isSmoothEmbedding hπ D)⟩

end Kallenberg.Internal.StochasticGeometry
