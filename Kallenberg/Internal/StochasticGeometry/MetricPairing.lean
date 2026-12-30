/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ConnectionCalculus
public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.FrameCalculus
public import Kallenberg.Internal.StochasticGeometry.GradientField
public import Kallenberg.Internal.StochasticGeometry.MetricConnection
public import Kallenberg.Internal.StochasticGeometry.PositiveMetric

/-! # Auxiliary results: Gradient pairing criterion

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricGeodesics`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold Bundle

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The gradient of a function represents its differential: `ρ(grad f, u) = df(u)`. -/
theorem MetricPairing.inner_metricGradient (ρ : SmoothRiemannianMetric I S) (f : S → ℝ) (x : S) (u : TangentSpace I x) :
    ρ.inner x (metricGradient ρ f x) u = mvfderiv I f x u :=
  (eq_metricGradient_iff ρ f x _).1 rfl u

/-- The Levi-Civita connection of a metric is compatible with it:
`u ρ(V, W) = ρ(D_u V, W) + ρ(V, D_u W)` for smooth vector fields. -/
theorem MetricPairing.mvfderiv_inner (ρ : SmoothRiemannianMetric I S) (V W : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (x : S)
    (u : TangentSpace I x) :
    letI : Bundle.RiemannianBundle (fun x : S ↦ TangentSpace I x) := ⟨ρ.toRiemannianMetric⟩
    mvfderiv I (fun y ↦ ρ.inner y (V y) (W y)) x u =
      ρ.inner x (CovariantDerivative.leviCivitaConnection I S V x u) (W x) +
        ρ.inner x (V x) (CovariantDerivative.leviCivitaConnection I S W x u) := by
  let _ : Bundle.RiemannianBundle (fun x : S ↦ TangentSpace I x) := ⟨ρ.toRiemannianMetric⟩
  have h := (CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := S) I).mvfderiv_inner_eq (x := x)
    (FiberBundle.extend E u) ((V.contMDiff x).mdifferentiableAt (by simp)) ((W.contMDiff x).mdifferentiableAt (by simp))
  simp only [FiberBundle.extend_apply_self] at h
  exact h

/-- For the Riemannian connection, the form `∇f` is the covariant derivative of the gradient:
`∇f(u, W) = ρ(D_u grad f, W)` for every smooth vector field `W`, where `D` is the Levi-Civita
connection of Mathlib. -/
theorem MetricPairing.hessian_eq_inner_cov {D : HessianConnection I S} {ρ : SmoothRiemannianMetric I S} (hD : D.IsRiemannianConnection ρ)
    (f : C^∞⟮I, S; ℝ⟯) (W : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (x : S) (u : TangentSpace I x) :
    letI : Bundle.RiemannianBundle (fun x : S ↦ TangentSpace I x) := ⟨ρ.toRiemannianMetric⟩
    D.hessian f x u (W x) =
      ρ.inner x (CovariantDerivative.leviCivitaConnection I S (fun y ↦ metricGradient ρ f y) x u) (W x) := by
  let _ : Bundle.RiemannianBundle (fun x : S ↦ TangentSpace I x) := ⟨ρ.toRiemannianMetric⟩
  obtain ⟨G, hG⟩ := exists_smoothVectorField_eq_metricGradient ρ f
  have hG' : (fun y ↦ metricGradient ρ f y) = G := funext fun y ↦ (hG y).symm
  have h1 : (fun y ↦ mvfderiv I f y (W y)) = fun y ↦ ρ.inner y (G y) (W y) := by
    funext y
    rw [hG, MetricPairing.inner_metricGradient]
  have h2 := MetricPairing.mvfderiv_inner ρ G W x u
  have h3 : ρ.inner x (G x) (CovariantDerivative.leviCivitaConnection I S W x u) =
      mvfderiv I f x (CovariantDerivative.leviCivitaConnection I S W x u) := by
    rw [hG, MetricPairing.inner_metricGradient]
  have h4 := hD f W x u
  rw [h1] at h4
  rw [hG']
  linarith

/-- The Riemannian connection satisfies the pairing identity
`u ρ(grad f, grad g) = ∇f(u, grad g) + ∇g(u, grad f)`. -/
theorem MetricPairing.mvfderiv_inner_metricGradient {D : HessianConnection I S} {ρ : SmoothRiemannianMetric I S}
    (hD : D.IsRiemannianConnection ρ) (f g : C^∞⟮I, S; ℝ⟯) (x : S) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ ρ.inner y (metricGradient ρ f y) (metricGradient ρ g y)) x u =
      D.hessian f x u (metricGradient ρ g x) + D.hessian g x u (metricGradient ρ f x) := by
  let _ : Bundle.RiemannianBundle (fun x : S ↦ TangentSpace I x) := ⟨ρ.toRiemannianMetric⟩
  obtain ⟨F, hF⟩ := exists_smoothVectorField_eq_metricGradient ρ f
  obtain ⟨G, hG⟩ := exists_smoothVectorField_eq_metricGradient ρ g
  have hF' : (fun y ↦ metricGradient ρ f y) = F := funext fun y ↦ (hF y).symm
  have hG' : (fun y ↦ metricGradient ρ g y) = G := funext fun y ↦ (hG y).symm
  have h1 := MetricPairing.hessian_eq_inner_cov hD f G x u
  have h2 := MetricPairing.hessian_eq_inner_cov hD g F x u
  have h3 := MetricPairing.mvfderiv_inner ρ F G x u
  have h4 := ρ.symm x (F x) (CovariantDerivative.leviCivitaConnection I S G x u)
  rw [hF'] at h1
  rw [hG'] at h2
  simp only [← hF, ← hG]
  linarith

/-- Every tangent vector at a point is the gradient, at this point, of some smooth function. Nothing
is said about a vector field near the point. -/
theorem MetricPairing.exists_metricGradient_eq [BoundarylessManifold I S] [T2Space S] (ρ : SmoothRiemannianMetric I S) (x : S)
    (w : TangentSpace I x) : ∃ f : C^∞⟮I, S; ℝ⟯, metricGradient ρ f x = w := by
  obtain ⟨z, hz⟩ := (exists_localCoordinates_mem_source (I := I) x).1
  have hzo : IsOpen z.source := z.toOpenPartialHomeomorph.open_source
  let L : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] ℝ := (ρ.inner x w).comp (mvfderiv I z x).inverse
  obtain ⟨f, hf⟩ := exists_contMDiffMap_eventuallyEq I (f := fun y ↦ L (z y)) hzo
    (L.contMDiff.comp_contMDiffOn z.contMDiffOn) hz
  refine ⟨f, ((eq_metricGradient_iff ρ f x w).2 fun u ↦ ?_).symm⟩
  have h1 : mvfderiv I f x = mvfderiv I (fun y ↦ L (z y)) x := by
    rw [mvfderiv, mvfderiv, Filter.EventuallyEq.mfderiv_eq hf]
    ext v
    rfl
  have hzd : MDifferentiableAt I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) z x :=
    (z.contMDiffOn.contMDiffAt (hzo.mem_nhds hz)).mdifferentiableAt (by simp)
  have h2 : mvfderiv I (fun y ↦ L (z y)) x u = L (mvfderiv I z x u) := by
    have h := mvfderiv_comp_apply (g := L) (f := z) x L.mdifferentiableAt hzd u
    rw [mvfderiv_eq_fderiv, L.fderiv] at h
    exact h
  have h3 : (mvfderiv I z x).inverse (mvfderiv I z x u) = u :=
    (CoordinateFrame.mvfderiv_isInvertible z hz).inverse_apply_eq.2 rfl
  rw [h1, h2]
  exact (congrArg (ρ.inner x w) h3).symm

/-- A connection is determined by the pairing identity for the gradients of a metric. -/
theorem MetricPairing.eq_of_pairing [BoundarylessManifold I S] [T2Space S] (ρ : SmoothRiemannianMetric I S) {D D' : HessianConnection I S}
    (h : ∀ (f g : C^∞⟮I, S; ℝ⟯) (x : S) (u : TangentSpace I x),
      D.hessian f x u (metricGradient ρ g x) + D.hessian g x u (metricGradient ρ f x) =
        D'.hessian f x u (metricGradient ρ g x) + D'.hessian g x u (metricGradient ρ f x)) : D = D' := by
  apply HessianConnection.ext
  ext1 f
  ext1 x
  ext v w
  obtain ⟨g, rfl⟩ := MetricPairing.exists_metricGradient_eq ρ x v
  obtain ⟨k, rfl⟩ := MetricPairing.exists_metricGradient_eq ρ x w
  have h1 := h f g x (metricGradient ρ k x)
  have h2 := h g k x (metricGradient ρ f x)
  have h3 := h k f x (metricGradient ρ g x)
  have s1 := D.symm f x (metricGradient ρ g x) (metricGradient ρ k x)
  have s2 := D.symm g x (metricGradient ρ k x) (metricGradient ρ f x)
  have s3 := D.symm k x (metricGradient ρ f x) (metricGradient ρ g x)
  have t1 := D'.symm f x (metricGradient ρ g x) (metricGradient ρ k x)
  have t2 := D'.symm g x (metricGradient ρ k x) (metricGradient ρ f x)
  have t3 := D'.symm k x (metricGradient ρ f x) (metricGradient ρ g x)
  linarith

/-- Check of `HessianConnection.IsRiemannianConnection`: the connection is compatible with the
metric: `u ⟨grad f, grad g⟩ = ∇f(u, grad g) + ∇g(u, grad f)`. For a connection of the book, which
has no torsion, this characterizes the Riemannian connection. -/
theorem HessianConnection_isRiemannianConnection_iff [BoundarylessManifold I S] [T2Space S] (D : HessianConnection I S)
    (ρ : SmoothRiemannianMetric I S) :
    D.IsRiemannianConnection ρ ↔ ∀ (f g : C^∞⟮I, S; ℝ⟯) (x : S) (u : TangentSpace I x),
      mvfderiv I (fun y ↦ ρ.inner y (metricGradient ρ f y) (metricGradient ρ g y)) x u =
        D.hessian f x u (metricGradient ρ g x) + D.hessian g x u (metricGradient ρ f x) := by
  refine ⟨fun hD ↦ MetricPairing.mvfderiv_inner_metricGradient hD, fun h ↦ ?_⟩
  obtain ⟨D', hD', -⟩ := existsUnique_isRiemannianConnection ρ
  have : D = D' := MetricPairing.eq_of_pairing ρ fun f g x u ↦
    (h f g x u).symm.trans (MetricPairing.mvfderiv_inner_metricGradient hD' f g x u)
  rwa [this]

end Kallenberg.Internal.StochasticGeometry
