/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.LineConnection
public import Kallenberg.Internal.StochasticGeometry.MetricConnection
public import Kallenberg.Internal.StochasticGeometry.MetricPairing
public import Kallenberg.Internal.StochasticGeometry.PositiveMetric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Auxiliary results: Exponential metric on the line

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricGeodesics`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-- On the line the differential of a function is its derivative: `df(u) = f'(x) u`. -/
theorem LineMetric.mvfderiv_real (f : ℝ → ℝ) (x u : ℝ) : mvfderiv 𝓘(ℝ, ℝ) f x u = deriv f x * u := by
  rw [mvfderiv_eq_fderiv]
  change fderiv ℝ f x u = deriv f x * u
  rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

/-- The gradient of a function for the metric `e^{2x} dx²` on the line is `e^{-2x} f'(x)`. -/
theorem LineMetric.metricGradient_exp (ρ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ)
    (hρ : ∀ x u v : ℝ, ρ.inner x u v = Real.exp (2 * x) * (u * v)) (f : ℝ → ℝ) (x : ℝ) :
    metricGradient ρ f x = Real.exp (-(2 * x)) * deriv f x := by
  refine ((eq_metricGradient_iff ρ f x (Real.exp (-(2 * x)) * deriv f x : ℝ)).2 fun u' ↦ ?_).symm
  let u : ℝ := u'
  refine (hρ x (Real.exp (-(2 * x)) * deriv f x) u).trans (Eq.trans ?_ (LineMetric.mvfderiv_real f x u).symm)
  have h : Real.exp (2 * x) * Real.exp (-(2 * x)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination deriv f x * u * h

/-- The derivative of the pairing `ρ(grad f, grad g) = e^{-2x} f' g'` of two gradients, for the
metric `e^{2x} dx²` on the line. -/
theorem LineMetric.mvfderiv_inner_metricGradient_exp (ρ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ)
    (hρ : ∀ x u v : ℝ, ρ.inner x u v = Real.exp (2 * x) * (u * v)) (f g : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (x u : ℝ) :
    mvfderiv 𝓘(ℝ, ℝ) (fun y ↦ ρ.inner y (metricGradient ρ f y) (metricGradient ρ g y)) x u =
      Real.exp (-(2 * x)) * (deriv (deriv f) x * deriv g x + deriv f x * deriv (deriv g) x - 2 * (deriv f x * deriv g x)) * u := by
  have hfun : (fun y ↦ ρ.inner y (metricGradient ρ f y) (metricGradient ρ g y)) =
      fun y : ℝ ↦ Real.exp (-(2 * y)) * (deriv f y * deriv g y) := by
    funext y
    rw [LineMetric.metricGradient_exp ρ hρ f y, LineMetric.metricGradient_exp ρ hρ g y]
    refine (hρ y (Real.exp (-(2 * y)) * deriv f y) (Real.exp (-(2 * y)) * deriv g y)).trans ?_
    have h : Real.exp (2 * y) * Real.exp (-(2 * y)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination Real.exp (-(2 * y)) * deriv f y * deriv g y * h
  have hd (k : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) : HasDerivAt (deriv k) (deriv (deriv k) x) x :=
    ((contDiff_infty_iff_deriv.1 k.contMDiff.contDiff).2.differentiable (by simp) x).hasDerivAt
  have he : HasDerivAt (fun y : ℝ ↦ Real.exp (-(2 * y))) (Real.exp (-(2 * x)) * -(2 * 1)) x :=
    ((hasDerivAt_id x).const_mul 2).neg.exp
  have hprod := he.mul ((hd f).mul (hd g))
  rw [hfun, LineMetric.mvfderiv_real]
  refine (congrArg (· * u) hprod.deriv).trans ?_
  simp only [Pi.mul_apply]
  ring

/-- A connection on the line with `∇f = f'' - f'` is the Riemannian connection of the metric
`e^{2x} dx²`. -/
theorem LineMetric.isRiemannianConnection_of_hessian_eq (ρ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ)
    (hρ : ∀ x u v : ℝ, ρ.inner x u v = Real.exp (2 * x) * (u * v)) {D : HessianConnection 𝓘(ℝ, ℝ) ℝ}
    (hD : ∀ (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (x u v : ℝ), D.hessian f x u v = (deriv (deriv f) x - deriv f x) * (u * v)) :
    D.IsRiemannianConnection ρ := by
  refine (HessianConnection_isRiemannianConnection_iff D ρ).2 fun f g x u ↦ ?_
  let u' : ℝ := u
  refine (LineMetric.mvfderiv_inner_metricGradient_exp ρ hρ f g x u').trans ?_
  rw [LineMetric.metricGradient_exp ρ hρ f x, LineMetric.metricGradient_exp ρ hρ g x]
  refine Eq.trans ?_ (congrArg₂ (· + ·) (hD f x u' (Real.exp (-(2 * x)) * deriv g x))
    (hD g x u' (Real.exp (-(2 * x)) * deriv f x))).symm
  ring

/-- Check of `HessianConnection.IsRiemannianConnection` on the line, for a metric other than that of
Mathlib: the metric `e^{2x} dx²` has the connection `∇f = f'' - f'`. The instance of Mathlib for the
Euclidean metric of `ℝ` plays no role. -/
theorem isRiemannianConnection_real_exp_iff (ρ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ) (hρ : ∀ x u v : ℝ, ρ.inner x u v = Real.exp (2 * x) * (u * v))
    (D : HessianConnection 𝓘(ℝ, ℝ) ℝ) :
    D.IsRiemannianConnection ρ ↔
      ∀ (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (x u v : ℝ), D.hessian f x u v = (deriv (deriv f) x - deriv f x) * (u * v) := by
  refine ⟨fun hD ↦ ?_, LineMetric.isRiemannianConnection_of_hessian_eq ρ hρ⟩
  obtain ⟨D₀, hD₀, -⟩ := existsUnique_hessianConnection_real (Γ := fun _ ↦ 1) contDiff_const
  simp only [one_mul] at hD₀
  rwa [(existsUnique_isRiemannianConnection ρ).unique hD (LineMetric.isRiemannianConnection_of_hessian_eq ρ hρ hD₀)]

end Kallenberg.Internal.StochasticGeometry
