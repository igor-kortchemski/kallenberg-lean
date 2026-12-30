/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.CovFromHessian
public import Kallenberg.Internal.StochasticGeometry.EnergyDerivative
public import Kallenberg.Internal.StochasticGeometry.EnergyEquation
public import Kallenberg.Internal.StochasticGeometry.FirstVariation
public import Kallenberg.Internal.StochasticGeometry.FlatGeodesics
public import Kallenberg.Internal.StochasticGeometry.FrameCalculus
public import Kallenberg.Internal.StochasticGeometry.HessianFromCov
public import Kallenberg.Internal.StochasticGeometry.KoszulSmooth
public import Kallenberg.Internal.StochasticGeometry.KoszulSymbols
public import Kallenberg.Internal.StochasticGeometry.LieRules
public import Kallenberg.Internal.StochasticGeometry.LieTensor
public import Kallenberg.Internal.StochasticGeometry.LineMetric
public import Kallenberg.Internal.StochasticGeometry.MetricPairing
public import Kallenberg.Internal.StochasticGeometry.NormalChart
public import Kallenberg.Internal.StochasticGeometry.PathSubstitution
public import Kallenberg.Internal.StochasticGeometry.RadialCoordinates
public import Kallenberg.Internal.StochasticGeometry.VelocityFlow
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Covariant derivatives, geodesics of a metric and normal coordinates

[kallenberg2021], 35.21. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg

/-! ### Checks: the Riemannian connection, Lie derivatives, normal coordinates -/

section ChecksRiemannianConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]

/-- Check of `HessianConnection.IsAssociated`: a smooth covariant derivative of Mathlib without
torsion is associated with exactly one connection of the book. -/
theorem existsUnique_isAssociated [T2Space S] (cov : CovariantDerivative I E (TangentSpace I : S → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (h : cov.torsion = 0) : ∃! D : HessianConnection I S, D.IsAssociated cov := by
  exact Kallenberg.Internal.StochasticGeometry.existsUnique_isAssociated cov h

/-- Check of `HessianConnection.IsAssociated`, converse: every connection of the book is associated
with a smooth covariant derivative of Mathlib without torsion. -/
theorem HessianConnection.exists_isAssociated [T2Space S] (D : HessianConnection I S) :
    ∃ cov : CovariantDerivative I E (TangentSpace I : S → Type _),
      D.IsAssociated cov ∧ cov.torsion = 0 ∧ CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := by
  exact Kallenberg.Internal.StochasticGeometry.HessianConnection_exists_isAssociated D

/-- Check of `HessianConnection.IsRiemannianConnection`: the connection is compatible with the
metric: `u ⟨grad f, grad g⟩ = ∇f(u, grad g) + ∇g(u, grad f)`. For a connection of the book, which
has no torsion, this characterizes the Riemannian connection. -/
theorem HessianConnection.isRiemannianConnection_iff [T2Space S] (D : HessianConnection I S) (ρ : SmoothRiemannianMetric I S) :
    D.IsRiemannianConnection ρ ↔ ∀ (f g : C^∞⟮I, S; ℝ⟯) (x : S) (u : TangentSpace I x),
      mvfderiv I (fun y ↦ ρ.inner y (metricGradient ρ f y) (metricGradient ρ g y)) x u =
        D.hessian f x u (metricGradient ρ g x) + D.hessian g x u (metricGradient ρ f x) := by
  exact Kallenberg.Internal.StochasticGeometry.HessianConnection_isRiemannianConnection_iff D ρ

/-- Check of `HessianConnection.IsRiemannianConnection` on the line, for a metric other than that of
Mathlib: the metric `e^{2x} dx²` has the connection `∇f = f'' - f'`. The instance of Mathlib for the
Euclidean metric of `ℝ` plays no role. -/
theorem isRiemannianConnection_real_exp_iff (ρ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ) (hρ : ∀ x u v : ℝ, ρ.inner x u v = Real.exp (2 * x) * (u * v))
    (D : HessianConnection 𝓘(ℝ, ℝ) ℝ) :
    D.IsRiemannianConnection ρ ↔
      ∀ (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (x u v : ℝ), D.hessian f x u v = (deriv (deriv f) x - deriv f x) * (u * v) := by
  exact Kallenberg.Internal.StochasticGeometry.isRiemannianConnection_real_exp_iff ρ hρ D

omit [BoundarylessManifold I S] in
/-- Check of `lieDerivativeBilinearForm`: for smooth data it is a smooth bilinear form: at the point
`x` it depends on the fields `v` and `w` only through `v(x)` and `w(x)`. -/
theorem exists_smoothBilinearForm_eq_lieDerivative (u : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (b : SmoothBilinearForm I S) :
    ∃ β : SmoothBilinearForm I S, ∀ (v w : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (x : S),
      β x (v x) (w x) = lieDerivativeBilinearForm u (fun y ↦ b y) v w x := by
  exact Kallenberg.Internal.StochasticGeometry.exists_smoothBilinearForm_eq_lieDerivative u b

omit [BoundarylessManifold I S] in
/-- [kallenberg2021], Corollary A7.5, a check of `lieDerivativeBilinearForm`:
`𝓛_{f u} b = f 𝓛_u b + df ⊗ b(u, ·) + b(·, u) ⊗ df`. -/
theorem lieDerivativeBilinearForm_smul (f : C^∞⟮I, S; ℝ⟯) (u v w : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (b : SmoothBilinearForm I S) (x : S) :
    lieDerivativeBilinearForm (fun y ↦ f y • u y) (fun y ↦ b y) v w x =
      f x * lieDerivativeBilinearForm u (fun y ↦ b y) v w x + mvfderiv I f x (v x) * b x (u x) (w x) + b x (v x) (u x) * mvfderiv I f x (w x) := by
  exact Kallenberg.Internal.StochasticGeometry.lieDerivativeBilinearForm_smul f u v w b x

/-- Check of `lieDerivativeBilinearForm`: for the Euclidean metric,
`(𝓛_u ρ)(v, w) = ⟨u'(v), w⟩ + ⟨v, u'(w)⟩`. -/
theorem lieDerivativeBilinearForm_euclideanMetric {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u v w : F → F} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (x : F) :
    lieDerivativeBilinearForm (I := 𝓘(ℝ, F)) u (euclideanMetric F).inner v w x = inner ℝ (fderiv ℝ u x (v x)) (w x) + inner ℝ (v x) (fderiv ℝ u x (w x)) := by
  exact Kallenberg.Internal.StochasticGeometry.lieDerivativeBilinearForm_euclideanMetric hv hw x

/-- Check of `IsMetricGeodesicOn`: the geodesics of the metric `ρ` are those of its Riemannian
connection. So the critical points of the energy solve the equation of [kallenberg2021], Lemma 35.9.
-/
theorem isMetricGeodesicOn_iff_isGeodesicOn [T2Space S] {ρ : SmoothRiemannianMetric I S} {D : HessianConnection I S} (hD : D.IsRiemannianConnection ρ)
    (γ : ℝ → S) (J : Set ℝ) : IsMetricGeodesicOn ρ γ J ↔ IsGeodesicOn D γ J := by
  exact Kallenberg.Internal.StochasticGeometry.isMetricGeodesicOn_iff_isGeodesicOn hD γ J

/-- Check of `IsMetricGeodesicOn`: for the Euclidean metric the geodesics are the uniform motions on
straight lines. -/
theorem isMetricGeodesicOn_euclideanMetric_iff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J : Set ℝ}
    (hJ : IsOpen J) (hJ' : J.OrdConnected) (γ : ℝ → F) : IsMetricGeodesicOn (euclideanMetric F) γ J ↔ ∃ a c : F, ∀ t ∈ J, γ t = a + t • c := by
  exact Kallenberg.Internal.StochasticGeometry.isMetricGeodesicOn_euclideanMetric_iff hJ hJ' γ

/-- Check of `LocalCoordinates.IsNormalAt`: there are normal coordinates of the metric around every
point. So condition (i) of [kallenberg2021], Theorem 35.21, is never true for lack of such
coordinates. -/
theorem exists_isNormalAt (ρ : SmoothRiemannianMetric I S) (x : S) : ∃ z : LocalCoordinates I S (Module.finrank ℝ E), z.IsNormalAt ρ x := by
  exact Kallenberg.Internal.StochasticGeometry.exists_isNormalAt ρ x

/-- Check of `LocalCoordinates.IsNormalAt`, `LocalCoordinates.metricMatrix` and
`LocalCoordinates.metricChristoffel`: for the Euclidean metric of `ℝ^n` the Cartesian coordinates
are normal around every point, the matrix is the identity, and the Christoffel symbols are `0`. This
includes `n = 0`. -/
theorem isNormalAt_cartesian {n : ℕ} (ρ : SmoothRiemannianMetric 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)) (hρ : ∀ x u v : Fin n → ℝ, ρ.inner x u v = ∑ i, u i * v i)
    (x : Fin n → ℝ) : (LocalCoordinates.cartesian n).IsNormalAt ρ x ∧ (LocalCoordinates.cartesian n).metricMatrix ρ x = 1 ∧
      ∀ k i j, (LocalCoordinates.cartesian n).metricChristoffel ρ k i j x = 0 := by
  exact Kallenberg.Internal.StochasticGeometry.isNormalAt_cartesian ρ hρ x

end ChecksRiemannianConnection

end Kallenberg
