/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.GradientField
public import Kallenberg.Internal.StochasticGeometry.MetricExistence
public import Kallenberg.Internal.StochasticGeometry.PathLengths
public import Kallenberg.Internal.StochasticGeometry.PositiveMetric
public import Kallenberg.Internal.StochasticGeometry.RotationLength
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Riemannian metrics, gradients and lengths of curves

[kallenberg2021], 35.20, 35.21. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg

/-! ### Checks: Riemannian metrics, length and energy -/

section ChecksMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- Check of `SmoothRiemannianMetric`: every smooth bilinear form that is symmetric and positive
definite, as in the book, is a Riemannian metric. The other condition of Mathlib is automatic in
finite dimension. -/
theorem exists_smoothRiemannianMetric_eq (b : SmoothBilinearForm I S) (hs : ∀ (x : S) (u v : TangentSpace I x), b x u v = b x v u)
    (hp : ∀ (x : S) (u : TangentSpace I x), u ≠ 0 → 0 < b x u u) : ∃ ρ : SmoothRiemannianMetric I S, ρ.toSmoothBilinearForm = b := by
  exact Kallenberg.Internal.StochasticGeometry.exists_smoothRiemannianMetric_eq b hs hp

/-- Check of `SmoothRiemannianMetric`: every manifold of the class has a Riemannian metric. -/
theorem nonempty_smoothRiemannianMetric [T2Space S] [SecondCountableTopology S] : Nonempty (SmoothRiemannianMetric I S) := by
  exact Kallenberg.Internal.StochasticGeometry.nonempty_smoothRiemannianMetric

/-- Check of `metricGradient`: `ρ(grad f, u) = df(u)`, and this determines the gradient. -/
theorem eq_metricGradient_iff (ρ : SmoothRiemannianMetric I S) (f : S → ℝ) (x : S) (w : TangentSpace I x) :
    w = metricGradient ρ f x ↔ ∀ u : TangentSpace I x, ρ.inner x w u = mvfderiv I f x u := by
  exact Kallenberg.Internal.StochasticGeometry.eq_metricGradient_iff ρ f x w

/-- Check of `metricGradient`: the gradient of a smooth function is a smooth vector field. So the
Lie derivative along it is meaningful. -/
theorem exists_smoothVectorField_eq_metricGradient (ρ : SmoothRiemannianMetric I S) (f : C^∞⟮I, S; ℝ⟯) :
    ∃ u : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯, ∀ x, u x = metricGradient ρ f x := by
  exact Kallenberg.Internal.StochasticGeometry.exists_smoothVectorField_eq_metricGradient ρ f

/-- Check of `metricGradient`: for the Euclidean metric it is the gradient of Mathlib. -/
theorem metricGradient_euclideanMetric {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : C^∞⟮𝓘(ℝ, F), F; ℝ⟯) (x : F) : metricGradient (euclideanMetric F) f x = gradient f x := by
  exact Kallenberg.Internal.StochasticGeometry.metricGradient_euclideanMetric f x

open scoped Bundle in
omit [FiniteDimensional ℝ E] in
/-- Check of `curveLength`: for a compact interval it is the length of Mathlib, for the instance
given by the metric `ρ`. -/
theorem curveLength_Icc_eq_pathELength (ρ : SmoothRiemannianMetric I S) (γ : ℝ → S) (a b : ℝ) :
    letI : Bundle.RiemannianBundle (fun x : S ↦ TangentSpace I x) := ⟨ρ.toRiemannianMetric⟩
    curveLength ρ γ (Set.Icc a b) = pathELength I γ a b := by
  exact Kallenberg.Internal.StochasticGeometry.curveLength_Icc_eq_pathELength ρ γ a b

/-- Check of `curveLength` and `curveEnergy` in a Euclidean space: the uniform motion with velocity
`c` on `[a, b]` has the length `|c| (b - a)` and the energy `½ |c|² (b - a)`. For `a = b` both are
`0`. -/
theorem curveLength_and_curveEnergy_line {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x c : F) (a b : ℝ) :
    curveLength (euclideanMetric F) (fun t ↦ x + t • c) (Set.Icc a b) = ENNReal.ofReal (‖c‖ * (b - a)) ∧
      curveEnergy (euclideanMetric F) (fun t ↦ x + t • c) (Set.Icc a b) = ENNReal.ofReal (‖c‖ ^ 2 / 2 * (b - a)) := by
  exact Kallenberg.Internal.StochasticGeometry.curveLength_and_curveEnergy_line x c a b

/-- Check of `IsIsometricEmbedding` and `curveLength` on the circle, with the metric induced by `ℂ`:
such a metric exists, and the rotation `e^{ict}` has the length `|c| (b - a)` on `[a, b]`. -/
theorem curveLength_circle :
    (∃ ρ : SmoothRiemannianMetric (𝓡 1) Circle, IsIsometricEmbedding ρ (euclideanMetric ℂ) fun z : Circle ↦ (z : ℂ)) ∧
      ∀ ρ : SmoothRiemannianMetric (𝓡 1) Circle, IsIsometricEmbedding ρ (euclideanMetric ℂ) (fun z : Circle ↦ (z : ℂ)) →
        ∀ a b c : ℝ, curveLength ρ (fun t ↦ Circle.exp (c * t)) (Set.Icc a b) = ENNReal.ofReal (|c| * (b - a)) := by
  exact Kallenberg.Internal.StochasticGeometry.curveLength_circle

end ChecksMetric

end Kallenberg
