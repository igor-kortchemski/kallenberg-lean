/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
import Kallenberg.Internal.StochasticGeometry.PositiveMetric
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Trace

/-! # Auxiliary results: Trace in orthonormal coordinates

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricRateOperators`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-- Check of `metricTrace`: `tr b = ∑_i b(e_i, e_i)` for every orthonormal basis of the tangent
space, the second form of formula (11). -/
theorem metricTrace_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    (ρ : SmoothRiemannianMetric I S) (x : S) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ (TangentSpace I x)) (he : ∀ i j, ρ.inner x (e i) (e j) = if i = j then 1 else 0)
    (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : metricTrace ρ x b = ∑ i, b (e i) (e i) := by
  classical
  have : FiniteDimensional ℝ (TangentSpace I x) := e.finiteDimensional_of_finite
  have : FiniteDimensional ℝ E :=
    (tangentSpaceCastModel (I := I) x).toLinearEquiv.finiteDimensional
  have hinv : (ρ.inner x).IsInvertible := PositiveMetric.invertible ρ x
  unfold metricTrace
  rw [LinearMap.trace_eq_matrix_trace ℝ e]
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change e.repr ((ρ.inner x).inverse (b (e i))) i = b (e i) (e i)
  have hcoord : ∀ w : TangentSpace I x, e.repr w i = ρ.inner x w (e i) := by
    intro w
    have hsum : (∑ j, e.repr w j • e j) = w := e.sum_repr w
    refine (?_ : ρ.inner x w (e i) = e.repr w i).symm
    calc
      ρ.inner x w (e i) = ρ.inner x (∑ j, e.repr w j • e j) (e i) := by
        rw [hsum]
      _ = ∑ j, e.repr w j * ρ.inner x (e j) (e i) := by
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      _ = ∑ j, e.repr w j * (if j = i then 1 else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [he j i]
      _ = e.repr w i := by
        simp
  rw [hcoord]
  exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i)) (hinv.self_apply_inverse (b (e i)))

/-- Check of `metricTrace`: the trace of the metric itself is the dimension. -/
theorem metricTrace_inner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] (ρ : SmoothRiemannianMetric I S) (x : S) :
    metricTrace ρ x (ρ.inner x) = Module.finrank ℝ E := by
  classical
  have hinv : (ρ.inner x).IsInvertible := PositiveMetric.invertible ρ x
  unfold metricTrace
  have hcomp : (ρ.inner x).inverse.comp (ρ.inner x) = ContinuousLinearMap.id ℝ (TangentSpace I x) :=
    hinv.inverse_comp_self
  calc
    LinearMap.trace ℝ (TangentSpace I x) (((ρ.inner x).inverse.comp (ρ.inner x)).toLinearMap)
        = LinearMap.trace ℝ (TangentSpace I x) (LinearMap.id : TangentSpace I x →ₗ[ℝ] TangentSpace I x) := by
      rw [hcomp]
      rfl
    _ = (Module.finrank ℝ (TangentSpace I x) : ℝ) := LinearMap.trace_id ℝ (TangentSpace I x)
    _ = (Module.finrank ℝ E : ℝ) := by
      rw [(tangentSpaceCastModel (I := I) x).toLinearEquiv.finrank_eq]

end Kallenberg.Internal.StochasticGeometry
