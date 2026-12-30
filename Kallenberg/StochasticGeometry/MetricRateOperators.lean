/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.FiberEvaluation
public import Kallenberg.Internal.StochasticGeometry.FieldCoordinates
public import Kallenberg.Internal.StochasticGeometry.FlatLaplacian
public import Kallenberg.Internal.StochasticGeometry.TraceBasis
public import Kallenberg.StochasticGeometry.ManifoldDiffusionData

/-! # Traces, measurable fields and rate operators

[kallenberg2021], 35.19, 35.23. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty

universe u w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Definitions: Lévy processes in a group -/

namespace Kallenberg

/-! ### Checks: trace, Laplacian, harmonic maps -/

section ChecksMetric

/-- Check of `metricTrace`: `tr b = ∑_i b(e_i, e_i)` for every orthonormal basis of the tangent
space, the second form of formula (11). -/
theorem metricTrace_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*}
    [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] (ρ : SmoothRiemannianMetric I S) (x : S) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ (TangentSpace I x)) (he : ∀ i j, ρ.inner x (e i) (e j) = if i = j then 1 else 0)
    (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : metricTrace ρ x b = ∑ i, b (e i) (e i) := by
  exact Kallenberg.Internal.StochasticGeometry.metricTrace_eq_sum ρ x e he b

/-- Check of `metricTrace`: the trace of the metric itself is the dimension. -/
theorem metricTrace_inner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] (ρ : SmoothRiemannianMetric I S) (x : S) :
    metricTrace ρ x (ρ.inner x) = Module.finrank ℝ E := by
  exact Kallenberg.Internal.StochasticGeometry.metricTrace_inner ρ x

/-- Check of `metricLaplacian`: for the Euclidean metric and the flat connection it is the Laplacian
of Mathlib. -/
theorem metricLaplacian_euclideanMetric {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (f : C^∞⟮𝓘(ℝ, F), F; ℝ⟯)
    (x : F) : metricLaplacian (euclideanMetric F) (flatConnection F) f x = Laplacian.laplacian (f : F → ℝ) x := by
  exact Kallenberg.Internal.StochasticGeometry.metricLaplacian_euclideanMetric f x

/-- Check of `IsHarmonicMap`: for a function on a Euclidean space it means `Δφ = 0`. -/
theorem isHarmonicMap_real_iff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (φ : C^∞⟮𝓘(ℝ, F), F; ℝ⟯) :
    IsHarmonicMap (euclideanMetric F) (flatConnection F) (flatConnection ℝ) φ ↔ ∀ x, Laplacian.laplacian (φ : F → ℝ) x = 0 := by
  exact Kallenberg.Internal.StochasticGeometry.isHarmonicMap_real_iff φ

end ChecksMetric

/-! ### Checks: vector fields and tensor fields, rate operators -/

section ChecksFields

/-- Check of `IsMeasurableVectorField`: on a vector space it is the measurability of the map `a`. -/
theorem isMeasurableVectorField_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (a : F → F) : IsMeasurableVectorField 𝓘(ℝ, F) (S := F) a ↔ Measurable a := by
  exact Kallenberg.Internal.StochasticGeometry.isMeasurableVectorField_iff a

/-- Check of `IsMeasurableTensorField`: on a vector space it is the measurability of `⟨c, b⟩` for
the constant forms `b`, that is, of the components of `c`. -/
theorem isMeasurableTensorField_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (c : F → (F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] ℝ) : IsMeasurableTensorField 𝓘(ℝ, F) (S := F) c ↔ ∀ b : F →L[ℝ] F →L[ℝ] ℝ, Measurable fun x ↦ c x b := by
  exact Kallenberg.Internal.StochasticGeometry.isMeasurableTensorField_iff c

/-- Check of `IsSmoothTensorField`: on a vector space it is the smoothness of `⟨c, b⟩` for the
constant forms `b`, that is, of the components of `c`. -/
theorem isSmoothTensorField_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (c : F → (F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] ℝ) : IsSmoothTensorField 𝓘(ℝ, F) (S := F) c ↔ ∀ b : F →L[ℝ] F →L[ℝ] ℝ, ContDiff ℝ ∞ fun x ↦ c x b := by
  exact Kallenberg.Internal.StochasticGeometry.isSmoothTensorField_iff c

/-- Check of `IsRateOperator`: these are the maps `L b (x) = ⟨c(x), b(x)⟩`, for a smooth field `c`
of symmetric, nonnegative tensors, which `L` determines. -/
theorem isRateOperator_iff_existsUnique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
    (L : SmoothBilinearForm I S →ₗ[ℝ] C^∞⟮I, S; ℝ⟯) :
    IsRateOperator L ↔ ∃! c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ, IsSmoothTensorField I c ∧
      (∀ x, ∀ b b' : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ, (∀ u v, b' u v = b v u) → c x b' = c x b) ∧
        (∀ x, ∀ b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ, (∀ u, 0 ≤ b u u) → 0 ≤ c x b) ∧ ∀ b x, L b x = c x (b x) := by
  exact Kallenberg.Internal.StochasticGeometry.isRateOperator_iff_existsUnique L

end ChecksFields

end Kallenberg
