/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.HessianFromCov
public import Kallenberg.Internal.StochasticGeometry.KoszulSmooth

/-! # Auxiliary results: Levi-Civita Hessian

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.RiemannianConnections`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]

/-- [kallenberg2021], Theorem 35.21, existence and uniqueness: a Riemannian metric has exactly one
Riemannian connection. -/
theorem existsUnique_isRiemannianConnection [T2Space S] (ρ : SmoothRiemannianMetric I S) : ∃! D : HessianConnection I S, D.IsRiemannianConnection ρ := by
  let _ : Bundle.RiemannianBundle (fun x : S ↦ TangentSpace I x) := ⟨ρ.toRiemannianMetric⟩
  have _ : CovariantDerivative.ContMDiffCovariantDerivative (CovariantDerivative.leviCivitaConnection I S) ∞ :=
    KoszulSmooth.smooth ρ
  exact existsUnique_isAssociated (CovariantDerivative.leviCivitaConnection I S)
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I)

end Kallenberg.Internal.StochasticGeometry
