/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.RiemannianConnections

/-! # Auxiliary results: The connection induced by every isometric embedding

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.IsometricEmbeddings`. -/

@[expose] public section

open Manifold
open scoped Manifold

/-- The order of differentiability `∞` of Mathlib. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]

/-- A connection is Riemannian if and only if every isometric embedding induces it, when there is
one. -/
theorem HessianConnection_isRiemannianConnection_iff_forall_isInducedBy {ρ : SmoothRiemannianMetric I S}
    (hS : ∃ (n : ℕ) (φ : S → EuclideanSpace ℝ (Fin n)), IsIsometricEmbedding ρ (euclideanMetric (EuclideanSpace ℝ (Fin n))) φ)
    (D : HessianConnection I S) :
    D.IsRiemannianConnection ρ ↔
      ∀ (n : ℕ) (φ : S → EuclideanSpace ℝ (Fin n)), IsIsometricEmbedding ρ (euclideanMetric (EuclideanSpace ℝ (Fin n))) φ → D.IsInducedBy φ := by
  refine ⟨fun h n φ hφ ↦ (IsIsometricEmbedding.isRiemannianConnection_iff hφ D).1.1 h, fun h ↦ ?_⟩
  obtain ⟨n, φ, hφ⟩ := hS
  exact (IsIsometricEmbedding.isRiemannianConnection_iff hφ D).1.2 (h n φ hφ)

end Kallenberg.Internal.StochasticGeometry
