/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.AllEmbeddings
public import Kallenberg.StochasticGeometry.RiemannianConnections

/-! # The Riemannian connection and all isometric embeddings

[kallenberg2021], 35.21. -/

@[expose] public section

open Manifold
open scoped Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]

/-- [kallenberg2021], Theorem 35.21 (v), as a characterization that does not name an embedding: if
`(S, ρ)` has at least one isometric embedding into some `ℝⁿ`, then a connection on `S` is the
Riemannian connection of `ρ` if and only if it is the connection induced by `φ`, for every isometric
embedding `φ` of `(S, ρ)` into some `ℝⁿ`.

The hypothesis `hS` is the conclusion of the embedding theorem of Nash, which holds for every
Riemannian manifold that is Hausdorff and second countable. The book cites that theorem, and it is
not proved in this library. Without `hS` the right side would hold for every connection on a
manifold that has no isometric embedding. For a given embedding, see
`IsIsometricEmbedding.isRiemannianConnection_iff`, which needs no such hypothesis. -/
theorem HessianConnection.isRiemannianConnection_iff_forall_isInducedBy {ρ : SmoothRiemannianMetric I S}
    (hS : ∃ (n : ℕ) (φ : S → EuclideanSpace ℝ (Fin n)), IsIsometricEmbedding ρ (euclideanMetric (EuclideanSpace ℝ (Fin n))) φ)
    (D : HessianConnection I S) :
    D.IsRiemannianConnection ρ ↔
      ∀ (n : ℕ) (φ : S → EuclideanSpace ℝ (Fin n)), IsIsometricEmbedding ρ (euclideanMetric (EuclideanSpace ℝ (Fin n))) φ → D.IsInducedBy φ := by
  exact Kallenberg.Internal.StochasticGeometry.HessianConnection_isRiemannianConnection_iff_forall_isInducedBy hS D

end Kallenberg
