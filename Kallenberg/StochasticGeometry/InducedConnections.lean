/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.AmbientDrift
public import Kallenberg.Internal.StochasticGeometry.ClockDensity
public import Kallenberg.Internal.StochasticGeometry.NormalCriterion
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # The connection induced by an embedding, and its martingales

[kallenberg2021], 35.8. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg

/-! ### The induced connection on a submanifold -/

section InducedConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] {n : ℕ} {φ : S → EuclideanSpace ℝ (Fin n)}
  {U : Set (EuclideanSpace ℝ (Fin n))} {π : EuclideanSpace ℝ (Fin n) → S}

/-- [kallenberg2021], Theorem 35.8 (i): the flat connection of `ℝ^n` induces a connection on the
submanifold `S`, given by `∇_S f = φ^{*2} ∇ (f ∘ π)`. -/
theorem existsUnique_isInducedByEmbedding (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ) (hπ : IsOrthogonalRetractionOn I φ U π) :
    ∃! D : HessianConnection I S, D.IsInducedByEmbedding φ π := by
  exact Kallenberg.Internal.StochasticGeometry.existsUnique_isInducedByEmbedding hφ hπ

/-- [kallenberg2021], Theorem 35.8 (ii): a semimartingale in `S` is a martingale for the induced
connection iff its drift in `ℝ^n` is `H · C`, for a nondecreasing continuous process `C` and a
bounded measurable process `H` with `H_t` orthogonal to the tangent space at `X_t`. In this case `C`
can be taken adapted with `C_0 = 0`, and `H` progressive. -/
theorem isConnectionMartingale_iff_exists_isNormalDrift {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ) (hπ : IsOrthogonalRetractionOn I φ U π)
    {D : HessianConnection I S} (hD : D.IsInducedByEmbedding φ π) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) :
    (IsConnectionMartingale D 𝓕 P X ↔ ∃ H C, IsNormalDrift I φ 𝓕 P X H C) ∧
      (IsConnectionMartingale D 𝓕 P X → ∃ H C, IsNormalDrift I φ 𝓕 P X H C ∧ IsStronglyProgressive 𝓕 H ∧ Adapted 𝓕 C ∧ ∀ᵐ ω ∂P, C 0 ω = 0) := by
  exact Kallenberg.Internal.StochasticGeometry.isConnectionMartingale_iff_exists_isNormalDrift h𝓕 hφ hπ hD hX

end InducedConnection

end Kallenberg
