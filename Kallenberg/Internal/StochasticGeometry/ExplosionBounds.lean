/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Compactness and explosion

Proofs of statements of `Kallenberg.StochasticGeometry.ProjectionChecks`: the explosion time of a
process in a manifold is the usual one in a Euclidean space, where the closed balls are compact, and
it is infinite in a compact manifold. -/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace Kallenberg.Internal.StochasticGeometry

/-- Check of `IsManifoldExplosionTime`: in a Euclidean space it is `IsExplosionTime`, the notion
used for stochastic equations. -/
theorem isManifoldExplosionTime_iff_isExplosionTime {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {F : Type*} [NormedAddCommGroup F] [ProperSpace F]
    {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → F} : IsManifoldExplosionTime P ζ X ↔ IsExplosionTime P ζ X := by
  constructor
  · intro h
    filter_upwards [h] with ω hω hζ K
    obtain ⟨t, ht, hK⟩ := hω hζ (Metric.closedBall 0 K) (isCompact_closedBall 0 K)
    rw [mem_closedBall_zero_iff, not_le] at hK
    exact ⟨t, ht, hK.le⟩
  · intro h
    filter_upwards [h] with ω hω hζ K hK
    obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
    obtain ⟨t, ht, hCt⟩ := hω hζ (C + 1)
    exact ⟨t, ht, fun hmem ↦ by linarith [hC _ hmem]⟩

/-- Check of `IsManifoldExplosionTime`: there is no explosion in a compact manifold. -/
theorem IsManifoldExplosionTime_eq_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → S} (h : IsManifoldExplosionTime P ζ X) : ∀ᵐ ω ∂P, ζ ω = ⊤ := by
  filter_upwards [h] with ω hω
  by_contra hζ
  obtain ⟨t, -, ht⟩ := hω hζ Set.univ isCompact_univ
  exact ht (Set.mem_univ _)

end Kallenberg.Internal.StochasticGeometry
