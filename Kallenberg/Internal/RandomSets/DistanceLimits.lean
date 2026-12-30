/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.Definitions
public import Kallenberg.Internal.RandomSets.FellCompact
public import Kallenberg.Internal.RandomSets.HitSubbasis

import Mathlib.Topology.Constructions
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Separation.Hausdorff

/-! # Auxiliary results: Convergence of extended distance coordinates

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.FellTopology`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace Topology
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.RandomSets

/-- [kallenberg2021], Theorem A6.1 (i): for a proper metric space, convergence of a family of
closed sets to a closed set in the Fell topology is equivalent to convergence of all the distance
coordinates `s ↦ infEDist s (F i)`. -/
theorem tendsto_fellCloseds_iff_tendsto_infEDist {S ι : Type*} [MetricSpace S] [ProperSpace S]
    {l : Filter ι} {F : ι → FellCloseds S} {F₀ : FellCloseds S} :
    Tendsto F l (𝓝 F₀) ↔
      ∀ s, Tendsto (fun i ↦ Metric.infEDist s (F i : Set S)) l
        (𝓝 (Metric.infEDist s (F₀ : Set S))) := by
  have : CompactSpace (FellCloseds S) := FellCompact.compact S
  let Φ : FellCloseds S → S → ℝ≥0∞ := fun F s ↦ Metric.infEDist s (F : Set S)
  have hcont : Continuous Φ := continuous_pi_iff.mpr fun s => HitSubbasis.coord s
  have hinj : Function.Injective Φ := by
    intro F G hFG
    apply SetLike.ext
    intro s
    change s ∈ (F : Set S) ↔ s ∈ (G : Set S)
    rw [Metric.mem_iff_infEDist_zero_of_closed (show IsClosed (F : Set S) from TopologicalSpace.Closeds.isClosed F),
      Metric.mem_iff_infEDist_zero_of_closed (show IsClosed (G : Set S) from TopologicalSpace.Closeds.isClosed G)]
    have hFG' : Metric.infEDist s (F : Set S) = Metric.infEDist s (G : Set S) :=
      congrFun hFG s
    exact hFG' ▸ Iff.rfl
  have hclosed : IsClosedEmbedding Φ := hcont.isClosedEmbedding hinj
  have hiff : Tendsto F l (𝓝 F₀) ↔ Tendsto (Φ ∘ F) l (𝓝 (Φ F₀)) :=
    hclosed.tendsto_nhds_iff
  constructor
  · intro h s
    exact (tendsto_pi_nhds.mp (hiff.mp h)) s
  · intro h
    exact hiff.mpr (tendsto_pi_nhds.mpr h)

end Kallenberg.Internal.RandomSets
