/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.Definitions
public import Kallenberg.Internal.RandomSets.FellCompact
public import Kallenberg.Internal.RandomSets.HitSubbasis
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Metrizable.Basic

import Kallenberg.Internal.Measure.HilbertSpace
import Kallenberg.Internal.Measure.Groups
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Separation.Hausdorff

/-! # Auxiliary results: Metrization by countably many distances

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.FellTopology`. -/

@[expose] public section

open TopologicalSpace

namespace Kallenberg.Internal.RandomSets

/-- Two closed sets with the same distances to the points of a dense set are equal. -/
private theorem eq_of_infEDist_eq {S : Type*} [MetricSpace S] {T : Set S} (hT : Dense T) {F G : FellCloseds S}
    (h : ∀ s : T, Metric.infEDist (s : S) (F : Set S) = Metric.infEDist (s : S) (G : Set S)) : F = G := by
  have heq : (fun s ↦ Metric.infEDist s (F : Set S)) = fun s ↦ Metric.infEDist s (G : Set S) :=
    hT.denseRange_val.equalizer Metric.continuous_infEDist Metric.continuous_infEDist (funext h)
  refine SetLike.ext fun x ↦ ?_
  have hF := Metric.mem_iff_infEDist_zero_of_closed (x := x) (show IsClosed (F : Set S) from TopologicalSpace.Closeds.isClosed F)
  have hG := Metric.mem_iff_infEDist_zero_of_closed (x := x) (show IsClosed (G : Set S) from TopologicalSpace.Closeds.isClosed G)
  have hx : Metric.infEDist x (F : Set S) = Metric.infEDist x (G : Set S) := congrFun heq x
  rw [← hx] at hG
  exact hF.trans hG.symm

/-- The space of closed sets of a proper metric space is metrizable: the distances to the points of
a countable dense set embed it in a countable product. -/
private theorem metrizableSpace_of_properSpace (S : Type*) [MetricSpace S] [ProperSpace S] :
    MetrizableSpace (FellCloseds S) := by
  have hcompact : CompactSpace (FellCloseds S) := FellCompact.compact S
  obtain ⟨T, hTc, hTd⟩ := TopologicalSpace.exists_countable_dense S
  have hcount : Countable T := hTc.to_subtype
  let f : FellCloseds S → T → ENNReal := fun F s ↦ Metric.infEDist (s : S) (F : Set S)
  have hf : Continuous f := continuous_pi fun s ↦ HitSubbasis.coord (s : S)
  have hinj : Function.Injective f := fun F G h ↦ eq_of_infEDist_eq hTd (congrFun h)
  exact (hf.isClosedEmbedding hinj).isEmbedding.metrizableSpace

/-- The space of closed sets of a locally compact, second countable Hausdorff space is metrizable.
-/
private theorem metrizableSpace_fellCloseds (S : Type*) [t : TopologicalSpace S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [T2Space S] : MetrizableSpace (FellCloseds S) := by
  obtain ⟨m, hm, hp⟩ := Kallenberg.Internal.Measure.exists_metricSpace_properSpace S
  subst hm
  exact metrizableSpace_of_properSpace S

/-- [kallenberg2021], Theorem A6.1 (ii): the space of closed sets is compact and metrizable. -/
theorem compactSpace_and_metrizableSpace_fellCloseds {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [T2Space S] : CompactSpace (FellCloseds S) ∧ MetrizableSpace (FellCloseds S) :=
  ⟨FellCompact.compact S, metrizableSpace_fellCloseds S⟩

/-- The space of closed sets of a locally compact, second countable Hausdorff space is Polish. -/
theorem polishSpace_fellCloseds (S : Type*) [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
    [T2Space S] : PolishSpace (FellCloseds S) := by
  obtain ⟨hcompact, hmetrizable⟩ := compactSpace_and_metrizableSpace_fellCloseds (S := S)
  have hsecond : SecondCountableTopology (FellCloseds S) := inferInstance
  exact Kallenberg.Internal.Measure.polishSpace_of_locallyCompact (FellCloseds S)

end Kallenberg.Internal.RandomSets
