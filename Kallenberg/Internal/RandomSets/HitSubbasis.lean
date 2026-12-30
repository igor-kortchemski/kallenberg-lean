/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.Definitions
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.ProperSpace

import Mathlib.Basic.ENNReal.Basic
import Mathlib.Topology.Continuous
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order
import Mathlib.Topology.Order.Basic

/-! # Auxiliary results: Hit sets and continuous point distances

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.FellTopology`. -/

@[expose] public section

open TopologicalSpace

namespace Kallenberg.Internal.RandomSets.HitSubbasis

variable {S : Type*} [TopologicalSpace S]

/-- The set of closed sets hitting an open set is open in the Fell topology. -/
theorem open_hit {G : Set S} (h : IsOpen G) : IsOpen (FellCloseds.hit G) :=
  isOpen_generateFrom_of_mem (Or.inl ⟨G, h, rfl⟩)

/-- The set of closed sets hitting a compact set is closed in the Fell topology. -/
theorem closed_hit {K : Set S} (h : IsCompact K) : IsClosed (FellCloseds.hit K) := by
  rw [← isOpen_compl_iff]
  exact isOpen_generateFrom_of_mem (Or.inr ⟨K, h, rfl⟩)

/-- Hitting is monotone in the set being hit. -/
theorem mono {A B : Set S} (h : A ⊆ B) : FellCloseds.hit A ⊆ FellCloseds.hit B := by
  rintro F ⟨x, hxF, hxA⟩
  exact ⟨x, hxF, h hxA⟩

/-- The closed sets hitting a union are those hitting one of the two sets. -/
theorem hit_union (A B : Set S) : FellCloseds.hit (A ∪ B) = FellCloseds.hit A ∪ FellCloseds.hit B := by
  ext F
  change ((F : Set S) ∩ (A ∪ B)).Nonempty ↔
    ((F : Set S) ∩ A).Nonempty ∨ ((F : Set S) ∩ B).Nonempty
  rw [Set.inter_union_distrib_left, Set.union_nonempty]

end Kallenberg.Internal.RandomSets.HitSubbasis

open TopologicalSpace

namespace Kallenberg.Internal.RandomSets.HitSubbasis

/-- For a proper metric space, the distance from a fixed point to a closed set is continuous for the
Fell topology. -/
theorem coord {S : Type*} [MetricSpace S] [ProperSpace S] (s : S) :
    Continuous (fun F : FellCloseds S ↦ Metric.infEDist s (F : Set S)) := by
  rw [continuous_iff_continuousAt]
  intro F₀
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    obtain ⟨r, hr0, har, hrd⟩ := ENNReal.lt_iff_exists_real_btwn.mp ha
    have hopen : IsOpen ((FellCloseds.hit (Metric.closedBall s r))ᶜ) := by
      rw [isOpen_compl_iff]
      exact closed_hit (isCompact_closedBall s r)
    have hmem : F₀ ∈ (FellCloseds.hit (Metric.closedBall s r))ᶜ := by
      rw [Set.mem_compl_iff]
      change ¬ ((F₀ : Set S) ∩ Metric.closedBall s r).Nonempty
      rintro ⟨y, hyF, hyball⟩
      have hdist : dist s y ≤ r := Metric.mem_closedBall'.mp hyball
      have hed : edist s y ≤ ENNReal.ofReal r := (edist_le_ofReal hr0).mpr hdist
      have hle : Metric.infEDist s (F₀ : Set S) ≤ ENNReal.ofReal r :=
        le_trans (Metric.infEDist_le_edist_of_mem hyF) hed
      exact hrd.not_ge hle
    filter_upwards [hopen.mem_nhds hmem] with F hF
    have hge : ENNReal.ofReal r ≤ Metric.infEDist s (F : Set S) := by
      rw [Metric.le_infEDist]
      intro y hyF
      by_contra hge
      have hlt : edist s y < ENNReal.ofReal r := not_le.mp hge
      have hdist : dist s y ≤ r := (edist_le_ofReal hr0).mp hlt.le
      exact hF ⟨y, hyF, Metric.mem_closedBall'.mpr hdist⟩
    exact lt_of_lt_of_le har hge
  · intro b hb
    have hopen : IsOpen (FellCloseds.hit (Metric.eball s b)) :=
      open_hit Metric.isOpen_eball
    have hmem : F₀ ∈ FellCloseds.hit (Metric.eball s b) := by
      obtain ⟨y, hyF, hyed⟩ := Metric.infEDist_lt_iff.mp hb
      exact ⟨y, hyF, Metric.mem_eball'.mpr hyed⟩
    filter_upwards [hopen.mem_nhds hmem] with F hF
    obtain ⟨y, hyF, hyball⟩ := hF
    have hyed : edist s y < b := Metric.mem_eball'.mp hyball
    exact lt_of_le_of_lt (Metric.infEDist_le_edist_of_mem hyF) hyed

end Kallenberg.Internal.RandomSets.HitSubbasis
