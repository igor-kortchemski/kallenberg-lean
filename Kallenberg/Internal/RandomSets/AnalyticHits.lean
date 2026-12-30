/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.Definitions
public import Kallenberg.Internal.RandomSets.FellMetric
public import Kallenberg.Internal.RandomSets.HitSubbasis

import Kallenberg.Internal.Measure.Groups
import Kallenberg.Internal.Measure.Topology
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Neighborhoods

/-! # Auxiliary results: Universal measurability by incidence projection

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.FellTopology`. -/

@[expose] public section

open MeasureTheory TopologicalSpace

namespace Kallenberg.Internal.RandomSets

/-- [kallenberg2021], Theorem A6.1 (iv): for every Borel set `B`, the set `{F ; F ∩ B ≠ ∅}` is
universally measurable. -/
theorem nullMeasurableSet_fellCloseds_hit {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
    {B : Set S} (hB : MeasurableSet B) (μ : Measure (FellCloseds S)) [SFinite μ] :
    NullMeasurableSet (FellCloseds.hit B) μ := by
  have hPolishS : PolishSpace S := Kallenberg.Internal.Measure.polishSpace_of_locallyCompact S
  have hPolishF : PolishSpace (FellCloseds S) := polishSpace_fellCloseds S
  let I : Set (FellCloseds S × S) := {z | z.2 ∈ (z.1 : Set S)}
  have hIclosed : IsClosed I := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨F, x⟩ hx
    have hxF : x ∉ (F : Set S) := hx
    have hFopen : IsOpen (F : Set S)ᶜ := (show IsClosed (F : Set S) from TopologicalSpace.Closeds.isClosed F).isOpen_compl
    obtain ⟨K, hKc, hxK, hKF⟩ := exists_compact_between (K := {x}) (U := (F : Set S)ᶜ)
      isCompact_singleton hFopen (by
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        exact hxF)
    let O : Set (FellCloseds S × S) := (FellCloseds.hit K)ᶜ ×ˢ interior K
    have hOopen : IsOpen O :=
      ((HitSubbasis.closed_hit hKc).isOpen_compl).prod isOpen_interior
    have hmem : (F, x) ∈ O := by
      refine ⟨?_, hxK (Set.mem_singleton x)⟩
      show ¬ ((F : Set S) ∩ K).Nonempty
      rintro ⟨y, hyF, hyK⟩
      exact hKF hyK hyF
    have hOsub : O ⊆ Iᶜ := by
      rintro ⟨G, y⟩ ⟨hG, hyK⟩ hGI
      have hyK' : y ∈ K := interior_subset hyK
      exact hG ⟨y, hGI, hyK'⟩
    exact Filter.mem_of_superset (hOopen.mem_nhds hmem) hOsub
  have hImeas : MeasurableSet I := hIclosed.measurableSet
  have hAmeas : MeasurableSet (I ∩ Prod.snd ⁻¹' B) :=
    hImeas.inter (hB.preimage measurable_snd)
  obtain ⟨ν, hνfin, hμν, -⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  have hν : IsFiniteMeasure ν := hνfin
  have hproj : NullMeasurableSet (Prod.fst '' (I ∩ Prod.snd ⁻¹' B)) ν :=
    MeasureTheory.nullMeasurableSet_fst_image_of_standardBorelSpace hAmeas ν
  have hEq : Prod.fst '' (I ∩ Prod.snd ⁻¹' B) = FellCloseds.hit B := by
    ext F
    constructor
    · rintro ⟨⟨G, x⟩, ⟨hGI, hxB⟩, hFG⟩
      rw [← hFG]
      exact ⟨x, hGI, hxB⟩
    · rintro ⟨x, hxF, hxB⟩
      exact ⟨(F, x), ⟨hxF, hxB⟩, rfl⟩
  rw [← hEq]
  exact hproj.mono_ac hμν

end Kallenberg.Internal.RandomSets
