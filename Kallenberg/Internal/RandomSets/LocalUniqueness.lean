/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.PoissonUnions
public import Kallenberg.PotentialTheory.DefinitionsEquilibrium

import Kallenberg.Internal.RandomSets.LawDetermination
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Topology.Compactness.SigmaCompact

/-! # Auxiliary results: Uniqueness by finite hit restrictions

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.GreenCapacityLaw`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.RandomSets.LocalUniqueness

/-- For finite hitting events of compact sets `A` and `B`, the real mass of the hitting event of `B`
under the restriction to the hitting event of `A` is given by inclusion-exclusion. -/
theorem hit_restrict {S : Type*} [TopologicalSpace S] {μ : Measure (FellCloseds S)} {A B : Set S}
    (ha : IsCompact A) (hb : IsCompact B) (fa : μ (FellCloseds.hit A) ≠ ∞)
    (fb : μ (FellCloseds.hit B) ≠ ∞) :
    (μ.restrict (FellCloseds.hit A)).real (FellCloseds.hit B) =
      μ.real (FellCloseds.hit A) + μ.real (FellCloseds.hit B) -
        μ.real (FellCloseds.hit (A ∪ B)) := by
  have hAm : MeasurableSet (FellCloseds.hit A) := (HitSubbasis.closed_hit ha).measurableSet
  have hBm : MeasurableSet (FellCloseds.hit B) := (HitSubbasis.closed_hit hb).measurableSet
  have hinter : (μ.restrict (FellCloseds.hit A)).real (FellCloseds.hit B) =
      μ.real (FellCloseds.hit A ∩ FellCloseds.hit B) := by
    rw [measureReal_restrict_apply' hAm, Set.inter_comm]
  have hunion : μ.real (FellCloseds.hit (A ∪ B)) =
      μ.real (FellCloseds.hit A ∪ FellCloseds.hit B) := by
    rw [HitSubbasis.hit_union]
  have hinc := measureReal_union_add_inter (μ := μ) (s := FellCloseds.hit A)
    (t := FellCloseds.hit B) hBm fa fb
  linarith

/-- Two measures on the space of closed sets are equal if they vanish on the empty closed set and
assign the same finite mass to the hitting events of all sets in a separating class closed under
binary unions. -/
theorem unique {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [T2Space S] {R : Set (Set S)} (hs : IsSeparatingClass R)
    (hk : ∀ B ∈ R, IsCompact B) (hu : ∀ B ∈ R, ∀ V ∈ R, B ∪ V ∈ R)
    {μ ν : Measure (FellCloseds S)} (hm : μ {F | (F : Set S) = ∅} = 0)
    (hn : ν {F | (F : Set S) = ∅} = 0)
    (h : ∀ A ∈ R, μ (FellCloseds.hit A) = ν (FellCloseds.hit A) ∧
      μ (FellCloseds.hit A) < ∞) :
    μ = ν := by
  have hloc : ∀ A ∈ R, μ.restrict (FellCloseds.hit A) = ν.restrict (FellCloseds.hit A) := by
    intro A hA
    have hcompA : IsCompact A := hk A hA
    have hfinμ : IsFiniteMeasure (μ.restrict (FellCloseds.hit A)) :=
      isFiniteMeasure_restrict.mpr (ne_of_lt (h A hA).2)
    have hfinν : IsFiniteMeasure (ν.restrict (FellCloseds.hit A)) := by
      rw [isFiniteMeasure_restrict, ← (h A hA).1]
      exact ne_of_lt (h A hA).2
    refine LawDetermination.finite_ext hs (μ := μ.restrict (FellCloseds.hit A))
      (ν := ν.restrict (FellCloseds.hit A)) ?_ ?_
    · rw [measureReal_def, measureReal_def, Measure.restrict_apply_univ,
        Measure.restrict_apply_univ, (h A hA).1]
    · intro B hB
      have hcompB : IsCompact B := hk B hB
      have hAB : A ∪ B ∈ R := hu A hA B hB
      have hfinAμ : μ (FellCloseds.hit A) ≠ ∞ := ne_of_lt (h A hA).2
      have hfinBμ : μ (FellCloseds.hit B) ≠ ∞ := ne_of_lt (h B hB).2
      have hfinAν : ν (FellCloseds.hit A) ≠ ∞ := by
        rw [← (h A hA).1]
        exact hfinAμ
      have hfinBν : ν (FellCloseds.hit B) ≠ ∞ := by
        rw [← (h B hB).1]
        exact hfinBμ
      rw [hit_restrict hcompA hcompB hfinAμ hfinBμ,
        hit_restrict hcompA hcompB hfinAν hfinBν]
      simp only [measureReal_def, (h A hA).1, (h B hB).1, (h (A ∪ B) hAB).1]
  let K : CompactExhaustion S := CompactExhaustion.choice S
  have hchoose : ∀ n : ℕ, ∃ A ∈ R, K n ⊆ A ∧ A ⊆ Set.univ := fun n =>
    hs.exists_between (K n) Set.univ (K.isCompact n) isOpen_univ (Set.subset_univ _)
  choose A hAR hKA _ using hchoose
  have hcover : (⋃ n : ℕ, FellCloseds.hit (A n)) = {F : FellCloseds S | (F : Set S) ≠ ∅} := by
    ext F
    constructor
    · intro hF
      rw [Set.mem_iUnion] at hF
      rcases hF with ⟨n, hn⟩
      rcases hn with ⟨x, hxF, _⟩
      exact Set.nonempty_iff_ne_empty.mp ⟨x, hxF⟩
    · intro hF
      rw [Set.mem_iUnion]
      rcases Set.nonempty_iff_ne_empty.mpr hF with ⟨x, hx⟩
      rcases K.exists_mem x with ⟨n, hxn⟩
      exact ⟨n, ⟨x, hx, hKA n hxn⟩⟩
  have hres : μ.restrict (⋃ n : ℕ, FellCloseds.hit (A n)) =
      ν.restrict (⋃ n : ℕ, FellCloseds.hit (A n)) :=
    Measure.restrict_iUnion_congr.mpr (fun n => hloc (A n) (hAR n))
  have hμ : μ.restrict {F : FellCloseds S | (F : Set S) ≠ ∅} = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    simpa using hm
  have hν : ν.restrict {F : FellCloseds S | (F : Set S) ≠ ∅} = ν := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    simpa using hn
  rw [← hμ, ← hν, ← hcover]
  exact hres

end Kallenberg.Internal.RandomSets.LocalUniqueness
