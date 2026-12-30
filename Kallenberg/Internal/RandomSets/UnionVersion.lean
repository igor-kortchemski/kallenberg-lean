/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.HittingLaws
public import Kallenberg.InfinitelyDivisible.Definitions
public import Kallenberg.Internal.RandomSets.PoissonAtoms
public import Kallenberg.Internal.RandomSets.HitMeasurability

import Kallenberg.Internal.RandomSets.FellMetric
import Kallenberg.Internal.RandomSets.HitSubbasis
import Mathlib.Data.Set.Finite.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.LocallyFinite

/-! # Auxiliary results: Local closedness and one measurable version

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.PoissonUnions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.RandomSets

/-- A union of closed sets, finitely many of which hit each set of a compact exhaustion, is closed.
-/
private theorem isClosed_biUnion_of_finite_hit {S : Type*} [TopologicalSpace S] (K : CompactExhaustion S)
    (A : Set (FellCloseds S)) (hA : ∀ n, {F ∈ FellCloseds.hit (K n) | F ∈ A}.Finite) :
    IsClosed (⋃ F ∈ A, (F : Set S)) := by
  rw [Set.biUnion_eq_iUnion]
  refine LocallyFinite.isClosed_iUnion (fun x ↦ ?_) fun F ↦ (show IsClosed ((F.1 : FellCloseds S) : Set S) from TopologicalSpace.Closeds.isClosed F.1)
  obtain ⟨n, hn⟩ := K.exists_mem_nhds x
  exact ⟨K n, hn, ((hA n).preimage Subtype.val_injective.injOn).subset fun F hF ↦ ⟨hF, F.2⟩⟩

section Poisson

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {η : Ω → Measure (FellCloseds S)} {ν : Measure (FellCloseds S)}

/-- Almost surely, the union of the atoms is closed, and it hits `B` iff the process charges the
closed sets that hit `B`, simultaneously for all `B` for which these form a measurable set. -/
private theorem ae_coe_eq_and_counts (hη : IsPoissonProcess η ν P)
    (hν : ∀ K : Set S, IsCompact K → ν (FellCloseds.hit K) < ∞) :
    ∀ᵐ ω ∂P, (FellCloseds.atomUnion (η ω) : Set S) = ⋃ F ∈ {F : FellCloseds S | 0 < η ω {F}}, (F : Set S) ∧
      ∀ B : Set S, MeasurableSet (FellCloseds.hit B) →
        (FellCloseds.atomUnion (η ω) ∈ FellCloseds.hit B ↔ 0 < η ω (FellCloseds.hit B)) := by
  have hpolish : PolishSpace (FellCloseds S) := polishSpace_fellCloseds S
  let K : CompactExhaustion S := CompactExhaustion.choice S
  filter_upwards [PoissonAtoms.atoms hη (fun n ↦ FellCloseds.hit (K n))
    (fun n ↦ (HitSubbasis.closed_hit (K.isCompact n)).measurableSet) fun n ↦ hν _ (K.isCompact n)]
    with ω ⟨hatom, hfin⟩
  have hcoe : (FellCloseds.atomUnion (η ω) : Set S) =
      ⋃ F ∈ {F : FellCloseds S | 0 < η ω {F}}, (F : Set S) :=
    (isClosed_biUnion_of_finite_hit K _ hfin).closure_eq
  refine ⟨hcoe, fun B hB ↦ ?_⟩
  rw [hatom _ hB]
  change ((FellCloseds.atomUnion (η ω) : Set S) ∩ B).Nonempty ↔ _
  rw [hcoe]
  constructor
  · rintro ⟨x, hx, hxB⟩
    obtain ⟨F, hF, hxF⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨F, ⟨x, hxF, hxB⟩, hF⟩
  · rintro ⟨F, ⟨x, hxF, hxB⟩, hF⟩
    exact ⟨x, Set.mem_iUnion₂.mpr ⟨F, hF, hxF⟩, hxB⟩

end Poisson

/-- Almost surely, simultaneously for all sets `B` such that the closed sets hitting `B` form a
measurable set, the closed union of the atoms of the Poisson process hits `B` iff the process
charges the closed sets hitting `B`. -/
theorem UnionVersion.counts {S : Type*} {Ω : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
    [T2Space S] {m : MeasurableSpace Ω} {P : Measure Ω} {η : Ω → Measure (FellCloseds S)} {ν : Measure (FellCloseds S)}
    (hη : IsPoissonProcess η ν P) (hν : ∀ K : Set S, IsCompact K → ν (FellCloseds.hit K) < ∞) :
    ∀ᵐ ω ∂P, ∀ B : Set S, MeasurableSet (FellCloseds.hit B) →
      (FellCloseds.atomUnion (η ω) ∈ FellCloseds.hit B ↔ 0 < η ω (FellCloseds.hit B)) :=
  (ae_coe_eq_and_counts hη hν).mono fun _ h ↦ h.2

section Poisson

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {η : Ω → Measure (FellCloseds S)} {ν : Measure (FellCloseds S)}

/-- In the setting before Theorem 34.21 of [kallenberg2021], let `η` be a Poisson process of closed
sets whose intensity `ν` is finite on the sets `{F ; F ∩ K ≠ ∅}` for compact `K`. The union of the
atoms of `η` is almost surely closed, and its closure is an almost everywhere measurable random
closed set. It is not needed that `ν {∅} = 0`. -/
theorem ae_coe_atomUnion_eq_and_aemeasurable (hη : IsPoissonProcess η ν P) (hν : ∀ K : Set S, IsCompact K → ν (FellCloseds.hit K) < ∞) :
    (∀ᵐ ω ∂P, (FellCloseds.atomUnion (η ω) : Set S) = ⋃ F ∈ {F : FellCloseds S | 0 < η ω {F}}, (F : Set S)) ∧
      AEMeasurable (fun ω ↦ FellCloseds.atomUnion (η ω)) P := by
  classical
  refine ⟨(ae_coe_eq_and_counts hη hν).mono fun _ h ↦ h.1, ?_⟩
  obtain ⟨N, hsub, hN, hPN⟩ := exists_measurable_superset_of_null (ae_iff.mp (UnionVersion.counts hη hν))
  have hgood : ∀ ω ∉ N, ∀ B : Set S, MeasurableSet (FellCloseds.hit B) →
      (FellCloseds.atomUnion (η ω) ∈ FellCloseds.hit B ↔ 0 < η ω (FellCloseds.hit B)) :=
    fun ω hω ↦ not_not.mp fun h ↦ hω (hsub h)
  refine ⟨fun ω ↦ if ω ∈ N then FellCloseds.closure ∅ else FellCloseds.atomUnion (η ω), ?_, ?_⟩
  · refine measurable_fellCloseds_iff.1.2 fun G hG ↦ ?_
    have hhit : MeasurableSet (FellCloseds.hit G) := (HitSubbasis.open_hit hG).measurableSet
    have hset : {ω | (((if ω ∈ N then FellCloseds.closure ∅ else FellCloseds.atomUnion (η ω) : FellCloseds S) : Set S) ∩ G).Nonempty} =
        Nᶜ ∩ {ω | 0 < η ω (FellCloseds.hit G)} := by
      ext ω
      by_cases hω : ω ∈ N
      · have hempty : ((FellCloseds.closure ∅ : FellCloseds S) : Set S) = ∅ := closure_empty
        simp [hω, hempty]
      · have hcount : ((FellCloseds.atomUnion (η ω) : Set S) ∩ G).Nonempty ↔ 0 < η ω (FellCloseds.hit G) :=
          hgood ω hω G hhit
        simpa [hω] using hcount
    rw [hset]
    exact hN.compl.inter (measurableSet_lt measurable_const ((Measure.measurable_coe hhit).comp hη.measurable))
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hPN] with ω hω
    exact (ite_eq_right hω).symm

end Poisson

end Kallenberg.Internal.RandomSets
