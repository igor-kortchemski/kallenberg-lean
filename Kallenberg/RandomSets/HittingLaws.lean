/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.RandomSets.FellTopology
public import Kallenberg.Internal.RandomSets.FinitePatterns
public import Kallenberg.Internal.RandomSets.HitMeasurability
public import Kallenberg.Internal.RandomSets.HitSandwich
public import Kallenberg.Internal.RandomSets.LawDetermination
public import Kallenberg.Internal.RandomSets.LimitLaw
public import Kallenberg.Internal.RandomSets.MassApproximation
public import Kallenberg.Internal.RandomSets.StationaryHits
public import Kallenberg.RandomSets.SeparatingClasses

/-! # Hitting functions of random closed sets

[kallenberg2021], 34.22, A6.1. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Definitions: hitting functions -/

namespace Kallenberg

/-! ### Checks: random closed sets, hitting functions -/

section Hitting

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [TopologicalSpace S] {φ : Ω → FellCloseds S}

/-- A consequence of [kallenberg2021], Theorem A6.1 (ii)–(iii): a map `φ` into `FellCloseds S` is
measurable iff its hitting events are measurable for every open set, and iff its hitting events are
measurable for every compact set. -/
theorem measurable_fellCloseds_iff [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] :
    (Measurable φ ↔ ∀ G, IsOpen G → MeasurableSet {ω | ((φ ω : Set S) ∩ G).Nonempty}) ∧
      (Measurable φ ↔ ∀ K, IsCompact K → MeasurableSet {ω | ((φ ω : Set S) ∩ K).Nonempty}) := by
  exact Kallenberg.Internal.RandomSets.measurable_fellCloseds_iff

/-- Check of `hittingFunction`: for a Borel set `B`, the event `{φ ∩ B ≠ ∅}` is measurable for the
completion of `P`, and `h(B)` is the mass, as a real number, that the law of `φ` gives to the closed
sets that hit `B`. For an infinite mass both sides are `0`. -/
theorem nullMeasurableSet_hit_and_hittingFunction_eq [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S]
    [BorelSpace S] [SFinite P] (hφ : AEMeasurable φ P) {B : Set S} (hB : MeasurableSet B) :
    NullMeasurableSet {ω | φ ω ∈ FellCloseds.hit B} P ∧ hittingFunction φ P B = (P.map φ).real (FellCloseds.hit B) := by
  exact Kallenberg.Internal.RandomSets.nullMeasurableSet_hit_and_hittingFunction_eq hφ hB

/-- Check of `hittingFunction`, and comparison with `IsStationaryRandomClosedSet`: a random closed
set in a group is stationary iff its hitting function on the compact sets is invariant under the
translations. -/
theorem isStationaryRandomClosedSet_iff_hittingFunction_image_add_eq {E : Type*} [TopologicalSpace E] [AddGroup E] [IsTopologicalAddGroup E]
    [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E] [IsProbabilityMeasure P] {φ : Ω → FellCloseds E} (hφ : Measurable φ) :
    IsStationaryRandomClosedSet (fun ω ↦ (φ ω : Set E)) P ↔
      ∀ (r : E) (K : Set E), IsCompact K → hittingFunction φ P ((r + ·) '' K) = hittingFunction φ P K := by
  exact Kallenberg.Internal.RandomSets.isStationaryRandomClosedSet_iff_hittingFunction_image_add_eq hφ

end Hitting

/-! ### 34.22: alternating functions and random closed sets -/

section Choquet

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]

/-- For the first part of [kallenberg2021], Theorem 34.22 (i), the hitting function of an almost
everywhere measurable random closed set under a finite measure is alternating on all Borel sets. -/
theorem isAlternatingOn_hittingFunction [MeasurableSpace S] [BorelSpace S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {φ : Ω → FellCloseds S} (hφ : AEMeasurable φ P) : IsAlternatingOn (hittingFunction φ P) {B | MeasurableSet B} := by
  exact Kallenberg.Internal.RandomSets.isAlternatingOn_hittingFunction hφ

/-- [kallenberg2021], Theorem 34.22 (i), second part: the hitting function `h` of a random closed
set is equal to its outer capacity on the compact sets and to its inner capacity on the open sets,
for every separating class `𝒰`. The sets of `𝒰` need not be Borel sets, and `𝒰` need not be closed
under unions. -/
theorem hittingFunction_eq_outerCapacity_and_eq_innerCapacity {𝒰 : Set (Set S)} (h𝒰 : IsSeparatingClass 𝒰) {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {φ : Ω → FellCloseds S} (hφ : AEMeasurable φ P) :
    (∀ K, IsCompact K → hittingFunction φ P K = outerCapacity 𝒰 (hittingFunction φ P) K) ∧
      ∀ G, IsOpen G → hittingFunction φ P G = innerCapacity 𝒰 (hittingFunction φ P) G := by
  exact Kallenberg.Internal.RandomSets.hittingFunction_eq_outerCapacity_and_eq_innerCapacity h𝒰 hφ

/-- [kallenberg2021], Theorem 34.22 (ii): let `𝒰` be a separating class, closed under finite unions,
and let `p` be alternating on `𝒰`, with `p(∅) = 0` and `p ≤ 1`. Then there is a random closed set
whose hitting function is the outer capacity of `p` on the compact sets and the inner capacity of
`p` on the open sets. The random closed set is the identity map on the space of closed sets, with a
probability measure `μ`. That `p ≥ 0` and that `p` is non-decreasing follow from the hypotheses. The
sets of `𝒰` need not be Borel sets. -/
theorem exists_hittingFunction_eq_outerCapacity_and_eq_innerCapacity {𝒰 : Set (Set S)} (h𝒰 : IsSeparatingClass 𝒰)
    (hunion : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, U ∪ V ∈ 𝒰) {p : Set S → ℝ} (hp : IsAlternatingOn p 𝒰) (h0 : p ∅ = 0) (h1 : ∀ U ∈ 𝒰, p U ≤ 1) :
    ∃ μ : Measure (FellCloseds S), IsProbabilityMeasure μ ∧ (∀ K, IsCompact K → hittingFunction id μ K = outerCapacity 𝒰 p K) ∧
      ∀ G, IsOpen G → hittingFunction id μ G = innerCapacity 𝒰 p G := by
  exact Kallenberg.Internal.RandomSets.exists_hittingFunction_eq_outerCapacity_and_eq_innerCapacity h𝒰 hunion hp h0 h1

/-- Complement to [kallenberg2021], Theorem 34.22: the law of a random closed set is determined by
its hitting function on a separating class, for instance on the compact sets. So the law in part
(ii) is unique. -/
theorem map_eq_of_hittingFunction_eq {𝒰 : Set (Set S)} (h𝒰 : IsSeparatingClass 𝒰) {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {φ : Ω → FellCloseds S} {ψ : Ω' → FellCloseds S}
    (hφ : AEMeasurable φ P) (hψ : AEMeasurable ψ P') (h : ∀ U ∈ 𝒰, hittingFunction φ P U = hittingFunction ψ P' U) : P.map φ = P'.map ψ := by
  exact Kallenberg.Internal.RandomSets.map_eq_of_hittingFunction_eq h𝒰 hφ hψ h

end Choquet

end Kallenberg
