/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.Definitions
public import Kallenberg.Internal.RandomSets.ClassRefinement
public import Kallenberg.Internal.RandomSets.CountableTests
public import Kallenberg.Internal.RandomSets.LevelSeparation

/-! # Separating classes

[kallenberg2021], 34.22, A6.2, A6.3. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Definitions: hitting functions -/

namespace Kallenberg

/-! ### Checks: separating classes, capacities -/

section Separating

variable {S : Type*} [TopologicalSpace S]

/-- [kallenberg2021], in the proof of Theorem 34.22: a separating class satisfies the stronger
property `K ⊆ interior U`, `closure U ⊆ G`. -/
theorem exists_subset_interior_and_closure_subset_of_isSeparatingClass [LocallyCompactSpace S] [T2Space S] {𝒰 : Set (Set S)}
    (h𝒰 : IsSeparatingClass 𝒰) {K G : Set S} (hK : IsCompact K) (hG : IsOpen G) (hKG : K ⊆ G) :
    ∃ U ∈ 𝒰, K ⊆ interior U ∧ closure U ⊆ G := by
  exact Kallenberg.Internal.RandomSets.exists_subset_interior_and_closure_subset_of_isSeparatingClass h𝒰 hK hG hKG

/-- [kallenberg2021], Lemma A6.2: for a real, non-decreasing function `h` of the relatively compact
Borel sets, the sets `B` with `h(interior B) = h(closure B)` form a separating class. -/
theorem isSeparatingClass_setOf_interior_eq_closure [LocallyCompactSpace S] [T2Space S] [MeasurableSpace S]
    [BorelSpace S] {h : Set S → ℝ} (hh : MonotoneOn h {B | MeasurableSet B ∧ IsCompact (closure B)}) :
    IsSeparatingClass {B : Set S | (MeasurableSet B ∧ IsCompact (closure B)) ∧ h (interior B) = h (closure B)} := by
  exact Kallenberg.Internal.RandomSets.isSeparatingClass_setOf_interior_eq_closure hh

/-- [kallenberg2021], Lemma A6.3: every separating class contains a countable separating class. -/
theorem exists_countable_isSeparatingClass [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] {𝒰 : Set (Set S)}
    (h𝒰 : IsSeparatingClass 𝒰) : ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ IsSeparatingClass 𝒱 := by
  exact Kallenberg.Internal.RandomSets.exists_countable_isSeparatingClass h𝒰

/-- [kallenberg2021], before Theorem 34.22: the inner and outer capacities of a non-decreasing
function do not change if the class `𝒰` is replaced by a separating subclass. -/
theorem innerCapacity_eq_and_outerCapacity_eq_of_subset [LocallyCompactSpace S] [T2Space S] {α : Type*} [ConditionallyCompleteLinearOrder α]
    {𝒰 𝒱 : Set (Set S)} (h𝒰 : IsSeparatingClass 𝒰) (h𝒱 : IsSeparatingClass 𝒱) (hsub : 𝒱 ⊆ 𝒰) {h : Set S → α} (hh : MonotoneOn h 𝒰) :
    (∀ G, IsOpen G → innerCapacity 𝒱 h G = innerCapacity 𝒰 h G) ∧ ∀ K, IsCompact K → outerCapacity 𝒱 h K = outerCapacity 𝒰 h K := by
  exact Kallenberg.Internal.RandomSets.innerCapacity_eq_and_outerCapacity_eq_of_subset h𝒰 h𝒱 hsub hh

end Separating

end Kallenberg
