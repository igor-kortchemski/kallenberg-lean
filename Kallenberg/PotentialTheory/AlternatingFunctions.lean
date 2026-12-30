/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.UnionDifferences
public import Kallenberg.Internal.PotentialTheory.AlternatingHittingProcess

/-! # Alternating set functions and random set hitting probabilities

[kallenberg2021], 34.23. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### 34.23: alternating functions on a finite class of sets -/

section Alternating

variable {S : Type*}

/-- [kallenberg2021], before Corollary 34.16: the iterated differences do not depend on the order of
the sets. This is also a check of `unionDifference`, whose recursion takes the sets in the order
opposite to that of the book. -/
theorem unionDifference_perm (h : Set S → ℝ) {l l' : List (Set S)} (hl : l.Perm l') (U : Set S) :
    unionDifference h l U = unionDifference h l' U := by
  exact Kallenberg.Internal.PotentialTheory.unionDifference_perm h hl U

/-- Check of `IsAlternatingOn`: for a random set `φ` and its hitting function
`h(U) = P {φ ∩ U ≠ ∅}`, the number `(-1)^{n+1} Δ_{U₁, …, U_n} h (U)`, `n ≥ 1`, is the probability
that `φ` misses `U` and hits each of `U₁, …, U_n`. In particular `h` is alternating. -/
theorem neg_one_pow_mul_unionDifference_eq_and_isAlternatingOn {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : Ω → Set S} {𝒰 : Set (Set S)} (hφ : ∀ U ∈ 𝒰, MeasurableSet {ω | (φ ω ∩ U).Nonempty}) :
    (∀ l : List (Set S), l ≠ [] → (∀ V ∈ l, V ∈ 𝒰) → ∀ U ∈ 𝒰,
      (-1) ^ (l.length + 1) * unionDifference (fun U ↦ P.real {ω | (φ ω ∩ U).Nonempty}) l U =
        P.real {ω | φ ω ∩ U = ∅ ∧ ∀ V ∈ l, (φ ω ∩ V).Nonempty}) ∧
      IsAlternatingOn (fun U ↦ P.real {ω | (φ ω ∩ U).Nonempty}) 𝒰 := by
  exact Kallenberg.Internal.PotentialTheory.neg_one_pow_mul_unionDifference_eq_and_isAlternatingOn hφ

/-- [kallenberg2021], Lemma 34.23: let `𝒰` be a finite class of measurable sets, containing `∅` and
closed under unions, and let `h` be alternating on `𝒰`, with `h(∅) = 0` and `h ≤ 1`. Then there is a
point process `ξ` with `P {ξ U > 0} = h(U)` for all `U ∈ 𝒰`. That `h ≥ 0` follows from the
hypotheses. The space `S` is any localized measurable space, and the sets of `𝒰` need not be
bounded. -/
theorem exists_isPointProcess_measureReal_pos_eq_of_isAlternatingOn [MeasurableSpace S] [Bornology S] {𝒰 : Set (Set S)} (hfin : 𝒰.Finite)
    (hmeas : ∀ U ∈ 𝒰, MeasurableSet U) (hempty : ∅ ∈ 𝒰) (hunion : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, U ∪ V ∈ 𝒰) {h : Set S → ℝ} (hh : IsAlternatingOn h 𝒰)
    (h0 : h ∅ = 0) (h1 : ∀ U ∈ 𝒰, h U ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : Ω → Measure S), IsProbabilityMeasure P ∧ IsPointProcess ξ P ∧
      ∀ U ∈ 𝒰, P.real {ω | 0 < ξ ω U} = h U := by
  exact Kallenberg.Internal.PotentialTheory.exists_isPointProcess_measureReal_pos_eq_of_isAlternatingOn hfin hmeas hempty hunion hh h0 h1

end Alternating

end Kallenberg

