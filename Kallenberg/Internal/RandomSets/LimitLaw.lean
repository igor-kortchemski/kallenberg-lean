/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.FellTopology
public import Kallenberg.RandomSets.SeparatingClasses
public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.RandomSets.FinitePatterns
public import Kallenberg.Internal.RandomSets.HitSandwich

import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Compactness.Compact

/-! # Auxiliary results: A common law by compactness and Portmanteau

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.HittingLaws`.

The laws of random closed sets form a compact space. The bounds that an alternating function imposes
on the masses of the open and of the compact hitting events are closed conditions on the law, and
finitely many of them can be satisfied together; hence one law satisfies all of them. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal Topology

namespace Kallenberg.Internal.RandomSets

/-- An upper bound for the mass of an open set and a lower bound for the mass of a closed set define
together a closed set of probability measures. -/
private lemma isClosed_setOf_measure_le_and_le_measure {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] {G F : Set X} (hG : IsOpen G) (hF : IsClosed F) (a b : ℝ≥0∞) :
    IsClosed {ρ : ProbabilityMeasure X | (ρ : Measure X) G ≤ a ∧ b ≤ (ρ : Measure X) F} := by
  rw [isClosed_iff_frequently]
  intro ρ hρ
  have hlim : Tendsto (fun ν : ProbabilityMeasure X ↦ ν) (𝓝 ρ) (𝓝 ρ) := tendsto_id
  exact ⟨(ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG).trans (liminf_le_of_frequently_le' (hρ.mono fun _ h ↦ h.1)),
    (le_limsup_of_frequently_le' (hρ.mono fun _ h ↦ h.2)).trans (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hF)⟩

/-- An alternating function which vanishes at `∅` is nonnegative. -/
private lemma nonneg_of_isAlternatingOn {S : Type*} {𝒰 : Set (Set S)} (he : ∅ ∈ 𝒰) {p : Set S → ℝ} (hp : IsAlternatingOn p 𝒰) (h0 : p ∅ = 0)
    {U : Set S} (hU : U ∈ 𝒰) : 0 ≤ p U := by
  simpa [unionDifference, h0] using hp [U] (List.cons_ne_nil U []) (by simpa using hU) ∅ he

/-- [kallenberg2021], Theorem 34.22 (ii): let `𝒰` be a separating class, closed under finite unions,
and let `p` be alternating on `𝒰`, with `p(∅) = 0` and `p ≤ 1`. Then there is a random closed set
whose hitting function is the outer capacity of `p` on the compact sets and the inner capacity of
`p` on the open sets. The random closed set is the identity map on the space of closed sets, with a
probability measure `μ`. That `p ≥ 0` and that `p` is non-decreasing follow from the hypotheses. The
sets of `𝒰` need not be Borel sets. -/
theorem exists_hittingFunction_eq_outerCapacity_and_eq_innerCapacity {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
    {𝒰 : Set (Set S)} (h𝒰 : IsSeparatingClass 𝒰)
    (hunion : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, U ∪ V ∈ 𝒰) {p : Set S → ℝ} (hp : IsAlternatingOn p 𝒰) (h0 : p ∅ = 0) (h1 : ∀ U ∈ 𝒰, p U ≤ 1) :
    ∃ μ : Measure (FellCloseds S), IsProbabilityMeasure μ ∧ (∀ K, IsCompact K → hittingFunction id μ K = outerCapacity 𝒰 p K) ∧
      ∀ G, IsOpen G → hittingFunction id μ G = innerCapacity 𝒰 p G := by
  obtain ⟨hcompact, hmetrizable⟩ := compactSpace_and_metrizableSpace_fellCloseds (S := S)
  have he : ∅ ∈ 𝒰 := ClassRefinement.empty_mem h𝒰
  let C : 𝒰 → Set (ProbabilityMeasure (FellCloseds S)) := fun U ↦
    {ρ | (ρ : Measure (FellCloseds S)) (FellCloseds.hit (interior U.val)) ≤ ENNReal.ofReal (p U.val) ∧
      ENNReal.ofReal (p U.val) ≤ (ρ : Measure (FellCloseds S)) (FellCloseds.hit (closure U.val))}
  have hC : ∀ U, IsClosed (C U) := fun U ↦
    isClosed_setOf_measure_le_and_le_measure (HitSubbasis.open_hit isOpen_interior) (HitSubbasis.closed_hit (h𝒰.isCompact_closure U.val U.2)) _ _
  have hfin : ∀ s : Finset 𝒰, (⋂ U ∈ s, C U).Nonempty := by
    intro s
    obtain ⟨μ, hμ, -, hs⟩ := FinitePatterns.realize he hunion hp h0 h1 s
    refine ⟨⟨μ, hμ⟩, Set.mem_iInter₂.2 fun U hU ↦ ?_⟩
    have hmass : ENNReal.ofReal (p U.val) = μ (FellCloseds.hit U.val) := by
      rw [← hs U hU, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    change μ _ ≤ _ ∧ _ ≤ μ _
    rw [hmass]
    exact ⟨measure_mono (HitSubbasis.mono interior_subset), measure_mono (HitSubbasis.mono subset_closure)⟩
  obtain ⟨ρ, hρ⟩ := CompactSpace.iInter_nonempty hC hfin
  refine ⟨ρ, inferInstance, HitSandwich.recover aemeasurable_id h𝒰 fun U hU ↦ ?_⟩
  obtain ⟨hint, hcl⟩ := Set.mem_iInter.1 hρ ⟨U, hU⟩
  exact ⟨ENNReal.toReal_le_of_le_ofReal (nonneg_of_isAlternatingOn he hp h0 hU) hint,
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top (ρ : Measure (FellCloseds S)) _)).1 hcl⟩

end Kallenberg.Internal.RandomSets
