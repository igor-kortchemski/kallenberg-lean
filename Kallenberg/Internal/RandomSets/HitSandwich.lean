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
public import Kallenberg.Internal.RandomSets.ClassRefinement
public import Kallenberg.Internal.RandomSets.MassApproximation

import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! # Auxiliary results: Capacity identities from interior and closure bounds

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.HittingLaws`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace

namespace Kallenberg.Internal.RandomSets

namespace HitSandwich

/-- If a function `p` on a separating class is sandwiched between the hitting function on the
interiors and on the closures of the sets of the class, then `p` has the same outer capacity as
the hitting function on compact sets and the same inner capacity on open sets. -/
theorem recover {S : Type*} {Ω : Type*} [TopologicalSpace S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [T2Space S] {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {φ : Ω → FellCloseds S} (hφ : AEMeasurable φ P) {𝒰 : Set (Set S)}
    (hs : IsSeparatingClass 𝒰) {p : Set S → ℝ}
    (hb : ∀ U ∈ 𝒰, hittingFunction φ P (interior U) ≤ p U ∧ p U ≤ hittingFunction φ P (closure U)) :
    (∀ K, IsCompact K → hittingFunction φ P K = outerCapacity 𝒰 p K) ∧
      ∀ G, IsOpen G → hittingFunction φ P G = innerCapacity 𝒰 p G := by
  have hmono : ∀ {A B : Set S}, A ⊆ B →
      hittingFunction φ P A ≤ hittingFunction φ P B := by
    intro A B hAB
    exact measureReal_mono (Set.preimage_mono (HitSubbasis.mono hAB)) (measure_ne_top P _)
  let μ : Measure (FellCloseds S) := P.map φ
  have hcompact_eq : ∀ K, IsCompact K → hittingFunction φ P K = μ.real (FellCloseds.hit K) := by
    intro K hK
    exact (map_measureReal_apply_of_aemeasurable hφ (HitSubbasis.closed_hit hK).measurableSet).symm
  have hopen_eq : ∀ G, IsOpen G → hittingFunction φ P G = μ.real (FellCloseds.hit G) := by
    intro G hG
    exact (map_measureReal_apply_of_aemeasurable hφ (HitSubbasis.open_hit hG).measurableSet).symm
  have happrox := MassApproximation.approx μ
  constructor
  · intro K hK
    have hne : (p '' {U ∈ 𝒰 | K ⊆ interior U}).Nonempty := by
      obtain ⟨U, hU, hKU, _⟩ :=
        exists_subset_interior_and_closure_subset_of_isSeparatingClass hs hK isOpen_univ
          (Set.subset_univ K)
      exact ⟨p U, U, ⟨hU, hKU⟩, rfl⟩
    have hinf : sInf (p '' {U ∈ 𝒰 | K ⊆ interior U}) = hittingFunction φ P K := by
      refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt hne ?_ ?_
      · rintro x ⟨U, ⟨hU, hKU⟩, rfl⟩
        exact le_trans (hmono hKU) (hb U hU).1
      · intro w hw
        have hw' : μ.real (FellCloseds.hit K) < w := by rwa [← hcompact_eq K hK]
        obtain ⟨G, hG, hKG, hGlt⟩ := happrox.1 K hK w hw'
        obtain ⟨U, hU, hKU, hclUG⟩ :=
          exists_subset_interior_and_closure_subset_of_isSeparatingClass hs hK hG hKG
        refine ⟨p U, ⟨U, ⟨hU, hKU⟩, rfl⟩, ?_⟩
        exact lt_of_le_of_lt
          (le_trans (hb U hU).2 (le_trans (hmono hclUG) (le_of_eq (hopen_eq G hG)))) hGlt
    exact hinf.symm
  · intro G hG
    have hne : (p '' {U ∈ 𝒰 | closure U ⊆ G}).Nonempty := by
      refine ⟨p ∅, ∅, ⟨ClassRefinement.empty_mem hs, ?_⟩, rfl⟩
      rw [closure_empty]
      exact Set.empty_subset G
    have hsup : sSup (p '' {U ∈ 𝒰 | closure U ⊆ G}) = hittingFunction φ P G := by
      refine csSup_eq_of_forall_le_of_forall_lt_exists_gt hne ?_ ?_
      · rintro x ⟨U, ⟨hU, hclUG⟩, rfl⟩
        exact le_trans (hb U hU).2 (hmono hclUG)
      · intro w hw
        have hw' : w < μ.real (FellCloseds.hit G) := by rwa [← hopen_eq G hG]
        obtain ⟨K, hK, hKG, hKgt⟩ := happrox.2 G hG w hw'
        rw [← hcompact_eq K hK] at hKgt
        obtain ⟨U, hU, hKU, hclUG⟩ :=
          exists_subset_interior_and_closure_subset_of_isSeparatingClass hs hK hG hKG
        refine ⟨p U, ⟨U, ⟨hU, hclUG⟩, rfl⟩, ?_⟩
        exact lt_of_lt_of_le hKgt (le_trans (hmono hKU) (hb U hU).1)
    exact hsup.symm

end HitSandwich

/-- [kallenberg2021], Theorem 34.22 (i), second part: the hitting function `h` of a random closed
set is equal to its outer capacity on the compact sets and to its inner capacity on the open sets,
for every separating class `𝒰`. The sets of `𝒰` need not be Borel sets, and `𝒰` need not be closed
under unions. -/
theorem hittingFunction_eq_outerCapacity_and_eq_innerCapacity {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
    {𝒰 : Set (Set S)} (h𝒰 : IsSeparatingClass 𝒰) {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {φ : Ω → FellCloseds S} (hφ : AEMeasurable φ P) :
    (∀ K, IsCompact K → hittingFunction φ P K = outerCapacity 𝒰 (hittingFunction φ P) K) ∧
      ∀ G, IsOpen G → hittingFunction φ P G = innerCapacity 𝒰 (hittingFunction φ P) G := by
  have hmono : ∀ {A B : Set S}, A ⊆ B → hittingFunction φ P A ≤ hittingFunction φ P B := by
    intro A B hAB
    exact measureReal_mono (Set.preimage_mono (HitSubbasis.mono hAB)) (measure_ne_top P _)
  exact HitSandwich.recover hφ h𝒰 (fun U _ => ⟨hmono interior_subset, hmono subset_closure⟩)

end Kallenberg.Internal.RandomSets
