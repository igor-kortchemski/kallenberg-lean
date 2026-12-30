/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.LocalTime.PointHittingTimes
import all Kallenberg.Internal.LocalTime.PointHittingTimes -- private `hittingPos_le_hittingPos_of_subset`
import Mathlib.Topology.Closure

/-! # Auxiliary results: Regular traces and finite unions

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.LastExit`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

namespace RegularUnions

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]

/-- For any set `D`, the empty set is regular closed in `D`. -/
theorem empty_isRegularClosedIn (Q : Kernel E (ContinuousPath E)) (D : Set E) :
    IsRegularClosedIn Q D ∅ := by
  refine { exists_isClosed_inter_eq := ⟨∅, isClosed_empty, ?_⟩, ae_hittingPos_eq_zero := ?_ }
  · exact Set.empty_inter D
  · intro a ha
    have hmem : a ∈ frontier (∅ : Set E) := ha.1
    rw [frontier_empty] at hmem
    exact absurd hmem (Set.notMem_empty a)

/-- If `B` and `C` are regular closed in `D`, then so is `B ∪ C`. -/
theorem union_isRegularClosedIn (Q : Kernel E (ContinuousPath E)) {D B C : Set E}
    (hB : IsRegularClosedIn Q D B) (hC : IsRegularClosedIn Q D C) :
    IsRegularClosedIn Q D (B ∪ C) := by
  obtain ⟨⟨C₁, hC₁cl, hC₁D⟩, hBae⟩ := hB
  obtain ⟨⟨C₂, hC₂cl, hC₂D⟩, hCae⟩ := hC
  refine { exists_isClosed_inter_eq := ⟨C₁ ∪ C₂, hC₁cl.union hC₂cl, ?_⟩, ae_hittingPos_eq_zero := ?_ }
  · rw [Set.union_inter_distrib_right, hC₁D, hC₂D]
  · intro a ha
    have hfront : a ∈ frontier B ∪ frontier C := by
      have hsub := frontier_union_subset (s := B) (t := C) ha.1
      rcases hsub with h1 | h2
      · exact Or.inl h1.1
      · exact Or.inr h2.2
    rcases hfront with hBf | hCf
    · filter_upwards [hBae a ⟨hBf, ha.2⟩] with ω hω
      have hle : hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) (B ∪ C) ω ≤
          hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) B ω :=
        Kallenberg.Internal.LocalTime.hittingPos_le_hittingPos_of_subset Set.subset_union_left ω
      rw [hω] at hle
      exact le_antisymm hle zero_le
    · filter_upwards [hCae a ⟨hCf, ha.2⟩] with ω hω
      have hle : hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) (B ∪ C) ω ≤
          hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) C ω :=
        Kallenberg.Internal.LocalTime.hittingPos_le_hittingPos_of_subset Set.subset_union_right ω
      rw [hω] at hle
      exact le_antisymm hle zero_le

/-- A regular closed subset `B` of an open set `D` is contained in `D` and its complement in `D` is
open. -/
theorem subset_and_isOpen_diff_of_isRegularClosedIn (Q : Kernel E (ContinuousPath E)) {D B : Set E}
    (hD : IsOpen D) (hB : IsRegularClosedIn Q D B) : B ⊆ D ∧ IsOpen (D \ B) := by
  obtain ⟨C, hCcl, hCD⟩ := hB.exists_isClosed_inter_eq
  have hBD : B ⊆ D := by
    rw [← hCD]
    exact Set.inter_subset_right
  refine ⟨hBD, ?_⟩
  have hdiff : D \ B = D ∩ Cᶜ := by
    rw [← hCD]
    ext x
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  rw [hdiff]
  exact hD.inter hCcl.isOpen_compl

end RegularUnions

/-- Check of `IsRegularClosedIn`: the class contains `∅` and the open set `D` itself, whatever the
boundary of `D` is; it is closed under finite unions; and its elements are subsets `B` of `D` for
which `D \ B` is open. -/
theorem isRegularClosedIn_self_and_union {E : Type*} [TopologicalSpace E] [MeasurableSpace E] (Q : Kernel E (ContinuousPath E)) {D : Set E}
    (hD : IsOpen D) :
    IsRegularClosedIn Q D ∅ ∧ IsRegularClosedIn Q D D ∧
      (∀ B C, IsRegularClosedIn Q D B → IsRegularClosedIn Q D C → IsRegularClosedIn Q D (B ∪ C)) ∧
      ∀ B, IsRegularClosedIn Q D B → B ⊆ D ∧ IsOpen (D \ B) := by
  refine ⟨RegularUnions.empty_isRegularClosedIn Q D, ?_, ?_, ?_⟩
  · refine { exists_isClosed_inter_eq := ⟨Set.univ, isClosed_univ, ?_⟩, ae_hittingPos_eq_zero := ?_ }
    · exact Set.univ_inter D
    · intro a ha
      have hmem : a ∈ D ∩ frontier D := ⟨ha.2, ha.1⟩
      rw [hD.inter_frontier_eq] at hmem
      exact absurd hmem (Set.notMem_empty a)
  · exact fun B C hB hC => RegularUnions.union_isRegularClosedIn Q hB hC
  · exact fun B hB => RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hB

/-- Check of `regularCompacts`: its elements are the compact sets `K ⊆ D` whose boundary is regular
in the sense of `HasRegularBoundary Q Kᶜ`. So the regularity of `K` does not depend on `D`. -/
theorem mem_regularCompacts_iff {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] (Q : Kernel E (ContinuousPath E))
    {D K : Set E} : K ∈ regularCompacts Q D ↔ IsCompact K ∧ K ⊆ D ∧ HasRegularBoundary Q Kᶜ := by
  simp only [regularCompacts, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hKcomp, hKreg⟩
    have hKD : K ⊆ D := by
      obtain ⟨C, _, hCD⟩ := hKreg.exists_isClosed_inter_eq
      rw [← hCD]
      exact Set.inter_subset_right
    have hKcl : IsClosed K := hKcomp.isClosed
    refine ⟨hKcomp, hKD, ?_⟩
    intro a ha
    rw [frontier_compl] at ha
    refine ⟨by rw [frontier_compl]; exact ha, ?_⟩
    filter_upwards [hKreg.ae_hittingPos_eq_zero a ⟨ha, hKD (hKcl.frontier_subset ha)⟩] with ω hω
    simpa [domainExitTime] using hω
  · rintro ⟨hKcomp, hKD, hreg⟩
    have hKcl : IsClosed K := hKcomp.isClosed
    refine ⟨hKcomp, { exists_isClosed_inter_eq := ⟨K, hKcl, Set.inter_eq_left.mpr hKD⟩, ae_hittingPos_eq_zero := ?_ }⟩
    intro a ha
    have hreg' := hreg a (by rw [frontier_compl]; exact ha.1)
    filter_upwards [hreg'.2] with ω hω
    simpa [domainExitTime] using hω

/-- [kallenberg2021], before Corollary 34.16: the class of the compact subsets of `D` with regular
boundary contains `∅` and is closed under finite unions. So the notion of an alternating function
has a meaning on it. -/
theorem empty_mem_regularCompacts_and_union_mem {E : Type*} [TopologicalSpace E] [MeasurableSpace E] (Q : Kernel E (ContinuousPath E))
    (D : Set E) :
    ∅ ∈ regularCompacts Q D ∧ ∀ K ∈ regularCompacts Q D, ∀ L ∈ regularCompacts Q D, K ∪ L ∈ regularCompacts Q D := by
  simp only [regularCompacts, Set.mem_ofPred_eq]
  refine ⟨⟨isCompact_empty, RegularUnions.empty_isRegularClosedIn Q D⟩, ?_⟩
  rintro K ⟨hKcl, hKreg⟩ L ⟨hLcl, hLreg⟩
  exact ⟨hKcl.union hLcl, RegularUnions.union_isRegularClosedIn Q hKreg hLreg⟩

end Kallenberg.Internal.PotentialTheory
