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
public import Kallenberg.Internal.RandomSets.FellMetric

import Mathlib.Basic.ENNReal.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Closure
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Separation.Hausdorff

/-! # Auxiliary results: Regular approximation of open hits and compact misses

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.HittingLaws`. -/

@[expose] public section

open TopologicalSpace MeasureTheory
open scoped ENNReal

namespace Kallenberg.Internal.RandomSets.MassApproximation

/-- A finite regular measure gives compact approximations from below to the real mass of any open
set. -/
private lemma exists_isCompact_lt_measureReal {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [Measure.Regular μ] [IsFiniteMeasure μ] {A : Set X} (hA : IsOpen A)
    {t : ℝ} (ht : t < μ.real A) :
    ∃ C : Set X, C ⊆ A ∧ IsCompact C ∧ t < μ.real C := by
  by_cases hneg : t < 0
  · exact ⟨∅, Set.empty_subset A, isCompact_empty, by simpa using hneg⟩
  · have ht0 : 0 ≤ t := le_of_not_gt hneg
    have hA_ne_top : μ A ≠ ∞ := measure_ne_top μ A
    have hlt : ENNReal.ofReal t < μ A :=
      (ENNReal.ofReal_lt_iff_lt_toReal ht0 hA_ne_top).mpr ht
    obtain ⟨C, hCA, hCcomp, hCmass⟩ := hA.exists_lt_isCompact hlt
    have hC_ne_top : μ C ≠ ∞ := measure_ne_top μ C
    exact ⟨C, hCA, hCcomp, (ENNReal.ofReal_lt_iff_lt_toReal ht0 hC_ne_top).mp hCmass⟩

/-- Regularity of the hitting measure `μ.real (FellCloseds.hit ·)`: masses of open hitting events
are approximated from below by compact hitting events, and masses of compact hitting events are
approximated from above by open hitting events. -/
theorem approx {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
    [T2Space S] (μ : Measure (FellCloseds S)) [IsFiniteMeasure μ] :
    (∀ K : Set S, IsCompact K → ∀ r : ℝ, μ.real (FellCloseds.hit K) < r →
      ∃ G : Set S, IsOpen G ∧ K ⊆ G ∧ μ.real (FellCloseds.hit G) < r) ∧
    ∀ G : Set S, IsOpen G → ∀ r : ℝ, r < μ.real (FellCloseds.hit G) →
      ∃ K : Set S, IsCompact K ∧ K ⊆ G ∧ r < μ.real (FellCloseds.hit K) := by
  obtain ⟨hcompactFell, hmetrizableFell⟩ := compactSpace_and_metrizableSpace_fellCloseds (S := S)
  have hcompact : CompactSpace (FellCloseds S) := hcompactFell
  have hmetrizable : MetrizableSpace (FellCloseds S) := hmetrizableFell
  have hregular : Measure.Regular μ := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  constructor
  · intro K hK r hr
    have hKclosed : IsClosed (FellCloseds.hit K) := HitSubbasis.closed_hit hK
    have hAopen : IsOpen (FellCloseds.hit K)ᶜ := hKclosed.isOpen_compl
    have hAmeas : μ.real (FellCloseds.hit K)ᶜ = μ.real Set.univ - μ.real (FellCloseds.hit K) :=
      measureReal_compl hKclosed.measurableSet
    have hmass : μ.real Set.univ - r < μ.real (FellCloseds.hit K)ᶜ := by
      rw [hAmeas]
      linarith
    obtain ⟨C, hCA, hCcompact, hCmass⟩ :=
      exists_isCompact_lt_measureReal hAopen hmass
    have hcover : C ⊆ ⋃ L : {L : Set S // IsCompact L ∧ K ⊆ interior L}, (FellCloseds.hit L)ᶜ := by
      intro F hFC
      have hFK : F ∉ FellCloseds.hit K := hCA hFC
      have hKF : K ⊆ (F : Set S)ᶜ := by
        intro x hxK hxF
        exact hFK ⟨x, hxF, hxK⟩
      obtain ⟨L, hLcompact, hKL, hLF⟩ :=
        exists_compact_between hK (show IsClosed (F : Set S) from TopologicalSpace.Closeds.isClosed F).isOpen_compl hKF
      refine Set.mem_iUnion.mpr ⟨⟨L, hLcompact, hKL⟩, ?_⟩
      change ¬ ((F : Set S) ∩ L).Nonempty
      rintro ⟨x, hxF, hxL⟩
      exact hLF hxL hxF
    have hdirected : Directed (· ⊆ ·) (fun L : {L : Set S // IsCompact L ∧ K ⊆ interior L} ↦
        (FellCloseds.hit (L : Set S))ᶜ) := by
      intro L₁ L₂
      let L : {L : Set S // IsCompact L ∧ K ⊆ interior L} :=
        ⟨(L₁ : Set S) ∩ (L₂ : Set S), L₁.2.1.inter_right L₂.2.1.isClosed, by
          rw [interior_inter]
          exact Set.subset_inter L₁.2.2 L₂.2.2⟩
      refine ⟨L, ?_, ?_⟩
      · intro F hF hFL
        exact hF (HitSubbasis.mono Set.inter_subset_left hFL)
      · intro F hF hFL
        exact hF (HitSubbasis.mono Set.inter_subset_right hFL)
    have hnonempty : Nonempty {L : Set S // IsCompact L ∧ K ⊆ interior L} := by
      obtain ⟨L, hLcompact, hKL, _⟩ := exists_compact_between hK isOpen_univ (Set.subset_univ K)
      exact ⟨⟨L, hLcompact, hKL⟩⟩
    have hopen : ∀ L : {L : Set S // IsCompact L ∧ K ⊆ interior L},
        IsOpen ((FellCloseds.hit (L : Set S))ᶜ) :=
      fun L ↦ (HitSubbasis.closed_hit L.2.1).isOpen_compl
    obtain ⟨L, hCL⟩ := hCcompact.elim_directed_cover _ hopen hcover hdirected
    refine ⟨interior (L : Set S), isOpen_interior, L.2.2, ?_⟩
    have hsub : C ⊆ (FellCloseds.hit (interior (L : Set S)))ᶜ := by
      intro F hFC hFhit
      exact hCL hFC (HitSubbasis.mono interior_subset hFhit)
    have hle : μ.real C ≤ μ.real (FellCloseds.hit (interior (L : Set S)))ᶜ :=
      measureReal_mono hsub (measure_ne_top μ _)
    have hopenhit : IsOpen (FellCloseds.hit (interior (L : Set S))) :=
      HitSubbasis.open_hit isOpen_interior
    have hcompl : μ.real (FellCloseds.hit (interior (L : Set S)))ᶜ =
        μ.real Set.univ - μ.real (FellCloseds.hit (interior (L : Set S))) :=
      measureReal_compl hopenhit.measurableSet
    linarith
  · intro G hG r hr
    have hGopen : IsOpen (FellCloseds.hit G) := HitSubbasis.open_hit hG
    obtain ⟨C, hCG, hCcompact, hCmass⟩ :=
      exists_isCompact_lt_measureReal hGopen hr
    have hcover : C ⊆ ⋃ L : {L : Set S // IsCompact L ∧ L ⊆ G},
        FellCloseds.hit (interior (L : Set S)) := by
      intro F hFC
      rcases hCG hFC with ⟨x, hxF, hxG⟩
      obtain ⟨L, hLcompact, hxL, hLG⟩ :=
        exists_compact_between (isCompact_singleton (x := x)) hG (Set.singleton_subset_iff.mpr hxG)
      refine Set.mem_iUnion.mpr ⟨⟨L, hLcompact, hLG⟩, ?_⟩
      exact ⟨x, hxF, hxL rfl⟩
    have hdirected : Directed (· ⊆ ·) (fun L : {L : Set S // IsCompact L ∧ L ⊆ G} ↦
        FellCloseds.hit (interior (L : Set S))) := by
      intro L₁ L₂
      let L : {L : Set S // IsCompact L ∧ L ⊆ G} :=
        ⟨(L₁ : Set S) ∪ (L₂ : Set S), L₁.2.1.union L₂.2.1, Set.union_subset L₁.2.2 L₂.2.2⟩
      refine ⟨L, ?_, ?_⟩
      · apply HitSubbasis.mono
        exact interior_mono Set.subset_union_left
      · apply HitSubbasis.mono
        exact interior_mono Set.subset_union_right
    have hnonempty : Nonempty {L : Set S // IsCompact L ∧ L ⊆ G} :=
      ⟨⟨∅, isCompact_empty, Set.empty_subset G⟩⟩
    have hopen : ∀ L : {L : Set S // IsCompact L ∧ L ⊆ G},
        IsOpen (FellCloseds.hit (interior (L : Set S))) :=
      fun _ ↦ HitSubbasis.open_hit isOpen_interior
    obtain ⟨L, hCL⟩ := hCcompact.elim_directed_cover _ hopen hcover hdirected
    refine ⟨L, L.2.1, L.2.2, ?_⟩
    have hsub : C ⊆ FellCloseds.hit (L : Set S) :=
      hCL.trans (HitSubbasis.mono interior_subset)
    exact lt_of_lt_of_le hCmass (measureReal_mono hsub (measure_ne_top μ _))

end Kallenberg.Internal.RandomSets.MassApproximation
