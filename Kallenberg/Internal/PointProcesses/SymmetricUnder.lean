/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.Atomless
public import Kallenberg.Internal.PointProcesses.Laws
public import Kallenberg.Internal.PointProcesses.MarkingFiltrationChecks
public import Kallenberg.Internal.PointProcesses.SimpleDiffuseUniqueness

/-! # Symmetry of a random measure from its values on bounded sets

Let `μ` be an atomless measure and `ξ` a random measure such that the law of `ξ B` depends only on
`μ B`, for bounded measurable sets `B`. If `ξ` is a simple point process or is atomless, then its
law is invariant under the maps that preserve `μ`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
  {ξ : Ω → Measure S} {μ : Measure S}

/-- If the law of `ξ B` depends only on `μ B`, for bounded measurable sets `B`, then `ξ N = 0`
almost surely for every measurable set `N` with `μ N = 0`. -/
lemma ae_apply_eq_zero_of_identDistrib_of_isBounded
    (h : ∀ B B', MeasurableSet B → Bornology.IsBounded B → MeasurableSet B' →
      Bornology.IsBounded B' → μ B = μ B' →
      IdentDistrib (fun ω ↦ ξ ω B) (fun ω ↦ ξ ω B') P P)
    {N : Set S} (hN : MeasurableSet N) (hN0 : μ N = 0) :
    ∀ᵐ ω ∂P, ξ ω N = 0 := by
  have hseq (n : ℕ) : ∀ᵐ ω ∂P, ξ ω (N ∩ LocalizedSpace.seq S n) = 0 := by
    have hId := h (N ∩ LocalizedSpace.seq S n) ∅ (hN.inter (LocalizedSpace.measurableSet_seq n))
      ((LocalizedSpace.isBounded_seq n).subset Set.inter_subset_right) .empty Bornology.isBounded_empty
      (by rw [measure_empty]; exact measure_mono_null Set.inter_subset_left hN0)
    exact hId.symm.ae_snd (p := (· = 0)) (measurableSet_singleton 0) (.of_forall fun ω ↦ measure_empty)
  filter_upwards [ae_all_iff.2 hseq] with ω hω
  rw [← Set.inter_univ N, ← LocalizedSpace.iUnion_seq (S := S), Set.inter_iUnion]
  exact measure_iUnion_null hω

variable [IsProbabilityMeasure P] [StandardBorelSpace S] [μ.IsBoundedlyFinite] [NullSingletonClass μ]

/-- Let `μ` be atomless and `f` preserve `μ`. If the law of `ξ B` depends only on `μ B`, for bounded
measurable sets `B`, then `ξ (f ⁻¹' U)` and `ξ U` have the same law for every bounded measurable set
`U`. -/
lemma identDistrib_preimage_of_measurePreserving (hξ : IsRandomMeasure ξ P)
    (h : ∀ B B', MeasurableSet B → Bornology.IsBounded B → MeasurableSet B' →
      Bornology.IsBounded B' → μ B = μ B' →
      IdentDistrib (fun ω ↦ ξ ω B) (fun ω ↦ ξ ω B') P P)
    {f : S → S} (hf : MeasurePreserving f μ μ) {U : Set S} (hU : MeasurableSet U)
    (hUb : Bornology.IsBounded U) :
    IdentDistrib (fun ω ↦ ξ ω (f ⁻¹' U)) (fun ω ↦ ξ ω U) P P := by
  have hμV : μ (f ⁻¹' U) = μ U := hf.measure_preimage hU.nullMeasurableSet
  have hUfin : μ U < ∞ := Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded hUb
  let C : ℕ → Set S := fun n ↦ f ⁻¹' U ∩ LocalizedSpace.seq S n
  have hCm (n : ℕ) : MeasurableSet (C n) := (hf.measurable hU).inter (LocalizedSpace.measurableSet_seq n)
  have hCmono : Monotone C := fun a b hab ↦ Set.inter_subset_inter_right _ (LocalizedSpace.monotone_seq hab)
  have hCU : ⋃ n, C n = f ⁻¹' U := by rw [← Set.inter_iUnion, LocalizedSpace.iUnion_seq, Set.inter_univ]
  obtain ⟨B, hB, hBmono⟩ := exists_nested_measurable_subset_measure_eq hU hUfin hCmono
    fun n ↦ (measure_mono Set.inter_subset_left).trans_eq hμV
  have hlim := identDistrib_iSup_of_identDistrib (X := fun n ω ↦ ξ ω (C n)) (Y := fun n ω ↦ ξ ω (B n))
    (fun n ↦ (Measure.measurable_coe (hCm n)).comp hξ.measurable)
    (fun n ↦ (Measure.measurable_coe (hB n).1).comp hξ.measurable)
    (fun ω _ _ hab ↦ measure_mono (hCmono hab)) (fun ω _ _ hab ↦ measure_mono (hBmono hab))
    fun n ↦ h (C n) (B n) (hCm n) ((LocalizedSpace.isBounded_seq n).subset Set.inter_subset_right) (hB n).1
      (hUb.subset (hB n).2.1) (hB n).2.2.symm
  simp_rw [← hCmono.measure_iUnion, ← hBmono.measure_iUnion, hCU] at hlim
  have hBU : ⋃ n, B n ⊆ U := Set.iUnion_subset fun n ↦ (hB n).2.1
  have hBm : MeasurableSet (⋃ n, B n) := .iUnion fun n ↦ (hB n).1
  have hμB : μ (⋃ n, B n) = μ U := by
    rw [hBmono.measure_iUnion, iSup_congr fun n ↦ (hB n).2.2, ← hCmono.measure_iUnion, hCU, hμV]
  have hN : μ (U \ ⋃ n, B n) = 0 := by
    rw [measure_sdiff hBU hBm.nullMeasurableSet (hμB ▸ hUfin.ne), hμB, tsub_self]
  refine hlim.trans (.of_ae_eq ((Measure.measurable_coe hBm).comp hξ.measurable).aemeasurable ?_)
  filter_upwards [ae_apply_eq_zero_of_identDistrib_of_isBounded h (hU.diff hBm) hN] with ω hω
  exact measure_eq_measure_of_null_sdiff hBU hω

/-- Let `μ` be atomless and `ξ` be a simple point process or an atomless random measure. If the law
of `ξ B` depends only on `μ B`, for bounded measurable sets `B`, then `ξ` is symmetric under `μ`. -/
lemma isSymmetricUnder_of_identDistrib_of_isBounded (hξ : IsRandomMeasure ξ P)
    (hsd : (∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) ∨ ∀ᵐ ω ∂P, NullSingletonClass (ξ ω))
    (h : ∀ B B', MeasurableSet B → Bornology.IsBounded B → MeasurableSet B' →
      Bornology.IsBounded B' → μ B = μ B' →
      IdentDistrib (fun ω ↦ ξ ω B) (fun ω ↦ ξ ω B') P P) :
    IsSymmetricUnder ξ μ P := by
  intro f hf
  have hId (U : Set S) (hU : MeasurableSet U) (hUb : Bornology.IsBounded U) :
      IdentDistrib (fun ω ↦ (ξ ω).map f U) (fun ω ↦ ξ ω U) P P := by
    simp_rw [Measure.map_apply hf.measurable hU]
    exact identDistrib_preimage_of_measurePreserving hξ h hf hU hUb
  have hη : IsRandomMeasure (fun ω ↦ (ξ ω).map f) P := by
    refine ⟨(Measure.measurable_map f hf.measurable).comp hξ.measurable, ?_⟩
    have hseq (n : ℕ) : ∀ᵐ ω ∂P, (ξ ω).map f (LocalizedSpace.seq S n) ∈ Set.Iio ∞ :=
      (hId _ (LocalizedSpace.measurableSet_seq n) (LocalizedSpace.isBounded_seq n)).symm.ae_snd measurableSet_Iio
        (hξ.ae_isBoundedlyFinite.mono fun ω hω ↦ hω.measure_lt_top_of_isBounded (LocalizedSpace.isBounded_seq n))
    filter_upwards [ae_all_iff.2 hseq] with ω hω
    rw [Measure.isBoundedlyFinite_iff_seq]
    exact hω
  exact ((identDistrib_iff_identDistrib_apply (isDissectingRing_isBounded_and_supClosure (S := S)).1 hξ hsd hη).2
    fun U hU ↦ (hId U hU.1 hU.2).symm).symm

end Kallenberg.Internal.PointProcesses
