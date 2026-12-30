/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.VagueConvergence.MeasureVersion

/-! # Sums of Dirac masses and deletion of finitely many points

General lemmas on a countable sum of Dirac masses `∑ i, δ_{σ i}` that is finite on bounded sets, and
on the two parts that a finite set `J` of indices gives: the removed points `σ i`, with `i ∈ J`, and
the remaining points `σ i`, with `i ∉ J`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Kallenberg.Internal.PalmMeasures

variable {S : Type*} [MeasurableSpace S] {ι : Type*}

/-- A finite sum of Dirac masses does not charge a measurable set iff none of the points is in this
set. -/
theorem finsetSum_dirac_eq_zero_iff (σ : ι → S) (J : Finset ι) {A : Set S} (hA : MeasurableSet A) :
    (∑ i ∈ J, Measure.dirac (σ i)) A = 0 ↔ ∀ i ∈ J, σ i ∉ A := by
  simp [Measure.finsetSum_apply, Measure.dirac_apply' _ hA, Finset.sum_eq_zero_iff]

/-- A sum of Dirac masses does not charge a measurable set iff none of the points is in this set. -/
theorem sum_dirac_eq_zero_iff (σ : ι → S) {A : Set S} (hA : MeasurableSet A) :
    (Measure.sum fun i ↦ Measure.dirac (σ i)) A = 0 ↔ ∀ i, σ i ∉ A := by
  simp [Measure.sum_apply _ hA, Measure.dirac_apply' _ hA, ENNReal.tsum_eq_zero]

/-- The Dirac masses with indices in a finite set `J`, and the other ones, add up to the whole sum.
-/
theorem finsetSum_dirac_add_sum_dirac (σ : ι → S) (J : Finset ι) :
    (∑ i ∈ J, Measure.dirac (σ i)) + (Measure.sum fun i : {i // i ∉ J} ↦ Measure.dirac (σ i)) = Measure.sum fun i ↦ Measure.dirac (σ i) := by
  classical
  rw [← Measure.sum_coe_finset]
  exact Measure.sum_add_sum_compl (J : Set ι) fun i ↦ Measure.dirac (σ i)

variable [Bornology S]

/-- A finite sum of Dirac masses is boundedly finite. -/
theorem isBoundedlyFinite_finsetSum_dirac (σ : ι → S) (J : Finset ι) : (∑ i ∈ J, Measure.dirac (σ i)).IsBoundedlyFinite := by
  refine ⟨fun B _ ↦ ?_⟩
  rw [Measure.finsetSum_apply]
  exact ENNReal.sum_lt_top.2 fun i _ ↦ measure_lt_top _ _

/-- The version in `𝓜_S` of a finite sum of Dirac masses is this sum. -/
theorem coe_boundedlyFiniteVersion_finsetSum_dirac (σ : ι → S) (J : Finset ι) :
    ((∑ i ∈ J, Measure.dirac (σ i)).boundedlyFiniteVersion : Measure S) = ∑ i ∈ J, Measure.dirac (σ i) :=
  Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite (isBoundedlyFinite_finsetSum_dirac σ J)

/-- If a sum of Dirac masses is boundedly finite, the sum over the indices outside a finite set is
boundedly finite. -/
theorem isBoundedlyFinite_sum_dirac_notMem {σ : ι → S} (hσ : (Measure.sum fun i ↦ Measure.dirac (σ i)).IsBoundedlyFinite) (J : Finset ι) :
    (Measure.sum fun i : {i // i ∉ J} ↦ Measure.dirac (σ i)).IsBoundedlyFinite :=
  ⟨fun B hB ↦ ((Measure.le_add_left le_rfl).trans_eq (finsetSum_dirac_add_sum_dirac σ J) B).trans_lt (hσ.measure_lt_top_of_isBounded hB)⟩

/-- If a sum of Dirac masses is boundedly finite, the version in `𝓜_S` of the sum over the indices
outside a finite set is this sum. -/
theorem coe_boundedlyFiniteVersion_sum_dirac_notMem {σ : ι → S} (hσ : (Measure.sum fun i ↦ Measure.dirac (σ i)).IsBoundedlyFinite)
    (J : Finset ι) : ((Measure.sum fun i : {i // i ∉ J} ↦ Measure.dirac (σ i)).boundedlyFiniteVersion : Measure S) =
      Measure.sum fun i : {i // i ∉ J} ↦ Measure.dirac (σ i) :=
  Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite (isBoundedlyFinite_sum_dirac_notMem hσ J)

variable [Countable ι]

/-- Only finitely many points of a boundedly finite sum of Dirac masses are in a bounded measurable
set. -/
theorem finite_setOf_mem_of_isBoundedlyFinite {σ : ι → S} (hσ : (Measure.sum fun i ↦ Measure.dirac (σ i)).IsBoundedlyFinite) {B : Set S}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) : {i | σ i ∈ B}.Finite := by
  rw [← Set.encard_lt_top_iff, ← ENat.toENNReal_lt_top, ← Internal.PointProcesses.sum_dirac_apply_eq_encard σ hB]
  exact hσ.measure_lt_top_of_isBounded hBb

/-- If a sum of Dirac masses is a simple point measure, the points are distinct. -/
theorem injective_of_isSimplePointMeasure_sum_dirac [MeasurableSingletonClass S] {σ : ι → S}
    (hσ : (Measure.sum fun i ↦ Measure.dirac (σ i)).IsSimplePointMeasure) : Function.Injective σ := by
  intro i j hij
  have hle : (Measure.sum fun k ↦ Measure.dirac (σ k)) {σ i} ≤ 1 := by
    rcases hσ.2 (σ i) with h | h <;> simp [h]
  rw [Internal.PointProcesses.sum_dirac_apply_eq_encard σ (measurableSet_singleton _), ← ENat.toENNReal_one, ENat.toENNReal_le,
    Set.encard_le_one_iff] at hle
  exact hle i j rfl hij.symm

end Kallenberg.Internal.PalmMeasures
