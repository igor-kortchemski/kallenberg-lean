/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.MotionLaws
public import Kallenberg.Internal.ParticleSystems.SingleArrival
import Kallenberg.Internal.Measure.TotalVariation
import Kallenberg.Internal.InfinitelyDivisible.LevyIto
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.Internal.PointProcesses.PointMeasure
import Kallenberg.Internal.VagueConvergence.PoissonTotalVariation

/-! # Auxiliary results: Countable Poisson approximation

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.InvariantScattering`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Kallenberg.Internal.ParticleSystems.TransformVariation

/-- A sum of measures is the sum over a finite set of indices plus the sum over the other indices.
-/
private lemma sum_eq_finset_add {E ι : Type*} [MeasurableSpace E] (β : ι → Measure E) (s : Finset ι) :
    Measure.sum β = ∑ i ∈ s, β i + Measure.sum fun i : {i // i ∉ s} ↦ β i := by
  rw [← Measure.sum_coe_finset s β]
  exact (Measure.sum_add_sum_compl (s : Set ι) β).symm

/-- The Poisson law of a finite partial sum of intensities is close to the Poisson law of the full
sum: the error is at most twice the missing mass. -/
private lemma poissonKernel_partial_le {E ι : Type*} [MeasurableSpace E] [Bornology E] [LocalizedSpace E]
    (β : ι → Measure E) [IsFiniteMeasure (Measure.sum β)] (s : Finset ι)
    {A : Set (Measure E)} (ha : MeasurableSet A) :
    poissonKernel E (∑ i ∈ s, β i) A ≤
      poissonKernel E (Measure.sum β) A + 2 * ∑' i : {i // i ∉ s}, β i Set.univ := by
  have hsplit := sum_eq_finset_add β s
  have hle : ∑ i ∈ s, β i ≤ Measure.sum β := by
    rw [hsplit]
    exact Measure.le_add_right le_rfl
  have hfin : IsFiniteMeasure (∑ i ∈ s, β i) := isFiniteMeasure_of_le _ hle
  have hK : IsMarkovKernel (poissonKernel E) := (Kallenberg.isPoissonKernel_poissonKernel (S := E)).1.isMarkovKernel
  have hdef : etvDist (∑ i ∈ s, β i) (Measure.sum β) ≤ ∑' i : {i // i ∉ s}, β i Set.univ := by
    rw [etvDist_of_le hle, tsub_le_iff_left, ← Measure.sum_apply _ MeasurableSet.univ, ← Measure.add_apply, ← hsplit]
  calc poissonKernel E (∑ i ∈ s, β i) A
      ≤ poissonKernel E (Measure.sum β) A +
          etvDist (poissonKernel E (∑ i ∈ s, β i)) (poissonKernel E (Measure.sum β)) :=
        Kallenberg.Internal.Measure.apply_le_add_etvDist ha
    _ ≤ poissonKernel E (Measure.sum β) A + 2 * ∑' i : {i // i ∉ s}, β i Set.univ := by
        gcongr
        exact (Kallenberg.Internal.VagueConvergence.etvDist_poissonKernel_le _ _).trans (by gcongr)

/-- The restriction of a countable sum of Dirac masses differs from a finite partial sum only if one
of the other points is in the set. -/
private lemma restrict_sum_dirac_eq {E ι : Type*} [MeasurableSpace E] (t : ι → E) {B : Set E} (hb : MeasurableSet B)
    (s : Finset ι) (h : ∀ i ∉ s, t i ∉ B) :
    (Measure.sum fun i ↦ Measure.dirac (t i)).restrict B = ∑ i ∈ s, (Measure.dirac (t i)).restrict B := by
  classical
  rw [Measure.restrict_sum _ hb, sum_eq_finset_add _ s]
  have h0 : (fun i : {i // i ∉ s} ↦ (Measure.dirac (t i)).restrict B) = fun _ ↦ 0 := by
    funext i
    rw [restrict_dirac' hb, ite_eq_right (h i i.2)]
  rw [h0, Measure.sum_zero, add_zero]

variable {d : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin d)

/-- Poisson approximation of a transform of a point measure `μ`, for a probability kernel `κ`, on a
set `B` of finite mean number of arrivals: the probability of an event for the transform on `B` is
at most its probability for the Poisson process with the same intensity, plus the largest arrival
probability times the mean number of arrivals. -/
theorem bound {κ : Kernel D D} [IsMarkovKernel κ] {μ : Measure D}
    (hf : μ.IsBoundedlyFinite) (hp : μ.IsPointMeasure)
    {B : Set D} (hb : MeasurableSet B) (ht : μ.bind κ B < ∞)
    {A : Set (Measure D)} (ha : MeasurableSet A) :
    transformKernel κ μ ((fun m : Measure D ↦ m.restrict B) ⁻¹' A) ≤
      poissonKernel D ((μ.bind κ).restrict B) A + (⨆ x, κ x B) * μ.bind κ B := by
  classical
  obtain ⟨ι, hι, x, rfl⟩ := Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hf hp
  have hbind : (Measure.sum fun i ↦ Measure.dirac (x i)).bind κ = Measure.sum fun i ↦ κ (x i) := by
    rw [Measure.bind_sum _ _ κ.measurable.aemeasurable]
    simp_rw [Measure.dirac_bind κ.measurable]
  have htotal : (Measure.sum fun i ↦ Measure.dirac (x i)).bind κ B = ∑' i, κ (x i) B := by
    rw [hbind, Measure.sum_apply _ hb]
  have hrestrict : ((Measure.sum fun i ↦ Measure.dirac (x i)).bind κ).restrict B =
      Measure.sum fun i ↦ (κ (x i)).restrict B := by
    rw [hbind, Measure.restrict_sum _ hb]
  have hfin : IsFiniteMeasure (Measure.sum fun i ↦ (κ (x i)).restrict B) := by
    rw [← hrestrict]
    exact ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hres := Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hb
  have hsum := Kallenberg.Internal.PointProcesses.measurable_sum_dirac (T := D) (ι := ι)
  rw [(Kallenberg.isTransformKernel_transformKernel κ).1.apply_sum_dirac ι x hf, transformLaw,
    Measure.map_apply hsum (hres ha), hrestrict, htotal]
  rw [htotal] at ht
  let P : Measure (ι → D) := Measure.infinitePi fun i ↦ κ (x i)
  have hlaw : ∀ i, P.map (fun t ↦ t i) = κ (x i) := fun i ↦ Measure.infinitePi_map_eval _ i
  have hind : iIndepFun (fun i (t : ι → D) ↦ t i) P :=
    iIndepFun_infinitePi (P := fun i ↦ κ (x i)) (X := fun _ y ↦ y) fun _ ↦ measurable_id
  -- the bound for a finite set of indices, with the missing mass as an error
  have hpartial : ∀ s : Finset ι,
      P ((fun t : ι → D ↦ Measure.sum fun i ↦ Measure.dirac (t i)) ⁻¹' ((fun m ↦ m.restrict B) ⁻¹' A)) ≤
        (poissonKernel D (Measure.sum fun i ↦ (κ (x i)).restrict B) A + (⨆ y, κ y B) * ∑' i, κ (x i) B) +
          3 * ∑' i : {i // i ∉ s}, κ (x i) B := by
    intro s
    have hsub : (fun t : ι → D ↦ Measure.sum fun i ↦ Measure.dirac (t i)) ⁻¹' ((fun m ↦ m.restrict B) ⁻¹' A) ⊆
        {t | (∑ i ∈ s, (Measure.dirac (t i)).restrict B) ∈ A} ∪ ⋃ i : {i // i ∉ s}, (fun t ↦ t i) ⁻¹' B := by
      intro t hA
      by_cases h : ∀ i ∉ s, t i ∉ B
      · left
        change (∑ i ∈ s, (Measure.dirac (t i)).restrict B) ∈ A
        rw [← restrict_sum_dirac_eq t hb s h]
        exact hA
      · right
        push Not at h
        obtain ⟨i, hi, hiB⟩ := h
        exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, hiB⟩
    have hmiss : P (⋃ i : {i // i ∉ s}, (fun t ↦ t i) ⁻¹' B) ≤ ∑' i : {i // i ∉ s}, κ (x i) B := by
      refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i ↦ le_of_eq ?_)
      rw [← hlaw i]
      exact (Measure.map_apply (measurable_pi_apply (i : ι)) hb).symm
    have hfinite := SingleArrival.finite (P := P) (fun i ↦ measurable_pi_apply i) hind hb s ha
    simp_rw [hlaw] at hfinite
    have hpois := poissonKernel_partial_le (fun i ↦ (κ (x i)).restrict B) s ha
    simp_rw [Measure.restrict_apply_univ] at hpois
    have hsq : ∑ i ∈ s, (κ (x i) B) ^ 2 ≤ (⨆ y, κ y B) * ∑' i, κ (x i) B := by
      calc ∑ i ∈ s, (κ (x i) B) ^ 2 ≤ ∑ i ∈ s, (⨆ y, κ y B) * κ (x i) B := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [pow_two]
            gcongr
            exact le_iSup (fun y ↦ κ y B) (x i)
        _ = (⨆ y, κ y B) * ∑ i ∈ s, κ (x i) B := (Finset.mul_sum _ _ _).symm
        _ ≤ (⨆ y, κ y B) * ∑' i, κ (x i) B := by
            gcongr
            exact ENNReal.sum_le_tsum s
    calc _ ≤ _ := (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ _ := add_le_add (hfinite.trans (add_le_add hpois hsq)) hmiss
      _ = _ := by ring
  have hlim : Tendsto (fun s : Finset ι ↦
      (poissonKernel D (Measure.sum fun i ↦ (κ (x i)).restrict B) A + (⨆ y, κ y B) * ∑' i, κ (x i) B) +
        3 * ∑' i : {i // i ∉ s}, κ (x i) B) atTop
      (𝓝 (poissonKernel D (Measure.sum fun i ↦ (κ (x i)).restrict B) A + (⨆ y, κ y B) * ∑' i, κ (x i) B)) := by
    have h := (ENNReal.Tendsto.const_mul (a := 3) (ENNReal.tendsto_tsum_compl_atTop_zero ht.ne)
      (Or.inr (by simp))).const_add
        (poissonKernel D (Measure.sum fun i ↦ (κ (x i)).restrict B) A + (⨆ y, κ y B) * ∑' i, κ (x i) B)
    rwa [mul_zero, add_zero] at h
  exact ge_of_tendsto' hlim hpartial

end Kallenberg.Internal.ParticleSystems.TransformVariation
