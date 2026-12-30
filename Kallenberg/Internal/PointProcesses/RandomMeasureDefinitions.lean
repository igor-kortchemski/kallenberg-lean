/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.Internal.PointProcesses.PointMeasure

/-! # Auxiliary results: the definitions of Chapter 15

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.DefinitionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.PointProcesses

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [MeasurableSpace T]

/-- Check of `ENNReal.negLog`: on `[0, 1]` it is the inverse of `x ↦ e^{-x}` on `[0, ∞]`. -/
theorem negLog_expNeg_and_expNeg_negLog :
    (∀ x : ℝ≥0∞, ENNReal.negLog (ENNReal.expNeg x) = x) ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, ENNReal.expNeg (ENNReal.negLog y) = y := by
  constructor
  · intro x
    by_cases hx : x = ∞
    · subst hx
      simp [ENNReal.negLog, ENNReal.expNeg]
    · rw [ENNReal.expNeg, ite_eq_right hx]
      rw [ENNReal.negLog, ite_eq_right (not_le.mpr (Real.exp_pos _))]
      rw [Real.log_exp, neg_neg, ENNReal.ofReal_toReal hx]
  · intro y hy
    rcases eq_or_lt_of_le hy.1 with hy0 | hypos
    · rw [← hy0]
      simp [ENNReal.negLog, ENNReal.expNeg]
    · have hnonneg : 0 ≤ -Real.log y := by
        have hle : Real.log y ≤ 0 := Real.log_nonpos hy.1 hy.2
        linarith
      rw [ENNReal.negLog, ite_eq_right (not_le.mpr hypos)]
      rw [ENNReal.expNeg, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hnonneg]
      rw [neg_neg, Real.exp_log hypos]

/-- Check of `IsSimpleOver`: for a dissecting semiring `C`, the functions of the class are
measurable, with finitely many values and bounded support, and the class contains the indicators of
the sets of `C`. -/
theorem isSimpleOver_spec [Bornology S] {C : Set (Set S)} (hC : IsDissectingSemiring C) :
    (∀ f : S → ℝ≥0, IsSimpleOver C f →
      Measurable f ∧ (Set.range f).Finite ∧ Bornology.IsBounded (Function.support f)) ∧
      ∀ B ∈ C, IsSimpleOver C (B.indicator fun _ ↦ 1) := by
  classical
  constructor
  · rintro f ⟨F, c, hFC, rfl⟩
    have hFmeas : ∀ B ∈ F, MeasurableSet B := fun B hB => (hC.measurableAndBounded B (hFC hB)).1
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.measurable_sum F fun B hB =>
        (measurable_const : Measurable fun _ : S ↦ c B).indicator (hFmeas B hB)
    · have hsub : Set.range (fun s : S ↦ ∑ B ∈ F, B.indicator (fun _ ↦ c B) s) ⊆
          (↑(F.powerset.image fun G ↦ ∑ B ∈ G, c B) : Set ℝ≥0) := by
        rintro _ ⟨s, rfl⟩
        refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨F.filter (fun B ↦ s ∈ B),
          Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩)
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro B _
        by_cases h : s ∈ B <;> simp [Set.indicator, h]
      exact (Finset.finite_toSet _).subset hsub
    · have hsupp : Function.support (fun s : S ↦ ∑ B ∈ F, B.indicator (fun _ ↦ c B) s) ⊆
          ⋃₀ (↑F : Set (Set S)) := by
        intro s hs
        by_contra hmem
        have hnot : ∀ B ∈ F, s ∉ B := fun B hB hsB =>
          hmem (Set.mem_sUnion.mpr ⟨B, Finset.mem_coe.mpr hB, hsB⟩)
        exact hs (by
          apply Finset.sum_eq_zero
          intro B hB
          simp [Set.indicator, hnot B hB])
      have hbUnion : Bornology.IsBounded (⋃₀ (↑F : Set (Set S))) := by
        rw [Bornology.isBounded_sUnion F.finite_toSet]
        intro B hB
        exact (hC.measurableAndBounded B (hFC hB)).2
      exact hbUnion.subset hsupp
  · intro B hB
    refine ⟨{B}, fun _ ↦ 1, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_singleton] at hx
      subst hx
      exact hB
    · ext s
      simp only [Finset.sum_singleton]

set_option linter.unusedSectionVars false in
/-- Check of `IsRandomMeasure`: a random measure is, up to a null set, a random element of the space
`BoundedlyFiniteMeasure S`. -/
theorem isRandomMeasure_iff_exists_ae_eq_boundedlyFiniteMeasure [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} :
    IsRandomMeasure ξ P ↔ Measurable ξ ∧ ∃ ξ' : Ω → BoundedlyFiniteMeasure S, Measurable ξ' ∧ ∀ᵐ ω ∂P, ξ ω = (ξ' ω).1 := by
  classical
  constructor
  · intro h
    let ξ' : Ω → BoundedlyFiniteMeasure S := fun ω =>
      if hω : (ξ ω).IsBoundedlyFinite then ⟨ξ ω, hω⟩ else ⟨0, by infer_instance⟩
    have hξ'meas : Measurable ξ' := by
      rw [BoundedlyFiniteMeasure.measurable_iff]
      intro B hB _
      have hpre : MeasurableSet {ω : Ω | (ξ ω).IsBoundedlyFinite} :=
        h.measurable BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite
      have hfun : (fun ω : Ω ↦ (ξ' ω).1 B) =
          fun ω : Ω ↦ if hω : (ξ ω).IsBoundedlyFinite then ξ ω B else 0 := by
        funext ω
        by_cases hω : (ξ ω).IsBoundedlyFinite <;> simp [ξ', hω]
      rw [hfun]
      exact Measurable.ite hpre ((Measure.measurable_coe hB).comp h.measurable) measurable_const
    refine ⟨h.measurable, ξ', hξ'meas, ?_⟩
    filter_upwards [h.ae_isBoundedlyFinite] with ω hω
    simp [ξ', hω]
  · rintro ⟨hmeas, ξ', hξ'meas, hae⟩
    exact { measurable := hmeas
            ae_isBoundedlyFinite := by
              filter_upwards [hae] with ω hω
              rw [hω]
              exact (ξ' ω).2 }

set_option linter.unusedSectionVars false in
/-- Check of `IsPointProcess`: integer values on bounded sets are enough, since they are finite. -/
theorem isPointProcess_iff [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} :
    IsPointProcess ξ P ↔ Measurable ξ ∧ ∀ᵐ ω ∂P, (ξ ω).IsPointMeasure := by
  constructor
  · intro h
    exact ⟨h.measurable, h.ae_isPointMeasure⟩
  · rintro ⟨hmeas, hae⟩
    exact { measurable := hmeas
            ae_isBoundedlyFinite := by
              filter_upwards [hae] with ω hω
              exact isBoundedlyFinite_of_isPointMeasure hω
            ae_isPointMeasure := hae }

/-- Check of `randomizationKernel`: its value at `s` is the product measure `δ_s ⊗ ρ_s`. -/
theorem randomizationKernel_apply (ρ : Kernel S T) [IsMarkovKernel ρ] (s : S) :
    randomizationKernel ρ s = (Measure.dirac s).prod (ρ s) := by
  unfold randomizationKernel
  rw [Kernel.prod_apply, Kernel.id_apply]

end Kallenberg.Internal.PointProcesses
