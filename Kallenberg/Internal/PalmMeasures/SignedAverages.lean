/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Auxiliary results: Ratio formulas including defective denominators

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmAverages`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-- For a bounded measurable real function and an arbitrary measure, the average is the difference
of the Lebesgue integrals of its positive and negative parts, divided by the total mass. No
finiteness or positivity assumption on the total mass is needed. -/
theorem SignedAverages.ratio {S : Type*} [MeasurableSpace S] (ν : Measure S) {g : S → ℝ}
    (hg : Measurable g) {C : ℝ} (hb : ∀ x, |g x| ≤ C) :
    (⨍ x, g x ∂ν) =
      ((∫⁻ x, ENNReal.ofReal (g x) ∂ν).toReal -
        (∫⁻ x, ENNReal.ofReal (-g x) ∂ν).toReal) / (ν Set.univ).toReal := by
  by_cases hν : ν Set.univ = ⊤
  · rw [average_eq, measureReal_def, hν, ENNReal.toReal_top, inv_zero, zero_smul,
      div_eq_mul_inv, inv_zero, mul_zero]
  · have : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hν⟩
    have hint : Integrable g ν :=
      Integrable.of_bound hg.aestronglyMeasurable C (by
        filter_upwards with x
        simpa only [Real.norm_eq_abs] using hb x)
    rw [average_eq, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
      measureReal_def, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- For a bounded measurable real function and a measurable nonnegative weight, the average with
respect to the measure with that density is the difference of the weighted integrals of the
positive and negative parts of the function, divided by the total weighted mass. No finiteness or
positivity assumption on the total mass is needed. -/
theorem SignedAverages.weighted {S : Type*} [MeasurableSpace S] (ν : Measure S) {g : S → ℝ}
    (hg : Measurable g) {C : ℝ} (hb : ∀ x, |g x| ≤ C) {p : S → ℝ≥0} (hp : Measurable p) :
    (⨍ x, g x ∂ν.withDensity fun x ↦ (p x : ℝ≥0∞)) =
      ((∫⁻ x, p x ∂ν.withDensity fun x ↦ ENNReal.ofReal (g x)).toReal -
        (∫⁻ x, p x ∂ν.withDensity fun x ↦ ENNReal.ofReal (-g x)).toReal) /
        (∫⁻ x, p x ∂ν).toReal := by
  have hp' : Measurable (fun x ↦ (p x : ℝ≥0∞)) := hp.coe_nnreal_ennreal
  have hgp : Measurable (fun x ↦ ENNReal.ofReal (g x)) := hg.ennreal_ofReal
  have hgn : Measurable (fun x ↦ ENNReal.ofReal (-g x)) := hg.neg.ennreal_ofReal
  rw [SignedAverages.ratio (ν.withDensity fun x ↦ (p x : ℝ≥0∞)) hg hb]
  have hpos : ∫⁻ x, ENNReal.ofReal (g x) ∂ν.withDensity (fun x ↦ (p x : ℝ≥0∞)) =
      ∫⁻ x, p x ∂ν.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
    calc
      ∫⁻ x, ENNReal.ofReal (g x) ∂ν.withDensity (fun x ↦ (p x : ℝ≥0∞))
          = ∫⁻ x, (p x : ℝ≥0∞) * ENNReal.ofReal (g x) ∂ν :=
            lintegral_withDensity_eq_lintegral_mul ν hp' hgp
      _ = ∫⁻ x, ENNReal.ofReal (g x) * (p x : ℝ≥0∞) ∂ν :=
            lintegral_congr fun x ↦ mul_comm _ _
      _ = ∫⁻ x, p x ∂ν.withDensity (fun x ↦ ENNReal.ofReal (g x)) :=
            (lintegral_withDensity_eq_lintegral_mul ν hgp hp').symm
  have hneg : ∫⁻ x, ENNReal.ofReal (-g x) ∂ν.withDensity (fun x ↦ (p x : ℝ≥0∞)) =
      ∫⁻ x, p x ∂ν.withDensity (fun x ↦ ENNReal.ofReal (-g x)) := by
    calc
      ∫⁻ x, ENNReal.ofReal (-g x) ∂ν.withDensity (fun x ↦ (p x : ℝ≥0∞))
          = ∫⁻ x, (p x : ℝ≥0∞) * ENNReal.ofReal (-g x) ∂ν :=
            lintegral_withDensity_eq_lintegral_mul ν hp' hgn
      _ = ∫⁻ x, ENNReal.ofReal (-g x) * (p x : ℝ≥0∞) ∂ν :=
            lintegral_congr fun x ↦ mul_comm _ _
      _ = ∫⁻ x, p x ∂ν.withDensity (fun x ↦ ENNReal.ofReal (-g x)) :=
            (lintegral_withDensity_eq_lintegral_mul ν hgn hp').symm
  have huniv : ν.withDensity (fun x ↦ (p x : ℝ≥0∞)) Set.univ = ∫⁻ x, p x ∂ν := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [hpos, hneg, huniv]

end Kallenberg.Internal.PalmMeasures
