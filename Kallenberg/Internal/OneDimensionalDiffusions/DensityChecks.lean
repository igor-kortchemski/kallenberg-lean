/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Auxiliary results: Singular sets and the volume clock

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Clocks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.OneDimensionalDiffusions

/-- Check of `Measure.singularitySet`: on `ℝ` it is defined by the intervals `(x - ε, x + ε)`, and
it is closed. -/
theorem mem_singularitySet_iff_and_isClosed (ν : Measure ℝ) :
    (∀ x, x ∈ ν.singularitySet ↔ ∀ ε : ℝ, 0 < ε → ν (Set.Ioo (x - ε) (x + ε)) = ∞) ∧ IsClosed ν.singularitySet := by
  constructor
  · intro x
    constructor
    · intro hx ε hε
      have hmem : Set.Ioo (x - ε) (x + ε) ∈ 𝓝 x := by
        rw [← Real.ball_eq_Ioo]
        exact Metric.ball_mem_nhds x hε
      exact hx _ hmem
    · intro hx U hU
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
      have hsub : Set.Ioo (x - ε) (x + ε) ⊆ U := by
        rwa [← Real.ball_eq_Ioo]
      exact measure_mono_top hsub (hx ε hε)
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    simp only [Measure.singularitySet, Set.mem_compl_iff, Set.mem_ofPred_eq] at hx
    push Not at hx
    obtain ⟨U, hU, hUfin⟩ := hx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
    have hsub : Set.Ioo (x - ε) (x + ε) ⊆ U := by
      rwa [← Real.ball_eq_Ioo]
    have hfin : ν (Set.Ioo (x - ε) (x + ε)) ≠ ∞ :=
      ne_top_of_le_ne_top hUfin (measure_mono hsub)
    have hmemx : x ∈ Set.Ioo (x - ε) (x + ε) := ⟨by linarith, by linarith⟩
    refine mem_of_superset (isOpen_Ioo.mem_nhds hmemx) ?_
    intro y hy
    simp only [Measure.singularitySet, Set.mem_compl_iff, Set.mem_ofPred_eq]
    push Not
    exact ⟨Set.Ioo (x - ε) (x + ε), isOpen_Ioo.mem_nhds hy, hfin⟩

/-- The density of `reciprocalSquareMeasure` at `σ = 0` is constantly `∞`. -/
private theorem reciprocalSquareMeasure_zero_density :
    (fun y : ℝ ↦ (‖(fun _ : ℝ ↦ (0 : ℝ)) y‖ₑ ^ 2)⁻¹) = fun _ ↦ (∞ : ℝ≥0∞) := by
  funext y
  simp

/-- The density of `reciprocalSquareMeasure` at `σ = 1` is constantly `1`. -/
private theorem reciprocalSquareMeasure_one_density :
    (fun y : ℝ ↦ (‖(fun _ : ℝ ↦ (1 : ℝ)) y‖ₑ ^ 2)⁻¹) = fun _ ↦ (1 : ℝ≥0∞) := by
  funext y
  simp

/-- For `σ = 0`, every open interval around `x` has infinite `reciprocalSquareMeasure`. -/
private theorem reciprocalSquareMeasure_zero_Ioo (x ε : ℝ) (hε : 0 < ε) :
    (reciprocalSquareMeasure fun _ ↦ (0 : ℝ)) (Set.Ioo (x - ε) (x + ε)) = ∞ := by
  rw [reciprocalSquareMeasure, withDensity_apply _ measurableSet_Ioo,
    reciprocalSquareMeasure_zero_density, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioo]
  have hpos : (x + ε) - (x - ε) = 2 * ε := by ring
  rw [hpos]
  exact ENNReal.top_mul (ENNReal.ofReal_ne_zero_iff.2 (by linarith))

/-- For `σ = 1`, `reciprocalSquareMeasure` is Lebesgue measure. -/
private theorem reciprocalSquareMeasure_one_eq_volume :
    reciprocalSquareMeasure (fun _ ↦ (1 : ℝ)) = volume := by
  rw [reciprocalSquareMeasure, reciprocalSquareMeasure_one_density]
  exact withDensity_one

/-- Check of `reciprocalSquareMeasure`: for `σ = 0` every point is singular, and for `σ = 1` none
is. -/
theorem singularitySet_reciprocalSquareMeasure_const :
    (reciprocalSquareMeasure fun _ ↦ (0 : ℝ)).singularitySet = Set.univ ∧
      (reciprocalSquareMeasure fun _ ↦ (1 : ℝ)).singularitySet = ∅ := by
  constructor
  · rw [Set.eq_univ_iff_forall]
    intro x
    rw [(mem_singularitySet_iff_and_isClosed _).1 x]
    intro ε hε
    exact reciprocalSquareMeasure_zero_Ioo x ε hε
  · rw [Set.eq_empty_iff_forall_notMem]
    intro x
    rw [(mem_singularitySet_iff_and_isClosed _).1 x]
    push Not
    refine ⟨1, by norm_num, ?_⟩
    rw [reciprocalSquareMeasure_one_eq_volume, Real.volume_Ioo]
    have htwo : (x + 1) - (x - 1) = 2 := by ring
    rw [htwo]
    exact ENNReal.ofReal_ne_top

end Kallenberg.Internal.OneDimensionalDiffusions
