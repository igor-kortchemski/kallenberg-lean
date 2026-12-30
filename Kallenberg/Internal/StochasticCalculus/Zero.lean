/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.Paths
public import Kallenberg.StochasticCalculus.DefinitionsIntegral

/-! # Zero and constant processes

Shared variation and Stieltjes-integral facts for constant paths and zero processes. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

/-- The zero path has locally bounded variation on every set of a linear order. -/
theorem locallyBoundedVariationOn_zero {α : Type*} [LinearOrder α] {s : Set α} :
    LocallyBoundedVariationOn (fun _ : α ↦ (0 : ℝ)) s := by
  intro a b _ _
  have h : eVariationOn (fun _ : α ↦ (0 : ℝ)) (s ∩ Set.Icc a b) = 0 := by
    rw [eVariationOn.eq_zero_iff]
    intro x _ y _
    simp
  show eVariationOn (fun _ : α ↦ (0 : ℝ)) (s ∩ Set.Icc a b) ≠ ∞
  rw [h]
  exact ENNReal.zero_ne_top

/-- The zero process has locally finite variation. -/
theorem hasLocallyFiniteVariation_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} :
    HasLocallyFiniteVariation P (0 : ℝ≥0 → Ω → ℝ) :=
  .of_forall fun _ ↦ locallyBoundedVariationOn_zero

/-- The total variation of a constant path is zero. -/
theorem pathVariation_const (c : ℝ) (t : ℝ≥0) :
    pathVariation (fun _ : ℝ≥0 ↦ c) t = 0 := by
  have h := eVariationOn.constant_on (f := fun _ : ℝ≥0 ↦ c) (s := Set.Icc 0 t) (by simp)
  simp [pathVariation, h]

/-- The Lebesgue–Stieltjes measure of a constant path is zero. -/
theorem pathMeasure_const (c : ℝ) : pathMeasure (fun _ : ℝ≥0 ↦ c) = 0 := by
  have hmono : Monotone (fun _ : ℝ≥0 ↦ c) := fun _ _ _ ↦ le_rfl
  have hrc : IsRightContinuous (fun _ : ℝ≥0 ↦ c) := IsRightContinuous.const
  have hsf : hmono.stieltjesFunction = StieltjesFunction.const ℝ≥0 c := by
    refine StieltjesFunction.ext fun t ↦ ?_
    rw [Monotone.stieltjesFunction_eq, rightLim_eq_of_tendsto (hrc t)]
    simp [StieltjesFunction.const_apply]
  simp only [pathMeasure, dite_eq_left hmono]
  rw [hsf, StieltjesFunction.measure_const]

/-- The variation measure of a constant path is zero. -/
theorem pathVariationMeasure_const (c : ℝ) :
    pathVariationMeasure (fun _ : ℝ≥0 ↦ c) = 0 := by
  unfold pathVariationMeasure
  have h : pathVariation (fun _ : ℝ≥0 ↦ c) = fun _ ↦ 0 := by
    funext t
    exact pathVariation_const c t
  rw [h, pathMeasure_const]

/-- The finite-variation integral with respect to the zero process is zero. -/
theorem finiteVariationIntegral_zero_right {Ω : Type*} (V : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    finiteVariationIntegral V (fun _ _ ↦ (0 : ℝ)) t ω = 0 := by
  simp [finiteVariationIntegral, pathIntegral, pathVariation_const, pathMeasure_const]

end Kallenberg.Internal.StochasticCalculus
