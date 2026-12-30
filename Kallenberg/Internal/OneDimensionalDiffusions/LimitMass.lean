/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions

/-! # Auxiliary results: Mass of the ergodic limit

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Recurrence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.OneDimensionalDiffusions

/-- The normalized limit of an ergodic diffusion is a probability measure. -/
theorem isProbabilityMeasure_of_isErgodicDiffusion {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}
    (hP : IsRegularDiffusion I P) {ν : Measure ℝ} (h : IsErgodicDiffusion I P ν) :
    IsProbabilityMeasure ((ν I)⁻¹ • ν) := by
  obtain ⟨x, hx⟩ := hP.nonempty_interior
  have hxI : x ∈ I := interior_subset hx
  have hconst :
      Tendsto (fun t : ℝ≥0 ↦ ∫ ω, (1 : ℝ) ∂P (x : EReal)) atTop
        (𝓝 (∫ y, (1 : ℝ) ∂((ν I)⁻¹ • ν))) := by
    simpa [BoundedContinuousFunction.const_apply] using
      h.tendsto_integral x hxI (BoundedContinuousFunction.const ℝ (1 : ℝ))
  have hleft :
      (fun t : ℝ≥0 ↦ ∫ ω, (1 : ℝ) ∂P (x : EReal)) = fun _ : ℝ≥0 ↦ (1 : ℝ) := by
    funext t
    simp [integral_const, Measure.real_def,
      (hP.isMarkovKernel.isProbabilityMeasure (x : EReal)).measure_univ]
  have hlim : Tendsto (fun _ : ℝ≥0 ↦ (1 : ℝ)) atTop (𝓝 (∫ y, (1 : ℝ) ∂((ν I)⁻¹ • ν))) := by
    simpa only [hleft] using hconst
  have hint : ∫ y, (1 : ℝ) ∂((ν I)⁻¹ • ν) = 1 :=
    tendsto_nhds_unique hlim tendsto_const_nhds
  have hreal : ((ν I)⁻¹ • ν).real Set.univ = 1 := by
    simpa [integral_const] using hint
  have huniv : ((ν I)⁻¹ • ν) Set.univ = 1 := by
    rw [← ENNReal.toReal_eq_one_iff]
    simpa [Measure.real_def] using hreal
  exact ⟨huniv⟩

end Kallenberg.Internal.OneDimensionalDiffusions
