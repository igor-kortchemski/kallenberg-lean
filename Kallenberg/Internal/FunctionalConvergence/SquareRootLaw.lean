/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.StochasticEquations.Definitions
import Kallenberg.OneDimensionalDiffusions.DriftlessEquations
import Kallenberg.OneDimensionalDiffusions.Definitions
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Real.Sqrt
import Kallenberg.StochasticEquations.PathwiseComparison
import Kallenberg.StochasticEquations.FunctionalSolutions
import Kallenberg.Internal.StochasticEquations.LocalTimeComparison
import Kallenberg.Internal.LargeDeviations.BrownianPathOscillations
import Kallenberg.StochasticCalculus.MartingaleIntegral
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.HasLaw

/-! # Auxiliary results: Existence, uniqueness and comparison with zero

Lemmas for the proofs of the statements of
`Kallenberg.FunctionalConvergence.BranchingProcessLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

private theorem sqrt_not_mem_singularitySet {x : ℝ} (hx : Real.sqrt x ≠ 0) :
    x ∉ (reciprocalSquareMeasure Real.sqrt).singularitySet := by
  have hxpos : 0 < x := by
    by_contra h
    exact hx (Real.sqrt_eq_zero_of_nonpos (le_of_not_gt h))
  let U : Set ℝ := Set.Ioo (x / 2) (2 * x)
  have hU : U ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  intro hmem
  change ∀ U ∈ 𝓝 x, (reciprocalSquareMeasure Real.sqrt) U = ∞ at hmem
  have hUinf : (reciprocalSquareMeasure Real.sqrt) U = ∞ := hmem U hU
  have hUmeas : MeasurableSet U := measurableSet_Ioo
  have hfin : (reciprocalSquareMeasure Real.sqrt) U < ∞ := by
    rw [reciprocalSquareMeasure, withDensity_apply _ hUmeas]
    have hbound : ∀ y ∈ U, (‖Real.sqrt y‖ₑ ^ 2)⁻¹ ≤ (‖Real.sqrt (x / 2)‖ₑ ^ 2)⁻¹ := by
      intro y hy
      have hle : ‖Real.sqrt (x / 2)‖ₑ ≤ ‖Real.sqrt y‖ₑ := by
        rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _), Real.enorm_eq_ofReal (Real.sqrt_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hy.1.le)
      exact ENNReal.inv_le_inv.2 (ENNReal.pow_le_pow_left hle)
    have hltop : (‖Real.sqrt (x / 2)‖ₑ ^ 2)⁻¹ < ∞ := by
      have hx2 : 0 < Real.sqrt (x / 2) := Real.sqrt_pos.2 (by linarith)
      have hpos : 0 < ‖Real.sqrt (x / 2)‖ₑ ^ 2 := by
        rw [Real.enorm_eq_ofReal hx2.le]
        exact ENNReal.pow_pos (ENNReal.ofReal_pos.2 hx2) 2
      exact ENNReal.inv_lt_top.2 hpos
    calc
      ∫⁻ y in U, (‖Real.sqrt y‖ₑ ^ 2)⁻¹ ∂volume
          ≤ ∫⁻ _ in U, (‖Real.sqrt (x / 2)‖ₑ ^ 2)⁻¹ ∂volume := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem hUmeas] with y hy
            exact hbound y hy
      _ = (‖Real.sqrt (x / 2)‖ₑ ^ 2)⁻¹ * volume U := setLIntegral_const U _
      _ < ∞ := ENNReal.mul_lt_top hltop (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  exact hfin.ne hUinf

private theorem sqrt_singularitySet_subset :
    (reciprocalSquareMeasure Real.sqrt).singularitySet ⊆ {x | Real.sqrt x = 0} := by
  intro x hx
  by_contra hne
  exact sqrt_not_mem_singularitySet hne hx

private theorem abs_sqrt_sub_le_sqrt_abs_of_le {x y : ℝ} (hxy : y ≤ x) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
  by_cases hy : y ≤ 0
  · rw [Real.sqrt_eq_zero_of_nonpos hy, sub_zero, abs_of_nonneg (Real.sqrt_nonneg x),
      abs_of_nonneg (sub_nonneg.2 hxy)]
    exact Real.sqrt_le_sqrt (by linarith)
  · have hy0 : 0 ≤ y := (not_le.mp hy).le
    have hx0 : 0 ≤ x := hy0.trans hxy
    have hle : Real.sqrt y ≤ Real.sqrt x := Real.sqrt_le_sqrt hxy
    have hsq : (Real.sqrt x - Real.sqrt y) ^ 2 ≤ |x - y| := by
      rw [abs_of_nonneg (sub_nonneg.2 hxy), sub_sq, Real.sq_sqrt hx0, Real.sq_sqrt hy0]
      have h3 : y ≤ Real.sqrt x * Real.sqrt y := by
        have h := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg y)
        rw [Real.mul_self_sqrt hy0] at h
        simpa [mul_comm] using h
      linarith
    exact Real.abs_le_sqrt hsq

private theorem abs_sqrt_sub_le_sqrt_abs (x y : ℝ) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
  rcases le_total y x with hxy | hxy
  · exact abs_sqrt_sub_le_sqrt_abs_of_le hxy
  · simpa only [abs_sub_comm] using abs_sqrt_sub_le_sqrt_abs_of_le (x := y) (y := x) hxy

private theorem hasDivergentModulus_sqrt : HasDivergentModulus Real.sqrt :=
  Kallenberg.hasDivergentModulus_of_abs_sub_le (K := (1 : ℝ)) fun x y _ ↦ by
    simpa using abs_sqrt_sub_le_sqrt_abs x y

/-- After [kallenberg2021], Theorem 13.20: for the equation `dZ = Z^{1/2} dB` and every initial law,
weak existence, uniqueness in law, pathwise uniqueness and strong existence hold. -/
theorem weakExistence_and_uniqueness_sqrt (μ : Measure (Fin 1 → ℝ)) [IsProbabilityMeasure μ] :
    WeakExistence (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) μ ∧ UniquenessInLaw (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) μ ∧
      PathwiseUniqueness (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) μ ∧
        StrongExistence (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) μ := by
  have hmeas_sqrt : Measurable Real.sqrt := Real.continuous_sqrt.measurable
  have hmeas_zero : Measurable fun _ : ℝ ↦ (0 : ℝ) := measurable_const
  have hweak : ∀ ν : Measure (Fin 1 → ℝ), IsProbabilityMeasure ν →
      WeakExistence (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) ν :=
    (Kallenberg.forall_weakExistence_iff_singularitySet_subset hmeas_sqrt).2 sqrt_singularitySet_subset
  have hpath : ∀ ν : Measure (Fin 1 → ℝ),
      PathwiseUniqueness (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) ν :=
    fun ν ↦ Kallenberg.pathwiseUniqueness_of_lipschitzWith hasDivergentModulus_sqrt
      (LipschitzWith.const (0 : ℝ)) ν
  have hstrong := Kallenberg.strongExistence_and_uniquenessInLaw_of_pathwiseUniqueness
    (Kallenberg.Internal.StochasticEquations.isProgressiveFunctional_scalarDiffusion hmeas_sqrt)
    (Kallenberg.Internal.StochasticEquations.isProgressiveFunctional_scalarDrift hmeas_zero)
    (fun x ↦ hweak (Measure.dirac x) inferInstance)
    (fun x ↦ hpath (Measure.dirac x)) μ
  exact ⟨hweak μ inferInstance, hstrong.2, hpath μ, hstrong.1⟩

/-- A supplement to [kallenberg2021], Theorem 13.20: a solution of `dZ = Z^{1/2} dB` started from a
nonnegative value stays nonnegative almost surely at all times. -/
theorem ae_forall_nonneg_of_isSDESolution_sqrt {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))} {Z : Ω → C(ℝ≥0, Fin 1 → ℝ)}
    (hZ : IsSDESolution (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) 𝓕 P B Z)
    (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω 0 0) : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z ω t 0 := by
  have hP : IsProbabilityMeasure P :=
    Kallenberg.Internal.LargeDeviations.isProbabilityMeasure_of_isBrownianVec hZ.isFiltrationBrownianVec.isBrownianVec
  have hmeas_sqrt : Measurable Real.sqrt := Real.continuous_sqrt.measurable
  have hmeas_zero : Measurable fun _ : ℝ ↦ (0 : ℝ) := measurable_const
  obtain ⟨hrc, hcomplete, hB, -, -, J, hJ, -⟩ :=
    (Kallenberg.Internal.StochasticEquations.isSDESolution_scalar_iff hmeas_sqrt hmeas_zero).1 hZ
  let Y : Ω → C(ℝ≥0, Fin 1 → ℝ) := fun _ ↦ ContinuousMap.const ℝ≥0 (0 : Fin 1 → ℝ)
  have hJ0 : IsStochasticIntegral 𝓕 P (fun t ω ↦ B ω t 0) (fun t ω ↦ Real.sqrt (Y ω t 0))
      (fun _ _ ↦ (0 : ℝ)) := by
    simpa [Y] using Kallenberg.isStochasticIntegral_linear_integrand hcomplete hJ hJ (0 : ℝ) (0 : ℝ)
  have hY : IsSDESolution (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) 𝓕 P B Y := by
    refine (Kallenberg.Internal.StochasticEquations.isSDESolution_scalar_iff hmeas_sqrt hmeas_zero).2 ?_
    refine ⟨hrc, hcomplete, hB, ?_, ?_, ?_⟩
    · simpa [Y] using adapted_const 𝓕 (0 : Fin 1 → ℝ)
    · filter_upwards with ω t
      simp [Y]
    · refine ⟨fun _ _ ↦ (0 : ℝ), hJ0, ?_⟩
      filter_upwards with ω t
      simp [Y]
  have hle := Kallenberg.ae_forall_le_of_drift_le (σ := Real.sqrt) (b₁ := fun _ : ℝ ↦ (0 : ℝ))
    (b₂ := fun _ : ℝ ↦ (0 : ℝ)) (X₁ := Z) (X₂ := Y) hasDivergentModulus_sqrt measurable_const measurable_const
    (Or.inl ⟨0, LipschitzWith.const (0 : ℝ)⟩) hZ hY (fun _ ↦ le_rfl)
    (hZ0.mono fun ω hω ↦ by simpa [Y] using hω)
  filter_upwards [hle] with ω hω t
  simpa [Y] using hω t

end Kallenberg.Internal.FunctionalConvergence
