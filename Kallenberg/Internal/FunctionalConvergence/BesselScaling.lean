/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.StochasticEquations.Definitions
import Kallenberg.Internal.StochasticEquations.LocalTimeComparison
import Kallenberg.Internal.LargeDeviations.BrownianPathOscillations
import Kallenberg.StochasticCalculus.MartingaleIntegral

/-! # Auxiliary results: Scaling the stochastic integral in both directions

Lemmas for the proofs of the statements of
`Kallenberg.FunctionalConvergence.BranchingProcessLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))} {Z : Ω → C(ℝ≥0, Fin 1 → ℝ)}

private theorem isSDESolution_smul_forward {c : ℝ} {σ τ : ℝ → ℝ} (hσ : Measurable σ) (hτ : Measurable τ)
    (hτc : ∀ x : ℝ, τ (c * x) = c * σ x)
    {X X' : Ω → C(ℝ≥0, Fin 1 → ℝ)} (hX' : ∀ ω t, X' ω t = c • X ω t)
    (hX : IsSDESolution (scalarDiffusion σ) (scalarDrift fun _ ↦ 0) 𝓕 P B X) :
    IsSDESolution (scalarDiffusion τ) (scalarDrift fun _ ↦ 0) 𝓕 P B X' := by
  have hprob : IsProbabilityMeasure P :=
    Kallenberg.Internal.LargeDeviations.isProbabilityMeasure_of_isBrownianVec hX.isFiltrationBrownianVec.isBrownianVec
  obtain ⟨hrc, hcomp, hB, hA, hfin, J, hJ, heq⟩ :=
    (Kallenberg.Internal.StochasticEquations.isSDESolution_scalar_iff hσ measurable_const).1 hX
  have hcoord (ω : Ω) (t : ℝ≥0) : X' ω t 0 = c * X ω t 0 := by
    simpa using congrFun (hX' ω t) 0
  have hτeq (ω : Ω) (t : ℝ≥0) : τ (X' ω t 0) = c * σ (X ω t 0) := by
    rw [hcoord ω t, hτc]
  have hA' : Adapted 𝓕 (fun t ω => X' ω t) := by
    rw [show (fun t ω => X' ω t) = (fun t ω => c • X ω t) by
      funext t ω; exact hX' ω t]
    exact hA.smul c
  have hfin' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t, (‖τ (X' ω s 0)‖ₑ ^ 2 + ‖(fun _ : ℝ => (0 : ℝ)) (X' ω s 0)‖ₑ)
        ∂lebesgueNNReal < ∞ := by
    filter_upwards [hfin] with ω hω t
    have hω' : ∫⁻ s in Set.Ioc 0 t, ‖σ (X ω s 0)‖ₑ ^ 2 ∂lebesgueNNReal < ∞ := by
      simpa only [enorm_zero, add_zero] using hω t
    have hfun : (fun s : ℝ≥0 => ‖τ (X' ω s 0)‖ₑ ^ 2) =
        fun s : ℝ≥0 => ‖c‖ₑ ^ 2 * ‖σ (X ω s 0)‖ₑ ^ 2 := by
      funext s
      rw [hτeq ω s, enorm_mul, mul_pow]
    calc
      ∫⁻ s in Set.Ioc 0 t, (‖τ (X' ω s 0)‖ₑ ^ 2 + ‖(fun _ : ℝ => (0 : ℝ)) (X' ω s 0)‖ₑ)
          ∂lebesgueNNReal
          = ∫⁻ s in Set.Ioc 0 t, ‖c‖ₑ ^ 2 * ‖σ (X ω s 0)‖ₑ ^ 2 ∂lebesgueNNReal := by
            simp only [enorm_zero, add_zero]
            exact setLIntegral_congr_fun measurableSet_Ioc fun s _ => congrFun hfun s
      _ = ‖c‖ₑ ^ 2 * ∫⁻ s in Set.Ioc 0 t, ‖σ (X ω s 0)‖ₑ ^ 2 ∂lebesgueNNReal := by
            rw [MeasureTheory.lintegral_const_mul' _ _ (ne_of_lt (ENNReal.pow_lt_top enorm_lt_top))]
      _ < ∞ := ENNReal.mul_lt_top (ENNReal.pow_lt_top enorm_lt_top) hω'
  have hVeq : (fun t ω => c * σ (X ω t 0) + 0 * σ (X ω t 0)) =
      fun t ω => τ (X' ω t 0) := by
    funext t ω
    simp only [zero_mul, add_zero]
    exact (hτeq ω t).symm
  have hIeq : (fun t ω => c * J t ω + 0 * J t ω) = fun t ω => c * J t ω := by
    funext t ω
    simp
  have hJlin := Kallenberg.isStochasticIntegral_linear_integrand hcomp hJ hJ c 0
  rw [hIeq, hVeq] at hJlin
  have heq' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X' ω t 0 = X' ω 0 0 + (fun t ω => c * J t ω) t ω +
        ∫ s in Set.Ioc 0 t, (fun _ : ℝ => (0 : ℝ)) (X' ω s 0) ∂lebesgueNNReal := by
    filter_upwards [heq] with ω hω t
    have ht := hω t
    simp only [integral_zero, add_zero] at ht ⊢
    rw [hcoord ω t, hcoord ω 0, ht]
    ring
  exact (Kallenberg.Internal.StochasticEquations.isSDESolution_scalar_iff hτ measurable_const).2
    ⟨hrc, hcomp, hB, hA', hfin', fun t ω => c * J t ω, hJlin, heq'⟩

/-- In the setting after Theorem 13.20 of [kallenberg2021], `Z` solves `dZ = Z^{1/2} dB` if and only
if `4 Z` solves `dR = 2 R^{1/2} dB` with the same Brownian motion. For a nonnegative initial value,
the solutions of the second equation are squared Bessel processes of order `0`. In Theorem 13.20,
`4 Z` starts at `4`. For a negative initial value, the square root is taken to be `0` and the
solutions of both equations are constant. -/
theorem isSDESolution_sqrt_iff_four_smul {R : Ω → C(ℝ≥0, Fin 1 → ℝ)} (hR : ∀ ω t, R ω t = (4 : ℝ) • Z ω t) :
    IsSDESolution (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) 𝓕 P B Z ↔
      IsSDESolution (scalarDiffusion fun x ↦ 2 * √x) (scalarDrift fun _ ↦ 0) 𝓕 P B R := by
  have hsqrt4 : (√(4 : ℝ)) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hτ4 : ∀ x : ℝ, (fun x : ℝ => 2 * √x) (4 * x) = 4 * √x := by
    intro x
    change 2 * √(4 * x) = 4 * √x
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) x, hsqrt4]
    ring
  have hτquarter : ∀ x : ℝ, Real.sqrt ((1 / 4 : ℝ) * x) = (1 / 4 : ℝ) * (2 * √x) := by
    intro x
    have h := Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) ((1 / 4 : ℝ) * x)
    rw [hsqrt4, show (4 : ℝ) * ((1 / 4 : ℝ) * x) = x by ring] at h
    linarith
  constructor
  · intro hZ
    exact isSDESolution_smul_forward Real.continuous_sqrt.measurable
      (measurable_const.mul Real.continuous_sqrt.measurable) hτ4 hR hZ
  · intro hR_sol
    have hZR : ∀ ω t, Z ω t = (1 / 4 : ℝ) • R ω t := by
      intro ω t
      rw [hR ω t]
      simp only [smul_smul]
      norm_num
    exact isSDESolution_smul_forward
      (measurable_const.mul Real.continuous_sqrt.measurable) Real.continuous_sqrt.measurable
      hτquarter hZR hR_sol

end Kallenberg.Internal.FunctionalConvergence
