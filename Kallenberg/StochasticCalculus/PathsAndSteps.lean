/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.StieltjesMeasureChecks
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Kallenberg.Internal.StochasticCalculus.StepProcessChecks
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus

/-! # Path integrals and elementary stochastic integrals

[kallenberg2021], Chapter 18. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg

/-! ### Checks of the definitions -/

section PathChecks

/-- Check of `pathVariationMeasure` and `pathIntegral`, for a right-continuous path of locally
finite variation: the mass of `(s, t]` is the variation on `[s, t]`; the integral of `1` is the
increment of the path; the integral is bounded by that of `|v|` for `|dx|`; for a nondecreasing
path, `|dx|` is `dx` and the integral is the usual one. -/
theorem pathIntegral_spec {x : ℝ≥0 → ℝ} (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) :
    (∀ s t, pathVariationMeasure x (Set.Ioc s t) = eVariationOn x (Set.Icc s t)) ∧
      (∀ t, pathIntegral (fun _ ↦ 1) x t = x t - x 0) ∧
      (∀ (v : ℝ≥0 → ℝ) (t : ℝ≥0), IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x) →
        ‖pathIntegral v x t‖ₑ ≤ ∫⁻ s in Set.Ioc 0 t, ‖v s‖ₑ ∂pathVariationMeasure x) ∧
      (Monotone x → pathVariationMeasure x = pathMeasure x ∧
        ∀ (v : ℝ≥0 → ℝ) (t : ℝ≥0), pathIntegral v x t = ∫ s in Set.Ioc 0 t, v s ∂pathMeasure x) := by
  exact Kallenberg.Internal.StochasticCalculus.pathIntegral_spec hx hrc

/-- Check of `runningSup` and `totalSup`: `M*_t` is nondecreasing in `t`, with supremum `M*`. -/
theorem monotone_runningSup_and_iSup_eq {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    (Monotone fun t ↦ runningSup M t ω) ∧ ⨆ t, runningSup M t ω = totalSup M ω := by
  exact Kallenberg.Internal.StochasticCalculus.monotone_runningSup_and_iSup_eq M ω

/-- Check of `increasingIntegral`: for a nondecreasing right-continuous path, the integral of `1`
over `(0, t]` is `A_t - A_0`. -/
theorem increasingIntegral_one {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω} (hmono : Monotone fun t ↦ A t ω)
    (hrc : IsRightContinuous fun t ↦ A t ω) (t : ℝ≥0) :
    increasingIntegral (fun _ _ ↦ 1) A t ω = ENNReal.ofReal (A t ω - A 0 ω) := by
  exact Kallenberg.Internal.StochasticCalculus.increasingIntegral_one hmono hrc t

end PathChecks

section StepChecks

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Check of `StepProcess`: a step process is predictable, with value `0` at time `0`. -/
theorem stepProcess_isStronglyPredictable_and_zero (V : StepProcess 𝓕) :
    IsStronglyPredictable 𝓕 V.toProcess ∧ ∀ ω, V.toProcess 0 ω = 0 := by
  exact Kallenberg.Internal.StochasticCalculus.stepProcess_isStronglyPredictable_and_zero V

/-- [kallenberg2021], formulas (1) and (2) of Chapter 18, the first expressions: for optional times
`τ_0 ≤ ⋯ ≤ τ_{n-1}` and variables `ξ_k`, measurable for the σ-field at `τ_k`, the process
`∑_k ξ_k 1 {t > τ_k}` is a step process, and its elementary integral is
`∑_k ξ_k (X_t - X_{t ∧ τ_k})`. -/
theorem exists_stepProcess_eq_sum {n : ℕ} {τ : Fin n → Ω → WithTop ℝ≥0} (hτ : ∀ k, IsStoppingTime 𝓕 (τ k))
    (hmono : ∀ ω, Monotone fun k ↦ τ k ω) {ξ : Fin n → Ω → ℝ} (hξ : ∀ k, Measurable[(hτ k).ambientSpace] (ξ k)) :
    ∃ V : StepProcess 𝓕, (∀ (t : ℝ≥0) ω, V.toProcess t ω = ∑ k, {ω | τ k ω < t}.indicator (ξ k) ω) ∧
      ∀ (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) ω, V.integral X t ω = ∑ k, ξ k ω * (X t ω - stoppedProcess X (τ k) t ω) := by
  exact Kallenberg.Internal.StochasticCalculus.exists_stepProcess_eq_sum hτ hmono hξ

/-- Check of `StepProcess.integral`: for each `ω`, the elementary integral depends only on the path
of the step process, not on the times and coefficients that represent it. -/
theorem stepProcess_integral_congr (U V : StepProcess 𝓕) (X : ℝ≥0 → Ω → ℝ) {ω : Ω}
    (h : ∀ t, U.toProcess t ω = V.toProcess t ω) (t : ℝ≥0) : U.integral X t ω = V.integral X t ω := by
  exact Kallenberg.Internal.StochasticCalculus.stepProcess_integral_congr U V X h t

/-- [kallenberg2021], after formula (2) of Chapter 18: `(V · X)_0 = 0`, `V · X = V · (X - X_0)`, and
`V · X` is continuous where `X` is. -/
theorem stepProcess_integral_basic (V : StepProcess 𝓕) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    V.integral X 0 ω = 0 ∧ (∀ t, V.integral X t ω = V.integral (fun t ω ↦ X t ω - X 0 ω) t ω) ∧
      ((Continuous fun t ↦ X t ω) → Continuous fun t ↦ V.integral X t ω) := by
  exact Kallenberg.Internal.StochasticCalculus.stepProcess_integral_basic V X ω

/-- Check of `finiteVariationIntegral`: for a step process and a right-continuous path of locally
finite variation, it is the elementary integral. -/
theorem finiteVariationIntegral_toProcess (V : StepProcess 𝓕) (A : ℝ≥0 → Ω → ℝ) {ω : Ω}
    (hA : LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ) (hrc : IsRightContinuous fun t ↦ A t ω) (t : ℝ≥0) :
    finiteVariationIntegral V.toProcess A t ω = V.integral A t ω := by
  exact Kallenberg.Internal.StochasticCalculus.finiteVariationIntegral_toProcess V A hA hrc t

/-- Check of `StepProcess.IsElementary`: for fixed times `s ≤ u` and an event `B` of `𝓕 s`, the
indicator of `(s, u] × B` belongs to the class `𝓔`, and its elementary integral is
`1_B (X_{t ∧ u} - X_{t ∧ s})`. -/
theorem exists_isElementary_indicator {s u : ℝ≥0} (hsu : s ≤ u) {B : Set Ω} (hB : MeasurableSet[𝓕 s] B) :
    ∃ V : StepProcess 𝓕, V.IsElementary ∧
      (∀ (t : ℝ≥0) ω, V.toProcess t ω = (Set.Ioc s u ×ˢ B).indicator (fun _ ↦ 1) (t, ω)) ∧
        ∀ (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) ω,
          V.integral X t ω = B.indicator (fun ω ↦ X (min t u) ω - X (min t s) ω) ω := by
  exact Kallenberg.Internal.StochasticCalculus.exists_isElementary_indicator hsu hB

end StepChecks

end Kallenberg

