/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.VariationIntegrands
public import Kallenberg.Internal.StochasticCalculus.Zero

/-! # Integrands and integrals of semi-martingales: small general facts

The stochastic integral with respect to a process that is
constant in time is `0`, and a semi-martingale integral starts at `0`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A version of a semi-martingale integral is almost surely `0` at time `0`. -/
theorem ae_apply_zero_eq_zero_of_isSemimartingaleIntegral {X V Y : ℝ≥0 → Ω → ℝ} (h : IsSemimartingaleIntegral 𝓕 P X V Y) :
    ∀ᵐ ω ∂P, Y 0 ω = 0 := by
  obtain ⟨M, A, V', I₀, _, hIst, _, _, hYind⟩ := h
  filter_upwards [hIst.zero, hYind] with ω hz hind
  rw [hind 0, hz, finiteVariationIntegral, pathIntegral_zero_time, add_zero]

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- The stochastic integral of a bounded progressive process with respect to a process that is
constant in time is `0`. -/
theorem isStochasticIntegral_const_of_measurable (h𝓕 : 𝓕.IsCompleteFor P) {ξ : Ω → ℝ}
    (hξ : Measurable[𝓕 0] ξ) {V : ℝ≥0 → Ω → ℝ} (hV : IsStronglyProgressive 𝓕 V)
    (hVb : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ C : ℝ, ∀ s ≤ t, |V s ω| ≤ C) :
    IsStochasticIntegral 𝓕 P (fun _ ω ↦ ξ ω) V (fun _ _ ↦ (0 : ℝ)) := by
  have hC := isCovariation_const (P := P) (𝓕 := 𝓕) hξ
  have hZ := isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const
  refine ⟨hC.1, isMartingaleIntegrand_of_bounded h𝓕 hC.1 hV hVb, hZ.1, .of_forall fun _ ↦ rfl, fun N Cin hN hCin ↦ ?_⟩
  have hCin0 : Indistinguishable P Cin (fun _ _ ↦ (0 : ℝ)) := isCovariation_unique h𝓕 hC.1 hN hCin (hC.2.2 N hN)
  refine IsCovariation.congr h𝓕 (hZ.2.2 N hN) (Indistinguishable.refl P _) (Indistinguishable.refl P N) ?_
  filter_upwards [(pathMeasure_congr_of_indistinguishable hCin0).2.2 V] with ω hω t
  rw [hω t, finiteVariationIntegral_zero_right]

end Kallenberg.Internal.LocalTime
