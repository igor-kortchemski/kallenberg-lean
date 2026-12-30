/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.LocalMeanSquareMartingales

/-! # Local `L²`-martingales

A local `L²`-martingale stays one after modification on a null set and after subtraction of its
initial value. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The class of local `L²`-martingales does not depend on the version. -/
theorem isLocalL2Martingale_congr (h𝓕 : 𝓕.IsCompleteFor P) {M N : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M)
    (h : Indistinguishable P M N) : IsLocalL2Martingale 𝓕 P N := by
  obtain ⟨τ, hτ, hb⟩ := hM.exists_localizing
  refine ⟨stronglyAdapted_of_indistinguishable h𝓕 hM.stronglyAdapted h, τ, hτ, fun n ↦ ?_⟩
  have h1 := indistinguishable_stoppedProcess h (τ n)
  have h2 (t : ℝ≥0) : stoppedProcess M (τ n) t =ᵐ[P] stoppedProcess N (τ n) t := h1.mono fun ω h ↦ h t
  refine ⟨Martingale.congr_ae h𝓕 (hb n).martingale h2, ?_, ?_⟩
  · filter_upwards [(hb n).isCadlag, h1] with ω h3 h4
    rwa [show (fun t ↦ stoppedProcess N (τ n) t ω) = fun t ↦ stoppedProcess M (τ n) t ω from funext fun t ↦ (h4 t).symm]
  · refine lt_of_eq_of_lt (iSup_congr fun t ↦ ?_) (hb n).bounded
    exact (eLpNorm_congr_ae (h2 t)).symm

/-- If `M` is a local `L²`-martingale, so is `M - M_0`. -/
theorem isLocalL2Martingale_sub_initial [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M) :
    IsLocalL2Martingale 𝓕 P fun t ω ↦ M t ω - M 0 ω := by
  have h1 := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hM hM).1.2.2
  have h2 : IsLocalL2Martingale 𝓕 P fun _ ↦ M 0 := (isLocalL2Martingale_const_iff (hM.stronglyAdapted 0).measurable).2 h1
  have h3 := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hM h2).2 1 (-1)
  rwa [show (fun t ω ↦ 1 * M t ω + -1 * M 0 ω) = fun t ω ↦ M t ω - M 0 ω from funext fun t ↦ funext fun ω ↦ by ring] at h3

end Kallenberg.Internal.Semimartingales
