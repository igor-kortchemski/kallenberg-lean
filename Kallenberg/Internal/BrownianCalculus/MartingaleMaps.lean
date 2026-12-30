/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.StochasticCalculus.SemimartingaleIntegral

/-! # Continuous linear maps of martingales -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A martingale composed with a continuous linear map is a martingale. -/
theorem martingale_comp_continuousLinearMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {M : ℝ≥0 → Ω → E} (hM : Martingale M 𝓕 P) (T : E →L[ℝ] F) :
    Martingale (fun t ω ↦ T (M t ω)) 𝓕 P := by
  refine ⟨fun t ↦ T.continuous.comp_stronglyMeasurable (hM.stronglyAdapted t), fun i j hij ↦ ?_⟩
  have hcomm := T.comp_condExp_comm (m := 𝓕 i) (μ := P) (f := M j) (hM.integrable j)
  filter_upwards [hcomm, hM.condExp_ae_eq hij] with ω h1 h2
  simp only [Function.comp_def] at h1
  rw [← h1, h2]

/-- A local martingale composed with a continuous linear map is a local martingale. -/
theorem isLocalMartingale_comp_continuousLinearMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {M : ℝ≥0 → Ω → E} (hM : IsLocalMartingale 𝓕 P M) (T : E →L[ℝ] F) :
    IsLocalMartingale 𝓕 P fun t ω ↦ T (M t ω) := by
  obtain ⟨τ, hτ, hmart⟩ := hM.exists_localizing
  refine ⟨fun t ↦ T.continuous.comp_stronglyMeasurable (hM.stronglyAdapted t), τ, hτ, fun n ↦ ?_⟩
  have hcomp := martingale_comp_continuousLinearMap (hmart n) T
  convert hcomp using 1
  funext t ω
  rw [map_sub]
  rfl

/-- A continuous local martingale composed with a continuous linear map is a continuous local
martingale. -/
theorem isContinuousLocalMartingale_comp_continuousLinearMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {M : ℝ≥0 → Ω → E} (hM : IsContinuousLocalMartingale 𝓕 P M) (T : E →L[ℝ] F) :
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦ T (M t ω) := by
  refine ⟨isLocalMartingale_comp_continuousLinearMap hM.toIsLocalMartingale T, ?_⟩
  filter_upwards [hM.continuous] with ω h
  exact T.continuous.comp h

end Kallenberg.Internal.BrownianCalculus
