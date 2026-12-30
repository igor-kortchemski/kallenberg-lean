/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.Semimartingales.SemimartingaleDefinitionChecks
public import Kallenberg.Internal.Semimartingales.MartingaleOrthogonality
public import Kallenberg.Internal.Semimartingales.PureJumpSemimartingaleProperties
public import Kallenberg.Internal.Semimartingales.AccessibleJumpDecomposition
public import Kallenberg.Internal.Semimartingales.JumpDecompositionBrackets
public import Kallenberg.Internal.Semimartingales.ContinuousMartingalePart

/-! # The decomposition of a local martingale in three parts

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.JumpDecomposition`. A regular
local martingale is the sum of its initial value, its continuous martingale part, and the
quasi-left-continuous and accessible parts of the rest. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

section MartingaleDecomposition

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 20.14 and Corollary 20.16 together, as used in the proof of Lemma
20.19: a regular local martingale `M` is almost surely a sum `M_0 + Mc + Mq + Ma`, where `Mc = M^c`
is its continuous martingale part, and `Mq` and `Ma` are the two parts of the purely discontinuous
local martingale `M - Mc`. The three covariations `[Mc, Mq]`, `[Mc, Ma]` and `[Mq, Ma]` are `0`. -/
theorem exists_isContinuousMartingalePart_isMartingaleJumpDecomposition (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) :
    ∃ Mc Mq Ma : ℝ≥0 → Ω → ℝ, IsContinuousMartingalePart 𝓕 P M Mc ∧
      IsMartingaleJumpDecomposition 𝓕 P (fun t ω ↦ M t ω - Mc t ω) Mq Ma ∧
        (Indistinguishable P M fun t ω ↦ M 0 ω + Mc t ω + Mq t ω + Ma t ω) ∧
          IsOptionalCovariation 𝓕 P Mc Mq (fun _ _ ↦ 0) ∧ IsOptionalCovariation 𝓕 P Mc Ma (fun _ _ ↦ 0) ∧
            IsOptionalCovariation 𝓕 P Mq Ma fun _ _ ↦ 0 := by
  obtain ⟨Mc, hMc⟩ := (exists_isContinuousMartingalePart_and_unique h𝓕 ((isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 M hM hcad)).1
  have hc := hMc.isContinuousLocalMartingale
  have hcc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Mc t ω := hc.continuous.mono fun ω h ↦ h.isCadlag
  -- the local martingale `M - Mc` is regular and purely discontinuous
  have hL : IsLocalMartingale 𝓕 P fun t ω ↦ M t ω - Mc t ω := IsLocalMartingale.sub h𝓕 hM hc.toIsLocalMartingale
    (hcad.mono fun ω h ↦ h.isRightContinuous) (hcc.mono fun ω h ↦ h.isRightContinuous)
  have hLc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω - Mc t ω := by
    filter_upwards [hcad, hcc] with ω h1 h2 using h1.fun_sub h2
  have hLd : IsPurelyDiscontinuousSemimartingale 𝓕 P fun t ω ↦ M t ω - Mc t ω := by
    refine IsPurelyDiscontinuousSemimartingale.congr h𝓕
      (isPurelyDiscontinuousSemimartingale_add_initial h𝓕 hMc.isPurelyDiscontinuous (hM.stronglyAdapted 0).measurable) (.of_forall fun ω t ↦ ?_)
    ring
  obtain ⟨Mq, Ma, h⟩ := (exists_isMartingaleJumpDecomposition_and_unique h𝓕 hL hLc hLd).1
  refine ⟨Mc, Mq, Ma, hMc, h, ?_,
    isOptionalCovariation_zero_of_isPurelyDiscontinuousSemimartingale h𝓕 hc h.isPurelyDiscontinuous_left,
    isOptionalCovariation_zero_of_isPurelyDiscontinuousSemimartingale h𝓕 hc h.isPurelyDiscontinuous_right,
    isOptionalCovariation_zero_of_isMartingaleJumpDecomposition h𝓕 h⟩
  filter_upwards [h.indistinguishable, hMc.zero] with ω h1 h0 t
  have h2 := h1 t
  simp only [h0, sub_zero] at h2
  linarith

end MartingaleDecomposition

end Kallenberg.Internal.Semimartingales
