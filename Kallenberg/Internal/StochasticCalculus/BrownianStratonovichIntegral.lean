/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.BrownianSemimartingaleIntegral
public import Kallenberg.Internal.StochasticCalculus.BrownianQuadraticVariation
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.FiniteVariationMartingales

/-! # Auxiliary results

The Fisk–Stratonovich integral of Brownian motion is not a local martingale.

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.Ito`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

section Stratonovich

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], formula (13) and the remark after Theorem 18.21: for an `𝓕`-Brownian motion
`B`, the Fisk–Stratonovich integral `∫_0^t B ∘ dB = B_t² / 2`; this is not a local martingale. -/
theorem isStratonovichIntegral_brownian (h𝓕 : 𝓕.IsCompleteFor P) {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) :
    IsStratonovichIntegral 𝓕 P B B (fun t ω ↦ B t ω ^ 2 / 2) ∧ ¬ IsLocalMartingale 𝓕 P fun t ω ↦ B t ω ^ 2 / 2 := by
  have hCovB := isCovariation_brownian hB hB𝓕
  have hzeroVar : HasLocallyFiniteVariation P (fun _ _ ↦ (0 : ℝ)) := by
    filter_upwards with ω
    exact MonotoneOn.locallyBoundedVariationOn (s := Set.univ)
      ((monotone_const : Monotone fun _ : ℝ≥0 ↦ (0 : ℝ)).monotoneOn Set.univ)
  have hBdec : IsContinuousSemimartingaleDecomposition 𝓕 P B B (fun _ _ ↦ (0 : ℝ)) :=
    { adapted := hB𝓕.adapted
      isContinuousLocalMartingale := hCovB.1
      adapted_variation := adapted_const 𝓕 (0 : ℝ)
      continuous_variation := .of_forall fun _ ↦ continuous_const
      zero_variation := .of_forall fun _ ↦ rfl
      hasLocallyFiniteVariation := hzeroVar
      indistinguishable := .of_forall fun _ _ ↦ by simp }
  have hCovSM : IsSemimartingaleCovariation 𝓕 P B B fun t _ ↦ (t : ℝ) :=
    ⟨B, fun _ _ ↦ (0 : ℝ), B, fun _ _ ↦ (0 : ℝ), hBdec, hBdec, hCovB.2⟩
  refine ⟨?_, ?_⟩
  · refine ⟨fun t ω ↦ (B t ω ^ 2 - t) / 2, fun t _ ↦ (t : ℝ),
      isSemimartingaleIntegral_brownian h𝓕 hB hB𝓕, hCovSM, ?_⟩
    refine ae_of_all P fun ω t ↦ ?_
    dsimp only
    ring
  · intro hM
    have h2Z_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ 2 * (B t ω ^ 2 / 2) := by
      filter_upwards [hB.cont] with ω hω
      fun_prop
    have hB2sub_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω * B t ω - (t : ℝ) := by
      filter_upwards [hB.cont] with ω hω
      exact (hω.mul hω).sub NNReal.continuous_coe
    have h2Z_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ 2 * (B t ω ^ 2 / 2) :=
      h2Z_cont.mono fun _ hω ↦ hω.isRightContinuous
    have hB2sub_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ B t ω * B t ω - (t : ℝ) :=
      hB2sub_cont.mono fun _ hω ↦ hω.isRightContinuous
    have h2Z : IsLocalMartingale 𝓕 P fun t ω ↦ 2 * (B t ω ^ 2 / 2) :=
      IsLocalMartingale.const_mul hM 2
    have hB2sub : IsLocalMartingale 𝓕 P fun t ω ↦ B t ω * B t ω - (t : ℝ) :=
      hCovB.2.isLocalMartingale
    have hsub : IsLocalMartingale 𝓕 P
        fun t ω ↦ 2 * (B t ω ^ 2 / 2) - (B t ω * B t ω - (t : ℝ)) :=
      IsLocalMartingale.sub h𝓕 h2Z hB2sub h2Z_rc hB2sub_rc
    have hT : IsLocalMartingale 𝓕 P fun t ω ↦ (t : ℝ) := by
      refine IsLocalMartingale.congr_indistinguishable h𝓕 hsub ?_
      refine ae_of_all P fun ω t ↦ ?_
      dsimp only
      ring
    have hTclm : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ (t : ℝ) :=
      { toIsLocalMartingale := hT
        continuous := ae_of_all P fun _ ↦ NNReal.continuous_coe }
    have hTvar : HasLocallyFiniteVariation P fun t ω ↦ (t : ℝ) :=
      ae_of_all P fun _ ↦ MonotoneOn.locallyBoundedVariationOn (s := Set.univ)
        (NNReal.coe_mono.monotoneOn Set.univ)
    have hae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ) = 0 :=
      (hasLocallyFiniteVariation_iff_ae_const h𝓕 hTclm).1 hTvar
    obtain ⟨ω, hω⟩ := hae.exists
    have h10 : (1 : ℝ) = 0 := by simpa using hω 1
    exact one_ne_zero h10

end Stratonovich

end Kallenberg.Internal.StochasticCalculus
