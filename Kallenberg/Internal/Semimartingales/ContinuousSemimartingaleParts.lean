/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.SignedCompensatorTheory
public import Kallenberg.Internal.Semimartingales.LocalMeanSquareMartingales
public import Kallenberg.Internal.Semimartingales.PathJumps

/-! # Continuous semimartingales of Chapter 18

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.SemimartingaleIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

section Paths

/-- If a continuous path is the sum of two càdlàg paths, then the jumps of the summands are
opposite, so each is bounded by one plus the other. -/
private lemma abs_pathJump_le_add_one_of_eq_add_of_continuous {X M A : ℝ≥0 → ℝ}
    (hM : IsCadlag M) (hA : IsCadlag A) (hX : Continuous X) (hXMA : ∀ t, X t = M t + A t) :
    ∀ t : ℝ≥0, |pathJump A t| ≤ 1 + |pathJump M t| := by
  intro t
  have hXj : pathJump X t = 0 :=
    Kallenberg.Internal.Feller.pathJump_eq_zero_of_continuousAt hX.continuousAt
  have hadd : pathJump X t = pathJump M t + pathJump A t := by
    have hfun : X = fun r ↦ M r + A r := funext hXMA
    rw [hfun]
    exact pathJump_add_of_isCadlag hM hA t
  have hAeq : pathJump A t = - pathJump M t := by
    linarith
  rw [hAeq, abs_neg]
  linarith [abs_nonneg (pathJump M t)]

end Paths

section Decomposition

/-- An adapted, a.s. càdlàg process of locally finite variation which is the variation part in a
càdlàg decomposition of an a.s. continuous process has locally integrable variation. -/
private lemma hasLocallyIntegrableVariation_of_continuous_sum (h𝓕 : 𝓕.IsCompleteFor P)
    {X M A : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hMcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω)
    (hAad : Adapted 𝓕 A) (hAcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω)
    (hAvar : HasLocallyFiniteVariation P A)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    (hXMA : Indistinguishable P X fun t ω ↦ M t ω + A t ω) :
    HasLocallyIntegrableVariation 𝓕 P A := by
  refine hasLocallyIntegrableVariation_of_abs_pathJump_le h𝓕 hAad hAcad hAvar hM hMcad
    (ρ := fun _ _ ↦ ⊤) (isLocalizingSequence_const_top 𝓕 P) (C := fun _ ↦ 1) ?_
  filter_upwards [hMcad, hAcad, hXc, hXMA] with ω hMω hAω hXω hXMAω
  have hjump := abs_pathJump_le_add_one_of_eq_add_of_continuous hMω hAω hXω hXMAω
  intro n t _ _
  simpa using hjump t

/-- Used for [kallenberg2021], start of Chapter 20: a semimartingale with almost surely continuous
paths admits a Chapter 18 decomposition into a continuous local martingale and an adapted continuous
process of locally finite variation. -/
theorem exists_isContinuousSemimartingaleDecomposition_of_continuous (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) :
    ∃ M A : ℝ≥0 → Ω → ℝ, IsContinuousSemimartingaleDecomposition 𝓕 P X M A := by
  obtain ⟨M, A, hD⟩ := hX
  have hA_liv : HasLocallyIntegrableVariation 𝓕 P A :=
    hasLocallyIntegrableVariation_of_continuous_sum h𝓕 hD.isLocalMartingale hD.isCadlag_martingale
      hD.adapted_variation hD.isCadlag_variation hD.hasLocallyFiniteVariation hXc hD.indistinguishable
  obtain ⟨Â, hB⟩ := (exists_isSignedCompensator_and_unique h𝓕).1 A hD.adapted_variation
    hD.isCadlag_variation hA_liv
  let Mhat : ℝ≥0 → Ω → ℝ := fun t ω ↦ M t ω + (A t ω - Â t ω)
  obtain ⟨Â', hÂ'_pred, hÂÂ'⟩ := hB.isPredictableProcess
  have hÂ_strongAd : StronglyAdapted 𝓕 Â :=
    stronglyAdapted_of_indistinguishable h𝓕 (IsStronglyPredictable.stronglyAdapted hÂ'_pred) hÂÂ'.symm
  have hÂ_ad : Adapted 𝓕 Â := fun t ↦ (hÂ_strongAd t).measurable
  have hM_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω :=
    hD.isCadlag_martingale.mono fun ω hω ↦ hω.isRightContinuous
  have hA_sub_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A t ω - Â t ω := by
    filter_upwards [hD.isCadlag_variation, hB.isCadlag_compensator] with ω h1 h2
    exact h1.isRightContinuous.fun_sub h2.isRightContinuous
  have hMhat_lm : IsLocalMartingale 𝓕 P Mhat :=
    IsLocalMartingale.add h𝓕 hD.isLocalMartingale hB.isLocalMartingale hM_rc hA_sub_rc
  have hMhat_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Mhat t ω := by
    filter_upwards [hM_rc, hD.isCadlag_variation, hB.isCadlag_compensator] with ω hM' hA' hÂ'
    exact hM'.fun_add (hA'.isRightContinuous.fun_sub hÂ'.isRightContinuous)
  obtain ⟨Xc, hXc_strAd, hXc_cont, hXXc⟩ :=
    exists_continuous_indistinguishable h𝓕 hD.adapted.stronglyAdapted hXc
  have hXc_pred : IsStronglyPredictable 𝓕 Xc :=
    isStronglyPredictable_of_isLeftContinuous hXc_strAd fun ω ↦ (hXc_cont ω).isLeftContinuous
  let P' : ℝ≥0 → Ω → ℝ := fun t ω ↦ Xc t ω - Â' t ω
  have hP'_pred : IsStronglyPredictable 𝓕 P' :=
    Kallenberg.Internal.Compensator.isStronglyPredictable_sub hXc_pred hÂ'_pred
  have hMhat_P' : Indistinguishable P Mhat P' := by
    filter_upwards [hD.indistinguishable, hXXc, hÂÂ'] with ω hXMA hXXcω hÂω
    intro t
    simp only [Mhat, P']
    have h1 : M t ω + (A t ω - Â t ω) = (M t ω + A t ω) - Â t ω := by ring
    rw [h1, ← hXMA t, hXXcω t, hÂω t]
  obtain ⟨⟨Mhat', _, hMhat'_rc, hMhat_Mhat'⟩, -⟩ :=
    exists_isRightContinuous_indistinguishable h𝓕 hMhat_lm.stronglyAdapted.adapted hMhat_rc
  have hMhat'_lm : IsLocalMartingale 𝓕 P Mhat' :=
    IsLocalMartingale.congr_indistinguishable h𝓕 hMhat_lm hMhat_Mhat'
  have hMhat'_P' : Indistinguishable P Mhat' P' := hMhat_Mhat'.symm.trans hMhat_P'
  have hMhat'_pred : IsStronglyPredictable 𝓕 Mhat' :=
    isStronglyPredictable_of_indistinguishable h𝓕 hP'_pred hMhat'_P' hMhat'_rc
  have hMhat'_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ Mhat' t ω :=
    ae_continuous_of_isStronglyPredictable h𝓕 hMhat'_lm
      (Eventually.of_forall hMhat'_rc) hMhat'_pred
  have hMhat_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ Mhat t ω := by
    filter_upwards [hMhat_Mhat', hMhat'_cont] with ω hω hc
    have hfun : (fun t ↦ Mhat t ω) = fun t ↦ Mhat' t ω := funext fun t ↦ hω t
    rw [hfun]
    exact hc
  have hMhatÂ_X : Indistinguishable P (fun t ω ↦ Mhat t ω + Â t ω) X := by
    filter_upwards [hD.indistinguishable] with ω hω
    intro t
    have h := hω t
    simp only [Mhat]
    rw [show M t ω + (A t ω - Â t ω) + Â t ω = M t ω + A t ω by ring, ← h]
  have hÂ_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ Â t ω := by
    filter_upwards [hXc, hMhat_cont, hMhatÂ_X] with ω hXω hMω hMÂω
    have hfun : (fun t ↦ Â t ω) = fun t ↦ X t ω - Mhat t ω := by
      funext t
      have h := hMÂω t
      linarith
    rw [hfun]
    exact hXω.sub hMω
  refine ⟨Mhat, Â, ?_⟩
  refine
    { adapted := hD.adapted
      isContinuousLocalMartingale := { toIsLocalMartingale := hMhat_lm, continuous := hMhat_cont }
      adapted_variation := hÂ_ad
      continuous_variation := hÂ_cont
      zero_variation := hB.zero
      hasLocallyFiniteVariation := hB.hasLocallyIntegrableVariation.hasLocallyFiniteVariation
      indistinguishable := hMhatÂ_X.symm }

/-- Check of `IsContinuousSemimartingale`: the continuous semi-martingales of Chapter 18 are the
semi-martingales with almost surely continuous paths. -/
theorem isContinuousSemimartingale_iff_isSemimartingale (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} :
    IsContinuousSemimartingale 𝓕 P X ↔ IsSemimartingale 𝓕 P X ∧ ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := by
  constructor
  · rintro ⟨M, A, hD⟩
    have hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := by
      filter_upwards [hD.isContinuousLocalMartingale.continuous, hD.continuous_variation,
        hD.indistinguishable] with ω hM hA hMA
      have hfun : (fun t ↦ X t ω) = fun t ↦ M t ω + A t ω := funext hMA
      rw [hfun]
      exact hM.add hA
    refine ⟨?_, hXc⟩
    refine ⟨M, A, ?_⟩
    refine
      { adapted := hD.adapted
        isLocalMartingale := hD.isContinuousLocalMartingale.toIsLocalMartingale
        isCadlag_martingale := by
          filter_upwards [hD.isContinuousLocalMartingale.continuous] with ω hω
          exact hω.isCadlag
        adapted_variation := hD.adapted_variation
        isCadlag_variation := by
          filter_upwards [hD.continuous_variation] with ω hω
          exact hω.isCadlag
        zero_variation := hD.zero_variation
        hasLocallyFiniteVariation := hD.hasLocallyFiniteVariation
        indistinguishable := hD.indistinguishable }
  · rintro ⟨hS, hXc⟩
    exact exists_isContinuousSemimartingaleDecomposition_of_continuous h𝓕 hS hXc

end Decomposition

end Kallenberg.Internal.Semimartingales
