/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.MartingaleIntegrandClass
public import Kallenberg.Internal.Semimartingales.MartingaleIntegralExistence
public import Kallenberg.Internal.Semimartingales.IntegralBracketJumpIdentities
public import Kallenberg.Internal.Semimartingales.ContinuousCovariationIdentity
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralAlgebra
public import Kallenberg.Internal.StochasticCalculus.TimeChangeErrors
public import Kallenberg.Internal.Semimartingales.PathJumps

/-! # Agreement with the integral of Chapter 18

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.LocalMartingaleIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- For continuous local martingales, the optional covariation of Chapter 20 and the covariation of
Chapter 18 are the same relation. -/
theorem isOptionalCovariation_iff_isCovariation (h𝓕 : 𝓕.IsCompleteFor P)
    {M N : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hN : IsContinuousLocalMartingale 𝓕 P N) (C : ℝ≥0 → Ω → ℝ) :
    IsOptionalCovariation 𝓕 P M N C ↔ IsCovariation 𝓕 P M N C := by
  have hMdec : IsContinuousSemimartingaleDecomposition 𝓕 P M M 0 :=
    isContinuousSemimartingaleDecomposition_add_zero hM
  have hNdec : IsContinuousSemimartingaleDecomposition 𝓕 P N N 0 :=
    isContinuousSemimartingaleDecomposition_add_zero hN
  have hMsemi : IsContinuousSemimartingale 𝓕 P M := ⟨M, 0, hMdec⟩
  have hNsemi : IsContinuousSemimartingale 𝓕 P N := ⟨N, 0, hNdec⟩
  exact (isOptionalCovariation_iff_isSemimartingaleCovariation h𝓕 hMsemi hNsemi C).trans
    (isSemimartingaleCovariation_iff h𝓕 hMdec hNdec C)

/-- The integrand class of Chapter 20 is contained in that of Chapter 18 for a strongly predictable
integrand. -/
private lemma isMartingaleIntegrand_of_isPredictableMartingaleIntegrand
    (h𝓕 : 𝓕.IsCompleteFor P) {M V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hV : IsStronglyPredictable 𝓕 V)
    (h : IsPredictableMartingaleIntegrand 𝓕 P M V) : IsMartingaleIntegrand 𝓕 P M V := by
  let Q : ℝ≥0 → Ω → ℝ := covariation 𝓕 P M M
  have hQcov : IsCovariation 𝓕 P M M Q := (isCovariation_covariation h𝓕 hM hM).1
  have hQ : IsOptionalCovariation 𝓕 P M M Q :=
    (isOptionalCovariation_iff_isCovariation h𝓕 hM hM Q).2 hQcov
  refine ⟨hV.isStronglyProgressive, ?_⟩
  exact (isPredictableMartingaleIntegrand_iff_and_of_isLocallyBoundedPredictable
    h𝓕 hM.toIsLocalMartingale hQ V).2.2 h

/-- For a strongly predictable integrand, the integrand class of Chapter 18 is contained in that of
Chapter 20. -/
private lemma isPredictableMartingaleIntegrand_of_isMartingaleIntegrand
    (h𝓕 : 𝓕.IsCompleteFor P) {M V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hV : IsStronglyPredictable 𝓕 V)
    (h : IsMartingaleIntegrand 𝓕 P M V) : IsPredictableMartingaleIntegrand 𝓕 P M V := by
  let Q : ℝ≥0 → Ω → ℝ := covariation 𝓕 P M M
  have hQcov : IsCovariation 𝓕 P M M Q := (isCovariation_covariation h𝓕 hM hM).1
  have hQ : IsOptionalCovariation 𝓕 P M M Q :=
    (isOptionalCovariation_iff_isCovariation h𝓕 hM hM Q).2 hQcov
  let W : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω ↦
    increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω
  have hQad : Adapted 𝓕 Q :=
    (stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hQcov).adapted
  have hQmono : ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω := ae_monotone_covariation h𝓕 hM
  have hWprog : IsStronglyProgressive 𝓕 (fun s ω ↦ ‖V s ω‖ₑ ^ 2) :=
    isStronglyProgressive_enorm_sq hV.isStronglyProgressive
  have hW := adapted_increasingIntegral_and_continuous_of_lt_top h𝓕 hQad hQmono hQcov.continuous hWprog
  have hWad : Adapted 𝓕 W := hW.1
  have hWcont : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω := by
    filter_upwards [hW.2, h.lt_top] with ω hcont hfin
    exact hcont hfin
  let Wr : ℝ≥0 → Ω → ℝ := fun t ω ↦ (W t ω).toReal
  have hWr_ad : Adapted 𝓕 Wr := fun t ↦ (hWad t).ennreal_toReal
  have hWr_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ Wr t ω := by
    filter_upwards [hWcont, h.lt_top] with ω hcont hfin
    rw [continuous_iff_continuousAt]
    intro t
    exact ContinuousAt.comp (f := fun s ↦ W s ω) (g := ENNReal.toReal)
      (ENNReal.continuousAt_toReal (ne_of_lt (hfin t))) hcont.continuousAt
  obtain ⟨W', hW'ad, hW'cont, hWrW'⟩ :=
    exists_continuous_indistinguishable h𝓕 hWr_ad.stronglyAdapted hWr_cont
  have hW'0 : ∀ᵐ ω ∂P, W' 0 ω = 0 := by
    have hWr0 : ∀ ω, Wr 0 ω = 0 := by
      intro ω
      simp [Wr, W, increasingIntegral]
    filter_upwards [hWrW'] with ω hω
    rw [← hω 0, hWr0 ω]
  have hW_ofReal : ∀ᵐ ω ∂P, ∀ t, W t ω = ENNReal.ofReal (W' t ω) := by
    filter_upwards [hWrW', h.lt_top] with ω hω hfin t
    rw [← hω t]
    exact (ENNReal.ofReal_toReal (ne_of_lt (hfin t))).symm
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦
    debut {p : ℝ≥0 × Ω | (n : ℝ) ≤ W' p.1 p.2}
  have hρ : IsLocalizingSequence 𝓕 ρ P :=
    isLocalizingSequence_firstLevel h𝓕 hW'ad hW'cont
  refine ⟨⟨V, hV, .of_forall fun ω t ↦ rfl⟩, Q, hQ, ρ, hρ, fun n ↦ ?_⟩
  have hbound : ∀ᵐ ω ∂P,
      (⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ ρ n ω),
        increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω ^ (1 / 2 : ℝ)) ≤
        (n : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
    filter_upwards [hW'0, hW_ofReal] with ω h0 hOf
    refine iSup_le fun t ↦ iSup_le fun ht ↦ ?_
    have h0le : W' 0 ω ≤ (n : ℝ) := by rw [h0]; exact Nat.cast_nonneg n
    have hle : W' t ω ≤ (n : ℝ) :=
      le_of_le_firstLevel (Y := W') (hW'cont ω) h0le ht
    change W t ω ^ (1 / 2 : ℝ) ≤ (n : ℝ≥0∞) ^ (1 / 2 : ℝ)
    rw [hOf t, ← ENNReal.ofReal_natCast]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) (by norm_num)
  calc
    (∫⁻ ω, ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ ρ n ω),
        increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω ^ (1 / 2 : ℝ) ∂P) ≤
        ∫⁻ _ω : Ω, (n : ℝ≥0∞) ^ (1 / 2 : ℝ) ∂P := lintegral_mono_ae hbound
    _ < ∞ := by
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simp)

/-- [kallenberg2021], Theorem 20.13: for a continuous local martingale and a strongly predictable
integrand, the integrand classes and the stochastic integrals of Chapters 18 and 20 agree. -/
theorem isLocalMartingaleIntegral_iff_isStochasticIntegral (h𝓕 : 𝓕.IsCompleteFor P)
    {M V : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hV : IsStronglyPredictable 𝓕 V) :
    (IsPredictableMartingaleIntegrand 𝓕 P M V ↔ IsMartingaleIntegrand 𝓕 P M V) ∧
      ∀ I : ℝ≥0 → Ω → ℝ, IsLocalMartingaleIntegral 𝓕 P M V I ↔ IsStochasticIntegral 𝓕 P M V I := by
  have hclass : IsPredictableMartingaleIntegrand 𝓕 P M V ↔ IsMartingaleIntegrand 𝓕 P M V :=
    ⟨isMartingaleIntegrand_of_isPredictableMartingaleIntegrand h𝓕 hM hV,
      isPredictableMartingaleIntegrand_of_isMartingaleIntegrand h𝓕 hM hV⟩
  refine ⟨hclass, ?_⟩
  have hforward : ∀ I : ℝ≥0 → Ω → ℝ,
      IsLocalMartingaleIntegral 𝓕 P M V I → IsStochasticIntegral 𝓕 P M V I := by
    intro I hI
    have hIcont : ∀ᵐ ω ∂P, Continuous fun t ↦ I t ω := by
      filter_upwards [hI.isCadlag, hM.continuous, ae_pathJump_localMartingaleIntegral h𝓕 hI]
        with ω hIc hMc hj
      refine continuous_of_isCadlag_of_pathJump_eq_zero hIc fun t ↦ ?_
      rw [hj t]
      have hleft : Function.leftLim (fun s ↦ M s ω) t = M t ω :=
        (hMc.continuousAt.continuousWithinAt).leftLim_eq
      simp [pathJump, hleft]
    have hIclm : IsContinuousLocalMartingale 𝓕 P I := ⟨hI.isLocalMartingale, hIcont⟩
    refine
      { integrator := hM
        integrand := hclass.1 hI.integrand
        isContinuousLocalMartingale := hIclm
        zero := hI.zero
        isCovariation := ?_ }
    intro N C hN hC
    have hCopt : IsOptionalCovariation 𝓕 P M N C :=
      (isOptionalCovariation_iff_isCovariation h𝓕 hM hN C).2 hC
    have hNcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ N t ω :=
      hN.continuous.mono fun ω h ↦ h.isCadlag
    exact (isOptionalCovariation_iff_isCovariation h𝓕 hIclm hN _).1
      (hI.isOptionalCovariation N C hN.toIsLocalMartingale hNcad hCopt)
  intro I
  refine ⟨hforward I, fun hI ↦ ?_⟩
  have hV20 : IsPredictableMartingaleIntegrand 𝓕 P M V := hclass.2 hI.integrand
  obtain ⟨J, hJ⟩ := exists_isLocalMartingaleIntegral h𝓕 hM.toIsLocalMartingale
    (hM.continuous.mono fun ω h ↦ h.isCadlag) hV20
  have hJ18 : IsStochasticIntegral 𝓕 P M V J := hforward J hJ
  exact Kallenberg.Internal.Semimartingales.IsLocalMartingaleIntegral.congr_integral h𝓕 hJ
    (isStochasticIntegral_unique h𝓕 hJ18 hI)

end Kallenberg.Internal.Semimartingales
