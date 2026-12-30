/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.ContinuousBracketAgreement
public import Kallenberg.Internal.Semimartingales.ContinuousSemimartingaleParts
public import Kallenberg.Internal.Semimartingales.IntegralChainRule
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralAlgebra
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralDefinition

/-! # Agreement with the integrals of Chapter 18

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.SemimartingaleIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

private lemma isLocalL2Martingale_of_continuous (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hM₀ : MemLp (M 0) 2 P) :
    IsLocalL2Martingale 𝓕 P M := by
  have hMcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω :=
    hM.continuous.mono fun _ h ↦ h.isCadlag
  have hjump : ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M s ω) t| ≤ 0 := by
    filter_upwards [hM.continuous] with ω hω t
    rw [Kallenberg.Internal.Feller.pathJump_eq_zero_of_continuousAt hω.continuousAt, abs_zero]
  have hcenter : IsLocalL2Martingale 𝓕 P (fun t ω ↦ M t ω - M 0 ω) :=
    isLocalL2Martingale_sub_initial_of_abs_pathJump_le h𝓕 hM.toIsLocalMartingale hMcad hjump
  have hconst : IsLocalL2Martingale 𝓕 P (fun _ ↦ M 0) :=
    (isLocalL2Martingale_const_iff (hM.stronglyAdapted 0).measurable).2 hM₀
  have hadd := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hcenter hconst).2 1 1
  convert hadd using 1
  ext t ω
  ring

private lemma isStochasticIntegral_of_l2MartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P)
    {M V I : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hV : IsStronglyPredictable 𝓕 V) (hI : IsL2MartingaleIntegral 𝓕 P M V I) :
    IsStochasticIntegral 𝓕 P M V I := by
  have hIdata := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕
    hI.isLocalL2Martingale hI.isLocalL2Martingale).1
  have hIcont : ∀ᵐ ω ∂P, Continuous fun t ↦ I t ω := by
    filter_upwards [hIdata.2.1, ae_pathJump_l2MartingaleIntegral h𝓕 hI,
      hM.continuous] with ω hIcad hjump hMc
    rw [continuous_iff_continuousAt]
    intro t
    apply Kallenberg.Internal.Feller.continuousAt_of_isCadlag_leftLim_eq hIcad
    have hMj : pathJump (fun s ↦ M s ω) t = 0 :=
      Kallenberg.Internal.Feller.pathJump_eq_zero_of_continuousAt hMc.continuousAt
    have hIj := hjump t
    rw [hMj, mul_zero, pathJump] at hIj
    exact (sub_eq_zero.mp hIj).symm
  have hIclm : IsContinuousLocalMartingale 𝓕 P I := ⟨hIdata.1, hIcont⟩
  obtain ⟨Q, hQ, hfin⟩ := hI.integrand.exists_lt_top
  have hQ18 : IsCovariation 𝓕 P M M Q :=
    (isPredictableCovariation_iff_isCovariation h𝓕 hM hM Q).1 hQ
  have hVM18 : IsMartingaleIntegrand 𝓕 P M V :=
    ((isMartingaleIntegrand_iff_and_stepProcess h𝓕 hM hQ18).1 V).2
      ⟨hV.isStronglyProgressive, hfin⟩
  refine ⟨hM, hVM18, hIclm, hI.zero, ?_⟩
  intro N C hN hC
  let N₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ N t ω - N 0 ω
  have hN₀ : IsContinuousLocalMartingale 𝓕 P N₀ := Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.sub_initial hN
  have hN₀zero : MemLp (N₀ 0) 2 P := by
    simp [N₀]
  have hN₀l2 : IsLocalL2Martingale 𝓕 P N₀ :=
    isLocalL2Martingale_of_continuous h𝓕 hN₀ hN₀zero
  have hC₀ : IsCovariation 𝓕 P M N₀ C :=
    isCovariation_comm.1
      ((isCovariation_sub_initial_iff h𝓕 hN hM).1.1 (isCovariation_comm.1 hC))
  have hC₀20 : IsPredictableCovariation 𝓕 P M N₀ C :=
    (isPredictableCovariation_iff_isCovariation h𝓕 hM hN₀ C).2 hC₀
  have hIcov₀ : IsCovariation 𝓕 P I N₀ (finiteVariationIntegral V C) :=
    (isPredictableCovariation_iff_isCovariation h𝓕 hIclm hN₀ _).1
      (hI.isPredictableCovariation N₀ C hN₀l2 hC₀20)
  exact isCovariation_comm.1
    ((isCovariation_sub_initial_iff h𝓕 hN hIclm).1.2 (isCovariation_comm.1 hIcov₀))

/-- [kallenberg2021], Theorem 20.2: for a continuous local martingale with square-integrable
initial value, the local `L²` integral agrees with the continuous stochastic integral. -/
theorem isL2MartingaleIntegral_iff_isStochasticIntegral (h𝓕 : 𝓕.IsCompleteFor P) {M V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hM₀ : MemLp (M 0) 2 P) (hV : IsStronglyPredictable 𝓕 V)
    (hVM : IsPredictableL2Integrand 𝓕 P M V) (I : ℝ≥0 → Ω → ℝ) :
    IsL2MartingaleIntegral 𝓕 P M V I ↔ IsStochasticIntegral 𝓕 P M V I := by
  have hMl2 : IsLocalL2Martingale 𝓕 P M := isLocalL2Martingale_of_continuous h𝓕 hM hM₀
  constructor
  · exact isStochasticIntegral_of_l2MartingaleIntegral h𝓕 hM hV
  · intro hI18
    obtain ⟨I', hI'⟩ := exists_isL2MartingaleIntegral h𝓕 hMl2 hVM
    have hI'18 : IsStochasticIntegral 𝓕 P M V I' :=
      isStochasticIntegral_of_l2MartingaleIntegral h𝓕 hM hV hI'
    exact IsL2MartingaleIntegral.congr h𝓕 hI' (.of_forall fun _ _ ↦ rfl)
      (.of_forall fun _ _ ↦ rfl) (isStochasticIntegral_unique h𝓕 hI18 hI'18).symm

private lemma isStochasticIntegral_of_sub_initial (h𝓕 : 𝓕.IsCompleteFor P)
    {M V I : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hI : IsStochasticIntegral 𝓕 P (fun t ω ↦ M t ω - M 0 ω) V I) :
    IsStochasticIntegral 𝓕 P M V I := by
  have hMc : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ M t ω - M 0 ω) := Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.sub_initial hM
  have hQ : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hM hM).1
  have hQ₀ : IsCovariation 𝓕 P (fun t ω ↦ M t ω - M 0 ω) (fun t ω ↦ M t ω - M 0 ω)
      (covariation 𝓕 P M M) := (isCovariation_sub_initial_iff h𝓕 hM hM).2.1 hQ
  have hmem : IsMartingaleIntegrand 𝓕 P M V := by
    have h := ((isMartingaleIntegrand_iff_and_stepProcess h𝓕 hMc hQ₀).1 V).1 hI.integrand
    exact ((isMartingaleIntegrand_iff_and_stepProcess h𝓕 hM hQ).1 V).2 h
  refine ⟨hM, hmem, hI.isContinuousLocalMartingale, hI.zero, ?_⟩
  intro N C hN hC
  exact hI.isCovariation N C hN ((isCovariation_sub_initial_iff h𝓕 hM hN).1.1 hC)

/-- [kallenberg2021], Theorem 20.4: for a continuous semimartingale and a locally bounded
predictable integrand, the predictable integral agrees with the continuous semimartingale integral.
-/
theorem isPredictableIntegral_iff_isSemimartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P) {X V : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (hV : IsLocallyBoundedPredictable 𝓕 P V) (Y : ℝ≥0 → Ω → ℝ) :
    IsPredictableIntegral 𝓕 P X V Y ↔ IsSemimartingaleIntegral 𝓕 P X V Y := by
  obtain ⟨M, A, hXdec⟩ := hX
  obtain ⟨V', hV'pred, hVV'⟩ := hV.isPredictableProcess
  have hV'proc : IsPredictableProcess 𝓕 P V' := ⟨V', hV'pred, Indistinguishable.refl P V'⟩
  have hV'LB : IsLocallyBoundedPredictable 𝓕 P V' :=
    IsLocallyBoundedPredictable.congr hV hV'proc (hVV'.mono fun _ h _ _ ↦ h _)
  let M₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ M t ω - M 0 ω
  have hM₀ : IsContinuousLocalMartingale 𝓕 P M₀ :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.sub_initial
      hXdec.isContinuousLocalMartingale
  have hM₀zero : MemLp (M₀ 0) 2 P := by simp [M₀]
  have hM₀l2 : IsLocalL2Martingale 𝓕 P M₀ :=
    isLocalL2Martingale_of_continuous h𝓕 hM₀ hM₀zero
  have hVM' : IsPredictableL2Integrand 𝓕 P M₀ V' :=
    isPredictableL2Integrand_of_isLocallyBoundedPredictable h𝓕 hM₀l2 hV'LB
  obtain ⟨I, hI20⟩ := exists_isL2MartingaleIntegral h𝓕 hM₀l2 hVM'
  have hI18center : IsStochasticIntegral 𝓕 P M₀ V' I :=
    (isL2MartingaleIntegral_iff_isStochasticIntegral h𝓕 hM₀ hM₀zero hV'pred hVM' I).1 hI20
  have hI18 : IsStochasticIntegral 𝓕 P M V' I := by
    apply isStochasticIntegral_of_sub_initial h𝓕 hXdec.isContinuousLocalMartingale
    simpa [M₀] using hI18center
  have hAV' : IsVariationIntegrand 𝓕 P A V' := by
    refine ⟨hV'pred.isStronglyProgressive, ?_⟩
    filter_upwards [ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hV'LB,
      hXdec.hasLocallyFiniteVariation, hXdec.continuous_variation] with ω hint hvar hcont
    intro t
    exact (hint (fun s ↦ A s ω) hvar hcont.isRightContinuous t).hasFiniteIntegral
  have hX20dec : IsSemimartingaleDecomposition 𝓕 P X M A :=
    { adapted := hXdec.adapted
      isLocalMartingale := hXdec.isContinuousLocalMartingale.toIsLocalMartingale
      isCadlag_martingale := hXdec.isContinuousLocalMartingale.continuous.mono fun _ h ↦ h.isCadlag
      adapted_variation := hXdec.adapted_variation
      isCadlag_variation := hXdec.continuous_variation.mono fun _ h ↦ h.isCadlag
      zero_variation := hXdec.zero_variation
      hasLocallyFiniteVariation := hXdec.hasLocallyFiniteVariation
      indistinguishable := hXdec.indistinguishable }
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ I t ω + finiteVariationIntegral V' A t ω
  have hPI' : IsPredictableIntegral 𝓕 P X V' W := by
    refine ⟨hV'LB, M, A, I, hX20dec, ?_, Indistinguishable.refl P W⟩
    simpa [M₀] using hI20
  have hPI : IsPredictableIntegral 𝓕 P X V W :=
    IsPredictableIntegral.congr h𝓕 hPI' (Indistinguishable.refl P X) hV.isPredictableProcess
      (hVV'.mono fun _ h t _ ↦ (h t).symm) (Indistinguishable.refl P W)
  have hSI' : IsSemimartingaleIntegral 𝓕 P X V' W := by
    refine ⟨M, A, V', I, hXdec, hI18, hAV', ?_, Indistinguishable.refl P W⟩
    filter_upwards with ω
    exact ae_of_all _ fun _ ↦ rfl
  have hSI : IsSemimartingaleIntegral 𝓕 P X V W := by
    apply IsSemimartingaleIntegral.congr_ae h𝓕 hXdec hSI'
    filter_upwards [hVV'] with ω hω
    exact ae_of_all _ fun s ↦ (hω s).symm
  constructor
  · intro hY
    have hYW : Indistinguishable P Y W :=
      (exists_isPredictableIntegral_and_unique h𝓕 ⟨M, A, hX20dec⟩ hV).2.1 Y W hY hPI
    exact IsSemimartingaleIntegral.congr h𝓕 hSI (Indistinguishable.refl P X) hYW.symm
  · intro hY
    have hYW : Indistinguishable P Y W := isSemimartingaleIntegral_unique h𝓕 hY hSI
    exact IsPredictableIntegral.congr h𝓕 hPI (Indistinguishable.refl P X) hV.isPredictableProcess
      (.of_forall fun _ _ _ ↦ rfl) hYW.symm

end Kallenberg.Internal.Semimartingales
