/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.PredictableTimes
public import Kallenberg.Compensator.PredictableCriteria
public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.BasicCovariationChecks
public import Kallenberg.Internal.StochasticCalculus.FiniteVariationMartingales
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.Zero

/-! # For continuous local martingales the two covariations agree

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.PredictableCovariation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], start of Chapter 20: for continuous local martingales, the predictable
covariation `⟨M, N⟩` and the optional covariation `[M, N]` are the same relation. -/
theorem isPredictableCovariation_iff_isCovariation (h𝓕 : 𝓕.IsCompleteFor P) {M N : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N) (V : ℝ≥0 → Ω → ℝ) :
    IsPredictableCovariation 𝓕 P M N V ↔ IsCovariation 𝓕 P M N V := by
  constructor
  · intro hV
    let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ M t ω * N t ω
    let L : ℝ≥0 → Ω → ℝ := fun t ω ↦ X t ω - V t ω
    have hX_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := by
      filter_upwards [hM.continuous, hN.continuous] with ω hMω hNω
      exact hMω.mul hNω
    have hX_ad : StronglyAdapted 𝓕 X := hM.stronglyAdapted.mul hN.stronglyAdapted
    have hL_mart : IsLocalMartingale 𝓕 P L := by
      simpa only [L, X] using hV.isLocalMartingale
    have hL_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ L t ω := by
      filter_upwards [hX_cont, hV.isCadlag_compensator] with ω hXω hVω
      exact hXω.isRightContinuous.sub hVω.isRightContinuous
    obtain ⟨⟨L', -, hL'_rc, hLL'⟩, -⟩ :=
      exists_isRightContinuous_indistinguishable h𝓕 hL_mart.stronglyAdapted.adapted hL_rc
    obtain ⟨Xc, hXc_ad, hXc_cont, hXXc⟩ := exists_continuous_indistinguishable h𝓕 hX_ad hX_cont
    have hXc_pred : IsStronglyPredictable 𝓕 Xc :=
      isStronglyPredictable_of_isLeftContinuous hXc_ad fun ω ↦ (hXc_cont ω).isLeftContinuous
    obtain ⟨V', hV'_pred, hVV'⟩ := hV.isPredictableProcess
    have hXV'_pred : IsStronglyPredictable 𝓕 (fun t ω ↦ Xc t ω - V' t ω) := by
      change StronglyMeasurable[𝓕.predictable] (Function.uncurry Xc - Function.uncurry V')
      exact hXc_pred.sub hV'_pred
    have hLXV' : Indistinguishable P L (fun t ω ↦ Xc t ω - V' t ω) := by
      filter_upwards [hXXc, hVV'] with ω hXω hVω
      intro t
      simp only [L]
      rw [hXω t, hVω t]
    have hL'XV' : Indistinguishable P L' (fun t ω ↦ Xc t ω - V' t ω) := hLL'.symm.trans hLXV'
    have hL'_pred : IsStronglyPredictable 𝓕 L' :=
      isStronglyPredictable_of_indistinguishable h𝓕 hXV'_pred hL'XV' hL'_rc
    have hL'_mart : IsLocalMartingale 𝓕 P L' :=
      IsLocalMartingale.congr_indistinguishable h𝓕 hL_mart hLL'
    have hL'_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ L' t ω :=
      ae_continuous_of_isStronglyPredictable h𝓕 hL'_mart (Eventually.of_forall hL'_rc) hL'_pred
    have hL_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ L t ω := by
      filter_upwards [hLL', hL'_cont] with ω hω hc
      exact hc.congr fun t ↦ (hω t).symm
    have hV_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω := by
      filter_upwards [hX_cont, hL_cont] with ω hXω hLω
      have hfun : (fun t ↦ V t ω) = fun t ↦ X t ω - L t ω := by
        funext t
        simp only [L]
        ring
      rw [hfun]
      exact hXω.sub hLω
    exact ⟨hV_cont, hV.zero, hV.hasLocallyIntegrableVariation.hasLocallyFiniteVariation,
      hV.isLocalMartingale⟩
  · intro hV
    have hV_ad : StronglyAdapted 𝓕 V :=
      stronglyAdapted_of_isCovariation hM.stronglyAdapted hN.stronglyAdapted hV
    obtain ⟨W, hW_ad, hW_reg, hVW⟩ := exists_continuous_indistinguishable_of_ae h𝓕 hV_ad hV.continuous
      (p := fun x ↦ LocallyBoundedVariationOn x Set.univ ∧ x 0 = 0)
      ⟨locallyBoundedVariationOn_zero, rfl⟩ (by
        filter_upwards [hV.hasLocallyFiniteVariation, hV.zero] with ω hlfv hzero
        exact ⟨hlfv, hzero⟩)
    have hW_cont : ∀ ω, Continuous fun t ↦ W t ω := fun ω ↦ (hW_reg ω).1
    have hW_lbv : ∀ ω, LocallyBoundedVariationOn (fun t ↦ W t ω) Set.univ := fun ω ↦ (hW_reg ω).2.1
    have hW_zero : ∀ ω, W 0 ω = 0 := fun ω ↦ (hW_reg ω).2.2
    have hW_pred : IsStronglyPredictable 𝓕 W :=
      isStronglyPredictable_of_isLeftContinuous hW_ad fun ω ↦ (hW_cont ω).isLeftContinuous
    let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ pathVariation (fun s ↦ W s ω) t
    have hY_ad : Adapted 𝓕 Y := adapted_pathVariation hW_ad.adapted fun ω ↦ (hW_cont ω).isRightContinuous
    have hY_strong : StronglyAdapted 𝓕 Y := hY_ad.stronglyAdapted
    have hY_cont : ∀ ω, Continuous fun t ↦ Y t ω :=
      fun ω ↦ continuous_pathVariation (hW_lbv ω) (hW_cont ω)
    let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ debut {p : ℝ≥0 × Ω | (n : ℝ) ≤ Y p.1 p.2} ω
    have hτ : IsLocalizingSequence 𝓕 τ P :=
      isLocalizingSequence_firstLevel h𝓕 hY_strong hY_cont
    refine ⟨?_, ⟨W, hW_pred, hVW⟩, ?_, hV.zero, ?_, hV.isLocalMartingale⟩
    · filter_upwards [hM.continuous, hN.continuous] with ω hMω hNω
      exact (hMω.mul hNω).isCadlag
    · filter_upwards [hV.continuous] with ω hω
      exact hω.isCadlag
    · refine ⟨hV.hasLocallyFiniteVariation, τ, hτ, fun n ↦ ?_⟩
      have hbound : ∀ᵐ ω ∂P,
          eVariationOn (fun t ↦ stoppedProcess V (τ n) t ω) Set.univ ≤ ENNReal.ofReal (n : ℝ) := by
        filter_upwards [hVW] with ω hω
        have h0Y : Y 0 ω = 0 := pathVariation_zero _
        have hcW : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ n ω → pathVariation (fun s ↦ W s ω) t ≤ (n : ℝ) := by
          intro t ht
          exact le_of_le_firstLevel (Y := Y) (hY_cont ω) (by rw [h0Y]; exact Nat.cast_nonneg n) ht
        have hbW : eVariationOn (fun t ↦ stoppedProcess W (τ n) t ω - W 0 ω) Set.univ ≤
            ENNReal.ofReal (n : ℝ) :=
          eVariationOn_stoppedProcess_sub_le (M := W) (τ := τ n) (ω := ω) (c := n) (hW_lbv ω) hcW
        have hfun : (fun t ↦ stoppedProcess V (τ n) t ω) =
            fun t ↦ stoppedProcess W (τ n) t ω - W 0 ω := by
          funext t
          simp only [stoppedProcess]
          rw [hω (min (t : WithTop ℝ≥0) (τ n ω)).untopA, hW_zero ω, sub_zero]
        rw [hfun]
        exact hbW
      refine lt_of_le_of_lt (lintegral_mono_ae hbound) ?_
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top

end Kallenberg.Internal.Semimartingales
