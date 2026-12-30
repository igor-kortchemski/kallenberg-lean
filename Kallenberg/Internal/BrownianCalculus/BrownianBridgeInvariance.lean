/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.BrownianBridgeImproperIntegral
public import Kallenberg.Internal.BrownianCalculus.IsonormalTerminalValues
public import Kallenberg.Internal.Brownian.BrownianMotion
public import Kallenberg.Internal.Supplements.BrownianBridge
public import Kallenberg.Internal.BrownianCalculus.IdentityPath

/-! # Auxiliary results: invariance of the Brownian bridge, with improper integrals

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Invariance`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.StochasticCalculus
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.BrownianCalculus

section Version

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- A pre-Brownian bridge vanishes almost surely at the times `0` and `1`. -/
private lemma ae_eq_zero_of_isPreBrownianBridgeReal {X : I → Ω → ℝ}
    (hX : IsPreBrownianBridgeReal X P) {t : I} (ht : t = 0 ∨ t = 1) : ∀ᵐ ω ∂P, X t ω = 0 := by
  have hG := hX.isGaussianProcess.hasGaussianLaw_eval t
  have hvar : Var[X t; P] = 0 := by
    rw [← covariance_self hG.aemeasurable, hX.covariance_eval]
    rcases ht with rfl | rfl <;> simp
  filter_upwards [ae_eq_integral_of_variance_eq_zero hG.memLp_two hvar] with ω hω
  rw [hω, hX.integral_eval]

/-- [kallenberg2021], after Theorem 14.5: a pre-Brownian bridge has a version that is a Brownian
bridge. -/
theorem exists_isBrownianBridgeReal_version {X : I → Ω → ℝ} (hX : IsPreBrownianBridgeReal X P) :
    ∃ Y : I → Ω → ℝ, IsBrownianBridgeReal Y P ∧ ∀ t, Y t =ᵐ[P] X t := by
  have hpre := (Kallenberg.Internal.Supplements.isPreBrownianReal_of_isPreBrownianBridgeReal hX).1
  obtain ⟨W, -, hWX, hWh⟩ := Kallenberg.Internal.Brownian.exists_holder_version hpre 0
  have hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω := fun ω ↦
    Kallenberg.Internal.Brownian.continuous_of_forall_holderOnWith (p := 1 / 8) (by norm_num)
      (hWh ω (1 / 8) (by norm_num) (by norm_num))
  have hW : IsBrownianReal W P := ⟨hpre.congr fun t ↦ (hWX t).symm, ae_of_all P hWc⟩
  refine ⟨_, (Kallenberg.Internal.Supplements.isBrownianBridgeReal_of_isBrownianReal hW).1, fun t ↦ ?_⟩
  by_cases ht : t = 0 ∨ t = 1
  · filter_upwards [ae_eq_zero_of_isPreBrownianBridgeReal hX ht] with ω hω
    rw [hω, ite_eq_left ht]
  · have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h ↦ ht (Or.inr (Subtype.ext h))
    have hne : (1 : ℝ) - t ≠ 0 := (sub_pos.2 ht1).ne'
    filter_upwards [hWX (unitInterval.toNNReal t / unitInterval.toNNReal (unitInterval.symm t))] with ω hω
    have hr : ((unitInterval.toNNReal t / unitInterval.toNNReal (unitInterval.symm t) : ℝ≥0) : ℝ) = t / (1 - t) := by
      rw [NNReal.coe_div, unitInterval.coe_toNNReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    have hd : unitInterval.divOneAdd (unitInterval.toNNReal t / unitInterval.toNNReal (unitInterval.symm t)) = t := by
      refine Subtype.ext ?_
      change ((_ : ℝ≥0) : ℝ) / (1 + ((_ : ℝ≥0) : ℝ)) = t
      rw [hr]
      field_simp
      ring
    rw [ite_eq_right ht, hω, hd, hr, ← mul_assoc]
    have h1 : (1 - (t : ℝ)) * (1 + t / (1 - t)) = 1 := by
      field_simp
      ring
    rw [h1, one_mul]

end Version

section Bracket

/-! ### The path `t ∧ 1` -/

private lemma monotone_min_one : Monotone fun s : ℝ≥0 ↦ ((min s 1 : ℝ≥0) : ℝ) :=
  fun _ _ hab ↦ NNReal.coe_mono (min_le_min_right 1 hab)

private lemma isRightContinuous_min_one : IsRightContinuous fun s : ℝ≥0 ↦ ((min s 1 : ℝ≥0) : ℝ) :=
  (by fun_prop : Continuous fun s : ℝ≥0 ↦ ((min s 1 : ℝ≥0) : ℝ)).isRightContinuous

/-- The Stieltjes integral along the path `t ∧ 1` is a Lebesgue integral. -/
private lemma pathIntegral_min_one (v : ℝ≥0 → ℝ) (t : ℝ≥0) :
    pathIntegral v (fun s : ℝ≥0 ↦ ((min s 1 : ℝ≥0) : ℝ)) t = ∫ s in Set.Ioc 0 (min t 1), v s ∂lebesgueNNReal := by
  rw [((pathIntegral_spec (locallyBoundedVariationOn_of_monotone monotone_min_one)
    isRightContinuous_min_one).2.2.2 monotone_min_one).2 v t, pathMeasure_min_one,
    Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Iic]

end Bracket

section Bridge

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- An integral `J = ∫ W dB`, for `[B]_t = t ∧ 1`, is up to indistinguishability a stochastic
integral of a progressive process that agrees with `W` almost everywhere on `(0, 1]`. -/
private lemma exists_isStochasticIntegral_of_isSemimartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P) {B W J : ℝ≥0 → Ω → ℝ}
    (hB : IsContinuousLocalMartingale 𝓕 P B) (hBB : IsCovariation 𝓕 P B B fun t _ ↦ ((min t 1 : ℝ≥0) : ℝ))
    (hJ : IsSemimartingaleIntegral 𝓕 P B W J) :
    ∃ M U N : ℝ≥0 → Ω → ℝ, Indistinguishable P B M ∧ IsStochasticIntegral 𝓕 P M U N ∧ Indistinguishable P J N ∧
      ∀ᵐ ω ∂P, ∀ᵐ s ∂lebesgueNNReal.restrict (Set.Ioc 0 1), W s ω = U s ω := by
  obtain ⟨M, A, U, N, hdec, hN, -, hWU, hJN⟩ := hJ
  have hself : IsContinuousSemimartingaleDecomposition 𝓕 P B B (fun _ _ ↦ (0 : ℝ)) :=
    { adapted := hB.stronglyAdapted.adapted
      isContinuousLocalMartingale := hB
      adapted_variation := fun _ ↦ measurable_const
      continuous_variation := .of_forall fun _ ↦ continuous_const
      zero_variation := .of_forall fun _ ↦ rfl
      hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero
      indistinguishable := .of_forall fun _ _ ↦ (add_zero _).symm }
  obtain ⟨hBM, h0A⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hself hdec
  have hMM : IsCovariation 𝓕 P M M fun t _ ↦ ((min t 1 : ℝ≥0) : ℝ) :=
    IsCovariation.congr h𝓕 hBB hBM hBM (Indistinguishable.refl P _)
  refine ⟨M, U, N, hBM, hN, ?_, ?_⟩
  · filter_upwards [hJN, finiteVariationIntegral_congr_of_indistinguishable (V := U) h0A] with ω h1 h2 t
    rw [h1 t, ← h2 t, finiteVariationIntegral_zero_right, add_zero]
  · filter_upwards [hWU, (isCovariation_covariation h𝓕 hdec.isContinuousLocalMartingale
      hdec.isContinuousLocalMartingale).2 _ hMM] with ω h1 h2
    have h3 : (fun t ↦ covariation 𝓕 P M M t ω) = fun s : ℝ≥0 ↦ ((min s 1 : ℝ≥0) : ℝ) :=
      funext fun t ↦ (h2 t).symm
    rw [integratorMeasure, h3, pathMeasure_min_one] at h1
    exact ae_mono ((Measure.restrict_mono (fun s hs ↦ hs.2) le_rfl).trans (Measure.le_add_right le_rfl)) h1

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Almost every path of a predictable process with finite square integrals on `(0, 1]` is in `L²`.
-/
private lemma ae_memLp_two_of_lintegral_lt_top {V : ℝ≥0 → Ω → ℝ} (hV : IsStronglyPredictable 𝓕 V)
    (hV2 : ∀ᵐ ω ∂P, ∫⁻ r in Set.Ioc 0 1, ‖V r ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞) :
    ∀ᵐ ω ∂P, MemLp (fun r ↦ V r ω) 2 (lebesgueNNReal.restrict (Set.Ioc 0 1)) := by
  filter_upwards [hV2] with ω hω
  have hm : Measurable fun r ↦ V r ω := measurable_section_of_isStronglyProgressive hV.isStronglyProgressive ω
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simpa only [enorm_pow] using hω

/-- [kallenberg2021], Theorem 19.9 (ii): let `X` be an `𝓕`-Brownian bridge and `V t`, `t ∈ [0, 1]`,
predictable processes with `∫_0^1 V^t = t` and `∫_0^1 V^s V^t = s ∧ t` almost surely, for all
`s, t`. Then the improper integrals `Y_t = ∫_0^1 V^t dX`, limits in probability at the time `1`,
exist, and `Y` is a version of a Brownian bridge. -/
theorem exists_isBrownianBridgeReal_isImproperIntegral (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsFiltrationBrownianBridge 𝓕 P X) {V : I → ℝ≥0 → Ω → ℝ} (hV : ∀ t, IsStronglyPredictable 𝓕 (V t))
    (hV2 : ∀ t, ∀ᵐ ω ∂P, ∫⁻ r in Set.Ioc 0 1, ‖V t r ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞)
    (hmean : ∀ t : I, ∀ᵐ ω ∂P, ∫ r in Set.Ioc 0 1, V t r ω ∂lebesgueNNReal = t)
    (hinner : ∀ s t : I, ∀ᵐ ω ∂P, ∫ r in Set.Ioc 0 1, V s r ω * V t r ω ∂lebesgueNNReal = min (s : ℝ) t) :
    ∃ Y : I → Ω → ℝ, IsBrownianBridgeReal Y P ∧ ∀ t, IsImproperIntegral 𝓕 P 1 X (V t) (Y t) := by
  obtain ⟨B, A, hdec, -, hBB, -, -⟩ :=
    exists_isContinuousSemimartingaleDecomposition_of_isFiltrationBrownianBridge h𝓕 hX
  have hLp (t : I) := ae_memLp_two_of_lintegral_lt_top (hV t) (hV2 t)
  -- the hypotheses of the lemma on the improper integral
  have hE (t : I) : ∀ᵐ ω ∂P, ∫⁻ r in Set.Ioc 0 1, ‖V t r ω‖ₑ ^ 2 ∂lebesgueNNReal = ENNReal.ofReal t := by
    filter_upwards [hLp t, hinner t t] with ω h1 h2
    rw [min_self] at h2
    have h3 : Integrable (fun r ↦ V t r ω * V t r ω) (lebesgueNNReal.restrict (Set.Ioc 0 1)) := h1.integrable_mul h1
    rw [← h2, ofReal_integral_eq_lintegral_ofReal h3 (ae_of_all _ fun r ↦ mul_self_nonneg (V t r ω))]
    refine lintegral_congr fun r ↦ ?_
    rw [← enorm_pow, Real.enorm_of_nonneg (sq_nonneg _), sq]
  have hcond (t : I) : ∀ᵐ ω ∂P,
      P⁻[fun ω ↦ ∫⁻ r in Set.Ioc 0 1, ‖V t r ω‖ₑ ^ 2 ∂lebesgueNNReal | 𝓕 0] ω < ∞ := by
    refine condLExp_lt_top ?_
    rw [lintegral_congr_ae (hE t), lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_ne_top
  have hmeas (t : I) : AEStronglyMeasurable[𝓕 0] (fun ω ↦ ∫ r in Set.Ioc 0 1, V t r ω ∂lebesgueNNReal) P :=
    ⟨fun _ ↦ (t : ℝ), stronglyMeasurable_const, hmean t⟩
  choose J hJ hJX using fun t ↦
    exists_isImproperIntegral_of_isFiltrationBrownianBridge h𝓕 hX hdec (hV t) (hcond t) (hmeas t)
  choose M U N hBM hN hJN hWU using fun t ↦
    exists_isStochasticIntegral_of_isSemimartingaleIntegral h𝓕 hdec.isContinuousLocalMartingale hBB (hJ t)
  -- the covariations at the time `1`
  let C : I → I → ℝ≥0 → Ω → ℝ := fun s t ↦
    finiteVariationIntegral (fun r ω ↦ U s r ω * U t r ω) fun r _ ↦ ((min r 1 : ℝ≥0) : ℝ)
  have hC (s t : I) : IsCovariation 𝓕 P (N s) (N t) (C s t) :=
    isCovariation_isStochasticIntegral h𝓕 (hN s) (hN t)
      (IsCovariation.congr h𝓕 hBB (hBM s) (hBM t) (Indistinguishable.refl P _))
  have hC1 (s t : I) : ∀ᵐ ω ∂P, C s t 1 ω = min (s : ℝ) t - s * t := by
    filter_upwards [hLp s, hLp t, hWU s, hWU t, hmean s, hmean t, hinner s t] with ω h1 h2 h3 h4 h5 h6 h7
    have h8 := (integral_sub_tailAverage_mul h1 h2).2.2
    rw [h5, h6, h7] at h8
    rw [← h8]
    refine (pathIntegral_min_one _ 1).trans ?_
    rw [min_self]
    refine integral_congr_ae ?_
    filter_upwards [h3, h4] with r h9 h10
    rw [h9, h10]
  -- the integrals stopped at the time `1`
  let τ : Ω → WithTop ℝ≥0 := fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0)
  have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_const 𝓕 1
  have hstop (Z : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) : stoppedProcess Z τ u ω = Z (min u 1) ω := by
    simp only [stoppedProcess, τ, untopA_min_coe]
  have hlim (Z : ℝ≥0 → Ω → ℝ) (ω : Ω) : Tendsto (fun u ↦ stoppedProcess Z τ u ω) atTop (𝓝 (Z 1 ω)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with u hu
    rw [hstop, min_eq_right hu]
  have hG := isConditionallyCenteredGaussian_of_tendsto h𝓕 (M := fun t ↦ stoppedProcess (N t) τ)
    (C := fun s t ↦ stoppedProcess (C s t) τ) (ρ := fun s t _ ↦ min (s : ℝ) t - s * t) (X := fun t ↦ N t 1)
    (fun t ↦ isContinuousLocalMartingale_stoppedProcess h𝓕 (hN t).isContinuousLocalMartingale hτ)
    (fun t ↦ by
      filter_upwards [(hN t).zero] with ω h
      rw [hstop, min_eq_left zero_le, h])
    (fun s t ↦ (isCovariation_stoppedProcess h𝓕 (hN s).isContinuousLocalMartingale
      (hN t).isContinuousLocalMartingale (hC s t) hτ).2)
    (fun _ _ ↦ measurable_const)
    (fun s t ↦ by
      filter_upwards [hC1 s t] with ω h
      rw [← h]
      exact hlim (C s t) ω)
    (fun t ↦ ae_of_all _ fun ω ↦ hlim (N t) ω)
  obtain ⟨h1, h2, h3⟩ := isGaussianProcess_of_isConditionallyCenteredGaussian (𝓕.le 0)
    (ρ := fun s t : I ↦ min (s : ℝ) t - s * t) (fun s t ↦ by rw [min_comm, mul_comm]) hG
  obtain ⟨Y, hY, hYN⟩ := exists_isBrownianBridgeReal_version (X := fun t ↦ N t 1) ⟨h1, h2, h3⟩
  refine ⟨Y, hY, fun t ↦ ?_⟩
  obtain ⟨K, hK, hKt⟩ := hJX t
  refine ⟨K, hK, hKt.congr_right ?_⟩
  filter_upwards [hJN t, hYN t] with ω h4 h5
  rw [h4 1, h5]

end Bridge

end Kallenberg.Internal.BrownianCalculus
