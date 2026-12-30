/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.StochasticCalculus.Ito
public import Kallenberg.StochasticCalculus.SemimartingaleIntegral
public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Kallenberg.Internal.BrownianCalculus.IntegralCovariation

/-! # Integrals with respect to continuous semi-martingales: elementary rules

A constant added to the integrator does not change an integral. The integral of `1` is the increment
of the integrator. An integral with respect to a process of locally finite variation is a Stieltjes
integral. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Kallenberg.Internal.StochasticCalculus

namespace Kallenberg.Internal.StochasticEquations

section General

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A version of a stochastic integral is zero at time `0`. -/
theorem IsSemimartingaleIntegral.zero_time {X V Y : ℝ≥0 → Ω → ℝ}
    (h : IsSemimartingaleIntegral 𝓕 P X V Y) : ∀ᵐ ω ∂P, Y 0 ω = 0 := by
  obtain ⟨M, A, W, I, hX, hI, hAV, hVW, hY⟩ := h
  filter_upwards [hI.zero, hY] with ω hI0 hY0
  have h0 := hY0 0
  rw [hI0, zero_add] at h0
  rw [h0]
  simp only [finiteVariationIntegral]
  exact pathIntegral_zero_time (fun s ↦ W s ω) (fun s ↦ A s ω)

/-! #### Shifting an integrator by a constant-in-time random variable -/

/-- Adding a variable of `𝓕 0` to a continuous local martingale does not change its covariation with
a continuous local martingale. -/
private lemma isCovariation_add_const_iff (h𝓕 : 𝓕.IsCompleteFor P)
    {M N C : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hN : IsContinuousLocalMartingale 𝓕 P N) {ξ : Ω → ℝ} (hξ : Measurable[𝓕 0] ξ) :
    IsCovariation 𝓕 P (fun t ω ↦ M t ω + ξ ω) N C ↔ IsCovariation 𝓕 P M N C := by
  have hconst : IsContinuousLocalMartingale 𝓕 P (fun _ ω ↦ ξ ω) := (isCovariation_const hξ).1
  have hconst_neg : IsContinuousLocalMartingale 𝓕 P (fun _ ω ↦ -ξ ω) := (isCovariation_const hξ.neg).1
  constructor
  · intro h
    have hM' : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ M t ω + ξ ω) :=
      IsContinuousLocalMartingale.add h𝓕 hM hconst
    have h0 : IsCovariation 𝓕 P (fun _ ω ↦ -ξ ω) N fun _ _ ↦ 0 :=
      (isCovariation_const hξ.neg).2.2 N hN
    have hlin := isCovariation_linear h𝓕 hM' hconst_neg hN h h0 (1 : ℝ) (1 : ℝ)
    refine IsCovariation.congr h𝓕 hlin ?_ (Indistinguishable.refl P N) ?_
    · exact .of_forall fun ω t ↦ by ring
    · exact .of_forall fun ω t ↦ by ring
  · intro h
    have h0 : IsCovariation 𝓕 P (fun _ ω ↦ ξ ω) N fun _ _ ↦ 0 :=
      (isCovariation_const hξ).2.2 N hN
    have hlin := isCovariation_linear h𝓕 hM hconst hN h h0 (1 : ℝ) (1 : ℝ)
    refine IsCovariation.congr h𝓕 hlin ?_ (Indistinguishable.refl P N) ?_
    · exact .of_forall fun ω t ↦ by ring
    · exact .of_forall fun ω t ↦ by ring

/-- Adding a variable of `𝓕 0` to the second continuous local martingale does not change the
covariation. -/
private lemma isCovariation_add_const_right_iff (h𝓕 : 𝓕.IsCompleteFor P)
    {M N C : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hN : IsContinuousLocalMartingale 𝓕 P N) {ξ : Ω → ℝ} (hξ : Measurable[𝓕 0] ξ) :
    IsCovariation 𝓕 P M (fun t ω ↦ N t ω + ξ ω) C ↔ IsCovariation 𝓕 P M N C := by
  rw [isCovariation_comm, isCovariation_add_const_iff h𝓕 hN hM hξ, isCovariation_comm]

/-- Adding a variable of `𝓕 0` to a continuous local martingale does not change its chosen quadratic
variation, up to indistinguishability. -/
private lemma covariation_add_const_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    {ξ : Ω → ℝ} (hξ : Measurable[𝓕 0] ξ) :
    Indistinguishable P
      (covariation 𝓕 P (fun t ω ↦ M t ω + ξ ω) (fun t ω ↦ M t ω + ξ ω))
      (covariation 𝓕 P M M) := by
  have hM' : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ M t ω + ξ ω) :=
    IsContinuousLocalMartingale.add h𝓕 hM (isCovariation_const hξ).1
  have hchosen : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hM hM).1
  have hchosen' : IsCovariation 𝓕 P (fun t ω ↦ M t ω + ξ ω) (fun t ω ↦ M t ω + ξ ω)
      (covariation 𝓕 P (fun t ω ↦ M t ω + ξ ω) (fun t ω ↦ M t ω + ξ ω)) :=
    (isCovariation_covariation h𝓕 hM' hM').1
  have hcov : IsCovariation 𝓕 P (fun t ω ↦ M t ω + ξ ω) (fun t ω ↦ M t ω + ξ ω)
      (covariation 𝓕 P M M) := by
    rw [isCovariation_add_const_right_iff h𝓕 hM' hM hξ]
    exact (isCovariation_add_const_iff h𝓕 hM hM hξ).mpr hchosen
  exact (isCovariation_unique h𝓕 hM' hM' hcov hchosen').symm

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The class `L(M)` only depends on the quadratic variation of `M`, up to indistinguishability. -/
private lemma IsMartingaleIntegrand.congr_covariation {M M' W : ℝ≥0 → Ω → ℝ}
    (h : IsMartingaleIntegrand 𝓕 P M W)
    (hcov : Indistinguishable P (covariation 𝓕 P M' M') (covariation 𝓕 P M M)) :
    IsMartingaleIntegrand 𝓕 P M' W := by
  refine ⟨h.isStronglyProgressive, ?_⟩
  filter_upwards [h.lt_top, hcov] with ω hlt hω t
  simp only [increasingIntegral] at hlt ⊢
  rw [show (fun s ↦ covariation 𝓕 P M' M' s ω) = fun s ↦ covariation 𝓕 P M M s ω from funext hω]
  exact hlt t

/-- Adding a variable of `𝓕 0` to the integrator of a stochastic integral does not change the
relation. -/
private lemma isStochasticIntegral_add_const_iff (h𝓕 : 𝓕.IsCompleteFor P)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    {ξ : Ω → ℝ} (hξ : Measurable[𝓕 0] ξ) {W I : ℝ≥0 → Ω → ℝ} :
    IsStochasticIntegral 𝓕 P (fun t ω ↦ M t ω + ξ ω) W I ↔ IsStochasticIntegral 𝓕 P M W I := by
  have hM' : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ M t ω + ξ ω) :=
    IsContinuousLocalMartingale.add h𝓕 hM (isCovariation_const hξ).1
  have hcov := covariation_add_const_indistinguishable h𝓕 hM hξ
  have hint : IsMartingaleIntegrand 𝓕 P (fun t ω ↦ M t ω + ξ ω) W ↔
      IsMartingaleIntegrand 𝓕 P M W :=
    ⟨fun h ↦ IsMartingaleIntegrand.congr_covariation h hcov.symm,
      fun h ↦ IsMartingaleIntegrand.congr_covariation h hcov⟩
  constructor
  · intro h
    refine ⟨hM, hint.mp h.integrand, h.isContinuousLocalMartingale, h.zero, ?_⟩
    intro N C hN hC
    exact h.isCovariation N C hN ((isCovariation_add_const_iff h𝓕 hM hN hξ).mpr hC)
  · intro h
    refine ⟨hM', hint.mpr h.integrand, h.isContinuousLocalMartingale, h.zero, ?_⟩
    intro N C hN hC
    exact h.isCovariation N C hN ((isCovariation_add_const_iff h𝓕 hM hN hξ).mp hC)

/-- Subtracting the initial value of the integrator of a stochastic integral does not change the
relation. -/
private lemma isStochasticIntegral_sub_initial_iff (h𝓕 : 𝓕.IsCompleteFor P)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) {W I : ℝ≥0 → Ω → ℝ} :
    IsStochasticIntegral 𝓕 P (fun t ω ↦ M t ω - M 0 ω) W I ↔ IsStochasticIntegral 𝓕 P M W I := by
  have hξ : Measurable[𝓕 0] (M 0) := (hM.stronglyAdapted 0).measurable
  have h := isStochasticIntegral_add_const_iff h𝓕 hM hξ.neg (W := W) (I := I)
  simpa only [Pi.neg_apply, sub_eq_add_neg] using h

/-- Adding a variable of `𝓕 0` to a martingale part does not change the integrator measure. -/
private lemma integratorMeasure_add_const_ae_eq (h𝓕 : 𝓕.IsCompleteFor P)
    {M A : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    {ξ : Ω → ℝ} (hξ : Measurable[𝓕 0] ξ) :
    ∀ᵐ ω ∂P, integratorMeasure 𝓕 P (fun t ω ↦ M t ω + ξ ω) A ω =
      integratorMeasure 𝓕 P M A ω := by
  have hcov := covariation_add_const_indistinguishable h𝓕 hM hξ
  have hpm := (pathMeasure_congr_of_indistinguishable hcov).1
  filter_upwards [hpm] with ω hω
  simp only [integratorMeasure]
  rw [hω]

/-- Subtracting the initial value of a martingale part does not change the integrator measure. -/
private lemma integratorMeasure_sub_initial_ae_eq (h𝓕 : 𝓕.IsCompleteFor P)
    {M A : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) :
    ∀ᵐ ω ∂P, integratorMeasure 𝓕 P (fun t ω ↦ M t ω - M 0 ω) A ω =
      integratorMeasure 𝓕 P M A ω := by
  have hξ : Measurable[𝓕 0] (M 0) := (hM.stronglyAdapted 0).measurable
  have h := integratorMeasure_add_const_ae_eq h𝓕 hM (A := A) hξ.neg
  filter_upwards [h] with ω hω
  simpa only [Pi.neg_apply, sub_eq_add_neg] using hω

/-- Shifting the integrator of a semi-martingale integral by its initial value does not change the
relation. -/
theorem isSemimartingaleIntegral_sub_initial_iff (h𝓕 : 𝓕.IsCompleteFor P)
    {X V Y : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingale 𝓕 P X) :
    IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ X t ω - X 0 ω) V Y ↔
      IsSemimartingaleIntegral 𝓕 P X V Y := by
  have hξ : Measurable[𝓕 0] (X 0) := IsContinuousSemimartingale.adapted hX 0
  constructor
  · -- from `X - X 0` to `X`
    rintro ⟨M, A, W, I, hX'dec, hI, hAV, hVW, hY⟩
    have hM' : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ M t ω + X 0 ω) :=
      IsContinuousLocalMartingale.add h𝓕 hI.integrator (isCovariation_const hξ).1
    have hXdec : IsContinuousSemimartingaleDecomposition 𝓕 P X
        (fun t ω ↦ M t ω + X 0 ω) A :=
      { adapted := IsContinuousSemimartingale.adapted hX
        isContinuousLocalMartingale := hM'
        adapted_variation := hX'dec.adapted_variation
        continuous_variation := hX'dec.continuous_variation
        zero_variation := hX'dec.zero_variation
        hasLocallyFiniteVariation := hX'dec.hasLocallyFiniteVariation
        indistinguishable := by
          filter_upwards [hX'dec.indistinguishable] with ω hω t
          have h := hω t
          linarith }
    have hI' : IsStochasticIntegral 𝓕 P (fun t ω ↦ M t ω + X 0 ω) W I :=
      (isStochasticIntegral_add_const_iff h𝓕 hI.integrator hξ).mpr hI
    have hVW' : ∀ᵐ ω ∂P,
        ∀ᵐ s ∂integratorMeasure 𝓕 P (fun t ω ↦ M t ω + X 0 ω) A ω, V s ω = W s ω := by
      filter_upwards [hVW, integratorMeasure_add_const_ae_eq h𝓕 hI.integrator (A := A) hξ] with
        ω hω hμ
      rw [hμ]
      exact hω
    exact ⟨fun t ω ↦ M t ω + X 0 ω, A, W, I, hXdec, hI', hAV, hVW', hY⟩
  · -- from `X` to `X - X 0`
    rintro ⟨M, A, W, I, hXdec, hI, hAV, hVW, hY⟩
    have hM' : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ M t ω - M 0 ω) :=
      IsContinuousLocalMartingale.sub_initial hI.integrator
    have hadapted' : Adapted 𝓕 (fun t ω ↦ X t ω - X 0 ω) := by
      intro t
      exact (hXdec.adapted t).sub (hξ.mono (𝓕.mono (show (0 : ℝ≥0) ≤ t from zero_le)) le_rfl)
    have hX'dec : IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ X t ω - X 0 ω)
        (fun t ω ↦ M t ω - M 0 ω) A :=
      { adapted := hadapted'
        isContinuousLocalMartingale := hM'
        adapted_variation := hXdec.adapted_variation
        continuous_variation := hXdec.continuous_variation
        zero_variation := hXdec.zero_variation
        hasLocallyFiniteVariation := hXdec.hasLocallyFiniteVariation
        indistinguishable := by
          filter_upwards [hXdec.indistinguishable, hXdec.zero_variation] with ω hω hzero t
          have ht := hω t
          have h0 := hω 0
          rw [hzero] at h0
          linarith }
    have hI' : IsStochasticIntegral 𝓕 P (fun t ω ↦ M t ω - M 0 ω) W I :=
      (isStochasticIntegral_sub_initial_iff h𝓕 hI.integrator).mpr hI
    have hVW' : ∀ᵐ ω ∂P,
        ∀ᵐ s ∂integratorMeasure 𝓕 P (fun t ω ↦ M t ω - M 0 ω) A ω, V s ω = W s ω := by
      filter_upwards [hVW, integratorMeasure_sub_initial_ae_eq h𝓕 hI.integrator (A := A)] with
        ω hω hμ
      rw [hμ]
      exact hω
    exact ⟨fun t ω ↦ M t ω - M 0 ω, A, W, I, hX'dec, hI', hAV, hVW', hY⟩

/-! #### Integrals of `1`, and integration against a constant -/

omit [IsProbabilityMeasure P] in
/-- The Stieltjes integral of the constant integrand `1` along a continuous process of locally
finite variation is its increment. -/
theorem finiteVariationIntegral_one_eq_sub {A : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω)
    (hvar : HasLocallyFiniteVariation P A) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      finiteVariationIntegral (fun _ _ ↦ (1 : ℝ)) A t ω = A t ω - A 0 ω := by
  filter_upwards [hcont, hvar] with ω hc hv t
  simp only [finiteVariationIntegral]
  exact (pathIntegral_spec hv hc.isRightContinuous).2.1 t

/-- For a continuous semi-martingale `X`, the constant integrand `1` is in `L(X)`, and its integral
is `X - X_0`. -/
theorem isSemimartingaleIntegral_one (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingale 𝓕 P X) :
    IsSemimartingaleIntegral 𝓕 P X (fun _ _ ↦ (1 : ℝ)) (fun t ω ↦ X t ω - X 0 ω) := by
  obtain ⟨M, A, hdec⟩ := hX
  have h1prog : IsStronglyProgressive 𝓕 (fun _ _ ↦ (1 : ℝ)) :=
    isStronglyProgressive_const 𝓕 (1 : ℝ)
  have h1M : IsMartingaleIntegrand 𝓕 P M (fun _ _ ↦ (1 : ℝ)) :=
    isMartingaleIntegrand_of_bounded h𝓕 hdec.isContinuousLocalMartingale h1prog
      (.of_forall fun _ t ↦ ⟨1, fun _ _ ↦ by simp⟩)
  have h1A : IsVariationIntegrand 𝓕 P A (fun _ _ ↦ (1 : ℝ)) :=
    isVariationIntegrand_of_bounded hdec.continuous_variation hdec.hasLocallyFiniteVariation h1prog
      (.of_forall fun _ t ↦ ⟨1, fun _ _ ↦ by simp⟩)
  have hI : IsStochasticIntegral 𝓕 P M (fun _ _ ↦ (1 : ℝ)) (fun t ω ↦ M t ω - M 0 ω) := by
    refine ⟨hdec.isContinuousLocalMartingale, h1M,
      IsContinuousLocalMartingale.sub_initial hdec.isContinuousLocalMartingale, ?_, ?_⟩
    · filter_upwards with ω
      simp
    · intro N C hN hC
      have hC' : IsCovariation 𝓕 P (fun t ω ↦ M t ω - M 0 ω) N C :=
        (isCovariation_sub_initial_iff h𝓕 hdec.isContinuousLocalMartingale hN).1.mp hC
      have hFin : Indistinguishable P (finiteVariationIntegral (fun _ _ ↦ (1 : ℝ)) C) C := by
        filter_upwards [hC.continuous, hC.hasLocallyFiniteVariation, hC.zero] with ω hcont hvar hzero t
        simp only [finiteVariationIntegral]
        have h := (pathIntegral_spec hvar hcont.isRightContinuous).2.1 t
        change pathIntegral (fun _ ↦ (1 : ℝ)) (fun t ↦ C t ω) t = C t ω
        rw [h, hzero, sub_zero]
      exact IsCovariation.congr h𝓕 hC' (Indistinguishable.refl P _)
        (Indistinguishable.refl P N) hFin.symm
  have hSMraw : IsSemimartingaleIntegral 𝓕 P X (fun _ _ ↦ (1 : ℝ))
      (fun t ω ↦ (M t ω - M 0 ω) + finiteVariationIntegral (fun _ _ ↦ (1 : ℝ)) A t ω) :=
    (isSemimartingaleIntegral_iff h𝓕 hdec hI h1A).1
  have hFinA := finiteVariationIntegral_one_eq_sub hdec.continuous_variation hdec.hasLocallyFiniteVariation
  have hInd : Indistinguishable P
      (fun t ω ↦ (M t ω - M 0 ω) + finiteVariationIntegral (fun _ _ ↦ (1 : ℝ)) A t ω)
      (fun t ω ↦ X t ω - X 0 ω) := by
    filter_upwards [hdec.indistinguishable, hdec.zero_variation, hFinA] with ω hXA hA0 hF t
    have ht := hXA t
    have h0 := hXA 0
    rw [hA0] at h0
    have hFt := hF t
    linarith
  exact IsSemimartingaleIntegral.congr h𝓕 hSMraw (Indistinguishable.refl P X) hInd

/-! #### Basic closure properties of continuous semi-martingales -/

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A constant multiple of a continuous semi-martingale is a continuous semi-martingale. -/
theorem IsContinuousSemimartingale.const_mul {X : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (c : ℝ) :
    IsContinuousSemimartingale 𝓕 P (fun t ω ↦ c * X t ω) := by
  obtain ⟨M, A, hdec⟩ := hX
  exact ⟨fun t ω ↦ c * M t ω, fun t ω ↦ c * A t ω,
    IsContinuousSemimartingaleDecomposition.const_mul c hdec⟩

/-- The sum of two continuous semi-martingales is a continuous semi-martingale. -/
theorem IsContinuousSemimartingale.add (h𝓕 : 𝓕.IsCompleteFor P)
    {X X' : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingale 𝓕 P X)
    (hX' : IsContinuousSemimartingale 𝓕 P X') :
    IsContinuousSemimartingale 𝓕 P (fun t ω ↦ X t ω + X' t ω) := by
  obtain ⟨M, A, hdec⟩ := hX
  obtain ⟨M', A', hdec'⟩ := hX'
  exact ⟨fun t ω ↦ M t ω + M' t ω, fun t ω ↦ A t ω + A' t ω,
    IsContinuousSemimartingaleDecomposition.add h𝓕 hdec hdec'⟩

/-- Adding a constant-in-time variable of `𝓕 0` to a continuous semi-martingale gives a continuous
semi-martingale. -/
theorem IsContinuousSemimartingale.add_const (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingale 𝓕 P X)
    {ξ : Ω → ℝ} (hξ : Measurable[𝓕 0] ξ) :
    IsContinuousSemimartingale 𝓕 P (fun t ω ↦ X t ω + ξ ω) := by
  obtain ⟨M, A, hdec⟩ := hX
  have hconst : IsContinuousLocalMartingale 𝓕 P (fun _ ω ↦ ξ ω) := (isCovariation_const hξ).1
  have hξadapted : Adapted 𝓕 (fun _ ω ↦ ξ ω) := by
    intro t
    exact hξ.mono (𝓕.mono (show (0 : ℝ≥0) ≤ t from zero_le)) le_rfl
  refine ⟨fun t ω ↦ M t ω + ξ ω, A, ?_⟩
  refine
    { adapted := hdec.adapted.add hξadapted
      isContinuousLocalMartingale :=
        IsContinuousLocalMartingale.add h𝓕 hdec.isContinuousLocalMartingale hconst
      adapted_variation := hdec.adapted_variation
      continuous_variation := hdec.continuous_variation
      zero_variation := hdec.zero_variation
      hasLocallyFiniteVariation := hdec.hasLocallyFiniteVariation
      indistinguishable := ?_ }
  filter_upwards [hdec.indistinguishable] with ω hω t
  rw [hω t]
  ring

/-- Adding a constant-in-time variable of `𝓕 0` to the integrator does not change a semi-martingale
integral. -/
theorem isSemimartingaleIntegral_add_const_process_iff (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingale 𝓕 P X)
    {ξ : Ω → ℝ} (hξ : Measurable[𝓕 0] ξ) {V Y : ℝ≥0 → Ω → ℝ} :
    IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ X t ω + ξ ω) V Y ↔
      IsSemimartingaleIntegral 𝓕 P X V Y := by
  have hXadd : IsContinuousSemimartingale 𝓕 P (fun t ω ↦ X t ω + ξ ω) :=
    IsContinuousSemimartingale.add_const h𝓕 hX hξ
  have hshiftX := isSemimartingaleIntegral_sub_initial_iff h𝓕 hX (V := V) (Y := Y)
  have hshiftXadd := isSemimartingaleIntegral_sub_initial_iff h𝓕 hXadd (V := V) (Y := Y)
  have hsame : (fun t ω ↦ X t ω - X 0 ω) =
      (fun t ω ↦ (fun s ω ↦ X s ω + ξ ω) t ω - (fun s ω ↦ X s ω + ξ ω) 0 ω) := by
    funext t ω
    ring
  rw [hsame] at hshiftX
  exact hshiftXadd.symm.trans hshiftX

/-! #### Properties of covariation processes -/

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A covariation process is almost surely continuous. -/
theorem IsSemimartingaleCovariation.continuous {X Y C : ℝ≥0 → Ω → ℝ}
    (hC : IsSemimartingaleCovariation 𝓕 P X Y C) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω := by
  obtain ⟨M, A, N, B, _, _, hCov⟩ := hC
  exact hCov.continuous

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A covariation process vanishes at time `0`. -/
theorem IsSemimartingaleCovariation.zero_time {X Y C : ℝ≥0 → Ω → ℝ}
    (hC : IsSemimartingaleCovariation 𝓕 P X Y C) : ∀ᵐ ω ∂P, C 0 ω = 0 := by
  obtain ⟨M, A, N, B, _, _, hCov⟩ := hC
  exact hCov.zero

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A covariation process has locally finite variation. -/
theorem IsSemimartingaleCovariation.hasLocallyFiniteVariation {X Y C : ℝ≥0 → Ω → ℝ}
    (hC : IsSemimartingaleCovariation 𝓕 P X Y C) : HasLocallyFiniteVariation P C := by
  obtain ⟨M, A, N, B, _, _, hCov⟩ := hC
  exact hCov.hasLocallyFiniteVariation

omit [𝓕.IsRightContinuous] in
/-- A covariation process is adapted. -/
theorem IsSemimartingaleCovariation.adapted
    {X Y C : ℝ≥0 → Ω → ℝ} (hC : IsSemimartingaleCovariation 𝓕 P X Y C) : Adapted 𝓕 C :=
  IsContinuousSemimartingale.adapted (isContinuousSemimartingale_of_covariation hC)

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The canonical decomposition of a continuous semi-martingale shifts its martingale part by the
initial value. -/
theorem IsContinuousSemimartingaleDecomposition.sub_initial
    {X M A : ℝ≥0 → Ω → ℝ} (hdec : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) :
    IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ X t ω - X 0 ω)
      (fun t ω ↦ M t ω - M 0 ω) A := by
  have hξ : Measurable[𝓕 0] (X 0) := hdec.adapted 0
  have hM' := IsContinuousLocalMartingale.sub_initial hdec.isContinuousLocalMartingale
  refine
    { adapted := ?_
      isContinuousLocalMartingale := hM'
      adapted_variation := hdec.adapted_variation
      continuous_variation := hdec.continuous_variation
      zero_variation := hdec.zero_variation
      hasLocallyFiniteVariation := hdec.hasLocallyFiniteVariation
      indistinguishable := ?_ }
  · intro t
    exact (hdec.adapted t).sub (hξ.mono (𝓕.mono (show (0 : ℝ≥0) ≤ t from zero_le)) le_rfl)
  · filter_upwards [hdec.indistinguishable, hdec.zero_variation] with ω hXA hA0 t
    have ht := hXA t
    have h0 := hXA 0
    rw [hA0] at h0
    linarith

/-- Integrating a continuous adapted process against a pure finite-variation continuous
semi-martingale gives the Stieltjes integral. -/
theorem isSemimartingaleIntegral_of_finiteVariation (h𝓕 : 𝓕.IsCompleteFor P)
    {A V : ℝ≥0 → Ω → ℝ}
    (hA : IsContinuousSemimartingaleDecomposition 𝓕 P A (fun _ _ ↦ 0) A)
    (hVad : Adapted 𝓕 V) (hVc : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω) :
    IsSemimartingaleIntegral 𝓕 P A V (finiteVariationIntegral V A) := by
  obtain ⟨V', hV'strong, hV'cont, hVV'⟩ :=
    exists_continuous_indistinguishable h𝓕 hVad.stronglyAdapted hVc
  have hV'prog : IsStronglyProgressive 𝓕 V' :=
    hV'strong.isStronglyProgressive_of_continuous hV'cont
  have hV'bounded : ∀ᵐ ω ∂P, ∀ t, ∃ C : ℝ, ∀ s ≤ t, |V' s ω| ≤ C :=
    .of_forall fun ω t ↦ exists_abs_le_of_continuous (hV'cont ω) t
  have hAV' : IsVariationIntegrand 𝓕 P A V' :=
    isVariationIntegrand_of_bounded hA.continuous_variation hA.hasLocallyFiniteVariation hV'prog hV'bounded
  have hI' : IsSemimartingaleIntegral 𝓕 P A V' (finiteVariationIntegral V' A) :=
    ((isSemimartingaleIntegral_special_cases (V := V') (Y := finiteVariationIntegral V' A) h𝓕).2
      A hA hAV').mpr (Indistinguishable.refl P _)
  have hEq : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P (fun _ _ ↦ (0 : ℝ)) A ω, V' s ω = V s ω := by
    filter_upwards [hVV'] with ω hω
    exact ae_of_all _ fun s ↦ (hω s).symm
  have hI : IsSemimartingaleIntegral 𝓕 P A V (finiteVariationIntegral V' A) :=
    IsSemimartingaleIntegral.congr_ae h𝓕 hA hI' hEq
  have hF : Indistinguishable P (finiteVariationIntegral V' A) (finiteVariationIntegral V A) := by
    filter_upwards [hVV'] with ω hω t
    simp only [finiteVariationIntegral]
    rw [show (fun s ↦ V' s ω) = fun s ↦ V s ω from funext fun s ↦ (hω s).symm]
  exact IsSemimartingaleIntegral.congr h𝓕 hI (Indistinguishable.refl P A) hF

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Negating both components of a continuous local martingale does not change a covariation
relation. -/
theorem isCovariation_neg_iff (h𝓕 : 𝓕.IsCompleteFor P) {M C : ℝ≥0 → Ω → ℝ} :
    IsCovariation 𝓕 P (fun t ω ↦ -M t ω) (fun t ω ↦ -M t ω) C ↔ IsCovariation 𝓕 P M M C := by
  constructor <;> rintro ⟨hc, hz, hv, hm⟩ <;> refine ⟨hc, hz, hv, ?_⟩
  · refine IsLocalMartingale.congr_indistinguishable h𝓕 hm ?_
    exact .of_forall fun ω t ↦ by ring
  · refine IsLocalMartingale.congr_indistinguishable h𝓕 hm ?_
    exact .of_forall fun ω t ↦ by ring

end General

end Kallenberg.Internal.StochasticEquations
