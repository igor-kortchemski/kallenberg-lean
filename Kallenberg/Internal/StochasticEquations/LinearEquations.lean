/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.StochasticCalculus.Ito
public import Kallenberg.StochasticCalculus.IntegrationByParts
public import Kallenberg.StochasticCalculus.SemimartingaleIntegral
public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Kallenberg.Internal.BrownianCalculus.IntegralCovariation
public import Kallenberg.Internal.StochasticEquations.SolutionSemimartingaleIntegrals

/-! # Linear equations

Used for the statements of `Kallenberg.StochasticEquations.StrongSolutions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Kallenberg.Internal.StochasticCalculus

namespace Kallenberg.Internal.StochasticEquations

section General

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-! #### The stochastic exponential -/

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The inverse of `Z = exp (V - V_0 - C / 2)` is `exp (-(V - V_0) + C / 2)`. -/
private lemma inv_realExponential_eq (V C : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    (realExponential (fun s ω ↦ V s ω - V 0 ω) C t ω)⁻¹ =
      Real.exp (-(V t ω - V 0 ω) + C t ω / 2) := by
  simp only [realExponential]
  rw [← Real.exp_neg]
  congr 1
  ring

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- `Z = exp (V - V_0 - C / 2)` is strictly positive. -/
private lemma realExponential_pos (V C : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < realExponential (fun s ω ↦ V s ω - V 0 ω) C t ω :=
  Real.exp_pos _

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- `Z = exp (V - V_0 - C / 2)` and its inverse multiply to `1`. -/
private lemma realExponential_mul_inv (V C : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    realExponential (fun s ω ↦ V s ω - V 0 ω) C t ω *
      (realExponential (fun s ω ↦ V s ω - V 0 ω) C t ω)⁻¹ = 1 :=
  mul_inv_cancel₀ (ne_of_gt (realExponential_pos V C t ω))

omit [𝓕.IsRightContinuous] in
/-- `Z = exp (V - V_0 - C / 2)` is adapted when `V` and `C` are adapted. -/
private lemma realExponential_adapted {V C : ℝ≥0 → Ω → ℝ} (hV : Adapted 𝓕 V) (hC : Adapted 𝓕 C) :
    Adapted 𝓕 (realExponential (fun s ω ↦ V s ω - V 0 ω) C) := by
  intro t
  have hV0 : Measurable[𝓕 t] (V 0) :=
    (hV 0).mono (𝓕.mono (show (0 : ℝ≥0) ≤ t from zero_le)) le_rfl
  have hmeas : Measurable[𝓕 t] (fun ω ↦ V t ω - V 0 ω - C t ω / 2) :=
    ((hV t).sub hV0).sub ((hC t).div_const 2)
  exact Real.continuous_exp.measurable.comp hmeas

omit [IsProbabilityMeasure P] in
/-- `Z = exp (V - V_0 - C / 2)` has almost surely continuous paths when `V` and `C` do. -/
private lemma realExponential_continuous {V C : ℝ≥0 → Ω → ℝ}
    (hV : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω)
    (hC : ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ realExponential (fun s ω ↦ V s ω - V 0 ω) C t ω := by
  filter_upwards [hV, hC] with ω hVc hCc
  exact Real.continuous_exp.comp ((hVc.sub continuous_const).sub (hCc.div_const 2))

/-- For a continuous semi-martingale `V` with covariation `C = [V]`, the process
`Z = exp (V - V_0 - C / 2)` satisfies `dZ = Z dV`. -/
private lemma isSemimartingaleIntegral_realExponential (h𝓕 : 𝓕.IsCompleteFor P)
    {V C : ℝ≥0 → Ω → ℝ} (hV : IsContinuousSemimartingale 𝓕 P V)
    (hC : IsSemimartingaleCovariation 𝓕 P V V C) :
    IsSemimartingaleIntegral 𝓕 P V
      (realExponential (fun s ω ↦ V s ω - V 0 ω) C)
      (fun t ω ↦ realExponential (fun s ω ↦ V s ω - V 0 ω) C t ω - 1) := by
  let V' : ℝ≥0 → Ω → ℝ := fun t ω ↦ V t ω - V 0 ω
  let Z : ℝ≥0 → Ω → ℝ := realExponential V' C
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ V' t ω - C t ω / 2
  have hVad : Adapted 𝓕 V := IsContinuousSemimartingale.adapted hV
  have hCad : Adapted 𝓕 C := IsSemimartingaleCovariation.adapted hC
  have hVc : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω := IsContinuousSemimartingale.continuous hV
  have hCc : ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω := IsSemimartingaleCovariation.continuous hC
  have hC0 : ∀ᵐ ω ∂P, C 0 ω = 0 := IsSemimartingaleCovariation.zero_time hC
  have hZad : Adapted 𝓕 Z := realExponential_adapted hVad hCad
  have hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω := realExponential_continuous hVc hCc
  obtain ⟨M, A, hVdec⟩ := hV
  have hVsm : IsContinuousSemimartingale 𝓕 P V := ⟨M, A, hVdec⟩
  have hV'dec : IsContinuousSemimartingaleDecomposition 𝓕 P V'
      (fun t ω ↦ M t ω - M 0 ω) A :=
    IsContinuousSemimartingaleDecomposition.sub_initial hVdec
  have hCdec : IsContinuousSemimartingaleDecomposition 𝓕 P C (fun _ _ ↦ 0) C :=
    isContinuousSemimartingaleDecomposition_of_covariation hC
  have hCexpdec : IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ (-(1 / 2)) * C t ω)
      (fun _ _ ↦ 0) (fun t ω ↦ (-(1 / 2)) * C t ω) :=
    IsContinuousSemimartingaleDecomposition.congr h𝓕
      (IsContinuousSemimartingaleDecomposition.const_mul (-(1 / 2)) hCdec)
      (Indistinguishable.refl P _) (.of_forall fun ω t ↦ by simp) (Indistinguishable.refl P _)
  have hXraw := IsContinuousSemimartingaleDecomposition.add h𝓕 hV'dec hCexpdec
  have hXeq : Indistinguishable P (fun t ω ↦ V' t ω + (-(1 / 2)) * C t ω) X :=
    .of_forall fun ω t ↦ by simp only [X, V']; ring
  have hXdec : IsContinuousSemimartingaleDecomposition 𝓕 P X
      (fun t ω ↦ (M t ω - M 0 ω) + 0) (fun t ω ↦ A t ω + (-(1 / 2)) * C t ω) :=
    IsContinuousSemimartingaleDecomposition.congr h𝓕 hXraw hXeq
      (Indistinguishable.refl P _) (Indistinguishable.refl P _)
  have hXsm : IsContinuousSemimartingale 𝓕 P X := ⟨_, _, hXdec⟩
  have hCovMM : IsCovariation 𝓕 P M M C :=
    (isSemimartingaleCovariation_iff h𝓕 hVdec hVdec C).mp hC
  have hCovSub : IsCovariation 𝓕 P (fun t ω ↦ M t ω - M 0 ω)
      (fun t ω ↦ M t ω - M 0 ω) C :=
    (isCovariation_sub_initial_iff h𝓕 hVdec.isContinuousLocalMartingale
      hVdec.isContinuousLocalMartingale).2.mp hCovMM
  have hCovM0 : IsCovariation 𝓕 P (fun t ω ↦ (M t ω - M 0 ω) + 0)
      (fun t ω ↦ (M t ω - M 0 ω) + 0) C :=
    IsCovariation.congr h𝓕 hCovSub
      (.of_forall fun ω t ↦ by ring) (.of_forall fun ω t ↦ by ring)
      (.of_forall fun _ _ ↦ rfl)
  have hQ : IsSemimartingaleCovariation 𝓕 P X X C :=
    (isSemimartingaleCovariation_iff h𝓕 hXdec hXdec C).mpr hCovM0
  obtain ⟨I, hI⟩ := (exists_isSemimartingaleIntegral_of_continuous h𝓕 hXsm hZad).2 hZc
  have hI_deriv : IsSemimartingaleIntegral 𝓕 P X
      (fun t ω ↦ deriv Real.exp (X t ω)) I := by
    refine IsSemimartingaleIntegral.congr_ae h𝓕 hXdec hI ?_
    filter_upwards with ω
    exact ae_of_all _ fun s ↦ by simp [Z, X, V', realExponential, Real.deriv_exp]
  have hIto := ito_formula_real h𝓕 Real.contDiff_exp hI_deriv hQ
  have hV'sm : IsContinuousSemimartingale 𝓕 P V' := ⟨_, _, hV'dec⟩
  obtain ⟨J_ZV', hJ_ZV'⟩ :=
    (exists_isSemimartingaleIntegral_of_continuous h𝓕 hV'sm hZad).2 hZc
  have hJ_ZC : IsSemimartingaleIntegral 𝓕 P C Z (finiteVariationIntegral Z C) :=
    isSemimartingaleIntegral_of_finiteVariation h𝓕 hCdec hZad hZc
  have hlin := IsSemimartingaleIntegral.linear_integrator h𝓕 hZad hZc hJ_ZV' hJ_ZC (1 : ℝ) (-(1 / 2))
  let J0 : ℝ≥0 → Ω → ℝ := fun t ω ↦
    (1 : ℝ) * J_ZV' t ω + (-(1 / 2)) * finiteVariationIntegral Z C t ω
  have hXlin : Indistinguishable P (fun t ω ↦ (1 : ℝ) * V' t ω + (-(1 / 2)) * C t ω) X :=
    .of_forall fun ω t ↦ by simp only [X, V']; ring
  have hI_alt : IsSemimartingaleIntegral 𝓕 P X Z J0 :=
    IsSemimartingaleIntegral.congr h𝓕 hlin hXlin (Indistinguishable.refl P J0)
  have hIJ : Indistinguishable P I J0 :=
    isSemimartingaleIntegral_unique h𝓕 hI hI_alt
  have hZeq : Indistinguishable P Z (fun t ω ↦ (1 : ℝ) + J_ZV' t ω) := by
    filter_upwards [hIto, hC0, hIJ] with ω hItoω hC0ω hIJω t
    have hIto_t := hItoω t
    have hX0 : X 0 ω = 0 := by
      simp only [X, V']
      rw [hC0ω]
      ring
    have hfin : finiteVariationIntegral
        (fun s ω ↦ deriv (deriv Real.exp) (X s ω)) C t ω =
        finiteVariationIntegral Z C t ω := by
      simp only [finiteVariationIntegral]
      congr 1
      funext s
      simp [Z, X, V', realExponential, Real.deriv_exp]
    have hI0 := hIJω t
    dsimp only [J0] at hI0
    change Z t ω = Real.exp (X 0 ω) + I t ω +
      1 / 2 * finiteVariationIntegral (fun s ω ↦ deriv (deriv Real.exp) (X s ω)) C t ω at hIto_t
    rw [hX0, Real.exp_zero, hfin, hI0] at hIto_t
    linarith
  have hVZ : IsSemimartingaleIntegral 𝓕 P V Z J_ZV' :=
    (isSemimartingaleIntegral_sub_initial_iff h𝓕 hVsm (V := Z) (Y := J_ZV')).mp hJ_ZV'
  have hJeq : Indistinguishable P J_ZV' (fun t ω ↦ Z t ω - 1) := by
    filter_upwards [hZeq] with ω hω t
    have := hω t
    linarith
  exact IsSemimartingaleIntegral.congr h𝓕 hVZ (Indistinguishable.refl P V) hJeq

/-- For a continuous semi-martingale `V` with covariation `C = [V]`, the inverse exponential
`R = exp (-(V - V_0) + C / 2)` satisfies `dR = -R dV + R dC`. -/
private lemma isSemimartingaleIntegral_inv_realExponential (h𝓕 : 𝓕.IsCompleteFor P)
    {V C : ℝ≥0 → Ω → ℝ} (hV : IsContinuousSemimartingale 𝓕 P V)
    (hC : IsSemimartingaleCovariation 𝓕 P V V C) :
    ∃ J_RV : ℝ≥0 → Ω → ℝ,
      IsSemimartingaleIntegral 𝓕 P V
        (fun t ω ↦ (realExponential (fun s ω ↦ V s ω - V 0 ω) C t ω)⁻¹) J_RV ∧
      IsSemimartingaleIntegral 𝓕 P C
        (fun t ω ↦ (realExponential (fun s ω ↦ V s ω - V 0 ω) C t ω)⁻¹)
        (finiteVariationIntegral (fun t ω ↦ (realExponential (fun s ω ↦ V s ω - V 0 ω) C t ω)⁻¹) C) ∧
      Indistinguishable P
        (fun t ω ↦ (realExponential (fun s ω ↦ V s ω - V 0 ω) C t ω)⁻¹)
        (fun t ω ↦ 1 + (-J_RV t ω +
          finiteVariationIntegral (fun s ω ↦ (realExponential (fun r ω ↦ V r ω - V 0 ω) C s ω)⁻¹) C t ω)) := by
  let V' : ℝ≥0 → Ω → ℝ := fun t ω ↦ V t ω - V 0 ω
  let Z : ℝ≥0 → Ω → ℝ := realExponential V' C
  let R : ℝ≥0 → Ω → ℝ := fun t ω ↦ (Z t ω)⁻¹
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ V' t ω - C t ω / 2
  let XR : ℝ≥0 → Ω → ℝ := fun t ω ↦ -X t ω
  have hXR_eq : ∀ t ω, R t ω = Real.exp (XR t ω) := by
    intro t ω
    simp only [R, Z, X, XR, realExponential]
    rw [← Real.exp_neg]
  have hVad : Adapted 𝓕 V := IsContinuousSemimartingale.adapted hV
  have hCad : Adapted 𝓕 C := IsSemimartingaleCovariation.adapted hC
  have hVc : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω := IsContinuousSemimartingale.continuous hV
  have hCc : ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω := IsSemimartingaleCovariation.continuous hC
  have hC0 : ∀ᵐ ω ∂P, C 0 ω = 0 := IsSemimartingaleCovariation.zero_time hC
  have hRfun : R = fun t ω ↦ Real.exp (XR t ω) := funext fun t ↦ funext fun ω ↦ hXR_eq t ω
  have hRad : Adapted 𝓕 R := by
    intro t
    have hV0 : Measurable[𝓕 t] (V 0) :=
      (hVad 0).mono (𝓕.mono (show (0 : ℝ≥0) ≤ t from zero_le)) le_rfl
    have hXRmeas : Measurable[𝓕 t] (fun ω ↦ XR t ω) := by
      simp only [XR, X, V']
      exact (((hVad t).sub hV0).sub ((hCad t).div_const 2)).neg
    have h := Real.continuous_exp.measurable.comp hXRmeas
    change Measurable[𝓕 t] (fun ω ↦ R t ω)
    rw [show (fun ω ↦ R t ω) = fun ω ↦ Real.exp (XR t ω) from funext fun ω ↦ hXR_eq t ω]
    exact h
  have hRc : ∀ᵐ ω ∂P, Continuous fun t ↦ R t ω := by
    rw [hRfun]
    filter_upwards [hVc, hCc] with ω hVω hCω
    apply Real.continuous_exp.comp
    simp only [XR, X, V']
    exact ((hVω.sub continuous_const).sub (hCω.div_const 2)).neg
  obtain ⟨M, A, hVdec⟩ := hV
  have hVsm : IsContinuousSemimartingale 𝓕 P V := ⟨M, A, hVdec⟩
  have hV'dec : IsContinuousSemimartingaleDecomposition 𝓕 P V'
      (fun t ω ↦ M t ω - M 0 ω) A :=
    IsContinuousSemimartingaleDecomposition.sub_initial hVdec
  have hCdec : IsContinuousSemimartingaleDecomposition 𝓕 P C (fun _ _ ↦ 0) C :=
    isContinuousSemimartingaleDecomposition_of_covariation hC
  have hnegV'dec : IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ (-1 : ℝ) * V' t ω)
      (fun t ω ↦ (-1 : ℝ) * (M t ω - M 0 ω)) (fun t ω ↦ (-1 : ℝ) * A t ω) :=
    IsContinuousSemimartingaleDecomposition.const_mul (-1 : ℝ) hV'dec
  have hhalfCdec : IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ (1 / 2 : ℝ) * C t ω)
      (fun _ _ ↦ 0) (fun t ω ↦ (1 / 2 : ℝ) * C t ω) :=
    IsContinuousSemimartingaleDecomposition.congr h𝓕
      (IsContinuousSemimartingaleDecomposition.const_mul (1 / 2 : ℝ) hCdec)
      (Indistinguishable.refl P _) (.of_forall fun ω t ↦ by simp) (Indistinguishable.refl P _)
  have hXRraw := IsContinuousSemimartingaleDecomposition.add h𝓕 hnegV'dec hhalfCdec
  have hXReq : Indistinguishable P (fun t ω ↦ (-1 : ℝ) * V' t ω + (1 / 2 : ℝ) * C t ω) XR :=
    .of_forall fun ω t ↦ by simp only [XR, X, V']; ring
  have hXRdec : IsContinuousSemimartingaleDecomposition 𝓕 P XR
      (fun t ω ↦ (-1 : ℝ) * (M t ω - M 0 ω) + 0)
      (fun t ω ↦ (-1 : ℝ) * A t ω + (1 / 2 : ℝ) * C t ω) :=
    IsContinuousSemimartingaleDecomposition.congr h𝓕 hXRraw hXReq
      (Indistinguishable.refl P _) (Indistinguishable.refl P _)
  have hXRsm : IsContinuousSemimartingale 𝓕 P XR := ⟨_, _, hXRdec⟩
  have hCovMM : IsCovariation 𝓕 P M M C :=
    (isSemimartingaleCovariation_iff h𝓕 hVdec hVdec C).mp hC
  have hCovSub : IsCovariation 𝓕 P (fun t ω ↦ M t ω - M 0 ω)
      (fun t ω ↦ M t ω - M 0 ω) C :=
    (isCovariation_sub_initial_iff h𝓕 hVdec.isContinuousLocalMartingale
      hVdec.isContinuousLocalMartingale).2.mp hCovMM
  have hCovNegSub : IsCovariation 𝓕 P (fun t ω ↦ -(M t ω - M 0 ω))
      (fun t ω ↦ -(M t ω - M 0 ω)) C :=
    (isCovariation_neg_iff h𝓕).mpr hCovSub
  have hCovXR : IsCovariation 𝓕 P (fun t ω ↦ (-1 : ℝ) * (M t ω - M 0 ω) + 0)
      (fun t ω ↦ (-1 : ℝ) * (M t ω - M 0 ω) + 0) C :=
    IsCovariation.congr h𝓕 hCovNegSub
      (.of_forall fun ω t ↦ by ring) (.of_forall fun ω t ↦ by ring) (.of_forall fun _ _ ↦ rfl)
  have hQR : IsSemimartingaleCovariation 𝓕 P XR XR C :=
    (isSemimartingaleCovariation_iff h𝓕 hXRdec hXRdec C).mpr hCovXR
  obtain ⟨IR, hIR⟩ := (exists_isSemimartingaleIntegral_of_continuous h𝓕 hXRsm hRad).2 hRc
  have hIR_deriv : IsSemimartingaleIntegral 𝓕 P XR
      (fun t ω ↦ deriv Real.exp (XR t ω)) IR := by
    refine IsSemimartingaleIntegral.congr_ae h𝓕 hXRdec hIR ?_
    filter_upwards with ω
    exact ae_of_all _ fun s ↦ by
      simp only [R, Z, X, XR, realExponential, Real.deriv_exp]
      rw [← Real.exp_neg]
  have hIto := ito_formula_real h𝓕 Real.contDiff_exp hIR_deriv hQR
  have hV'sm : IsContinuousSemimartingale 𝓕 P V' := ⟨_, _, hV'dec⟩
  obtain ⟨J_RV', hJ_RV'⟩ :=
    (exists_isSemimartingaleIntegral_of_continuous h𝓕 hV'sm hRad).2 hRc
  have hJ_RC : IsSemimartingaleIntegral 𝓕 P C R (finiteVariationIntegral R C) :=
    isSemimartingaleIntegral_of_finiteVariation h𝓕 hCdec hRad hRc
  have hlin := IsSemimartingaleIntegral.linear_integrator h𝓕 hRad hRc hJ_RV' hJ_RC (-1 : ℝ) (1 / 2)
  let JR0 : ℝ≥0 → Ω → ℝ := fun t ω ↦
    (-1 : ℝ) * J_RV' t ω + (1 / 2 : ℝ) * finiteVariationIntegral R C t ω
  have hXRlin : Indistinguishable P (fun t ω ↦ (-1 : ℝ) * V' t ω + (1 / 2 : ℝ) * C t ω) XR :=
    .of_forall fun ω t ↦ by simp only [XR, X, V']; ring
  have hIR_alt : IsSemimartingaleIntegral 𝓕 P XR R JR0 :=
    IsSemimartingaleIntegral.congr h𝓕 hlin hXRlin (Indistinguishable.refl P JR0)
  have hIJ : Indistinguishable P IR JR0 :=
    isSemimartingaleIntegral_unique h𝓕 hIR hIR_alt
  have hReq : Indistinguishable P R
      (fun t ω ↦ (1 : ℝ) + (-J_RV' t ω + finiteVariationIntegral R C t ω)) := by
    filter_upwards [hIto, hC0, hIJ] with ω hItoω hC0ω hIJω t
    have hIto_t := hItoω t
    have hXR0 : XR 0 ω = 0 := by
      simp only [XR, X, V']
      rw [hC0ω]
      ring
    have hfin : finiteVariationIntegral
        (fun s ω ↦ deriv (deriv Real.exp) (XR s ω)) C t ω =
        finiteVariationIntegral R C t ω := by
      simp only [finiteVariationIntegral]
      congr 1
      funext s
      simp only [R, Z, X, XR, realExponential, Real.deriv_exp]
      rw [← Real.exp_neg]
    have hI0 := hIJω t
    dsimp only [JR0] at hI0
    change Real.exp (XR t ω) = Real.exp (XR 0 ω) + IR t ω +
      1 / 2 * finiteVariationIntegral (fun s ω ↦ deriv (deriv Real.exp) (XR s ω)) C t ω at hIto_t
    rw [hXR0, Real.exp_zero, hfin, hI0] at hIto_t
    rw [← hXR_eq t ω] at hIto_t
    linarith
  have hVR : IsSemimartingaleIntegral 𝓕 P V R J_RV' :=
    (isSemimartingaleIntegral_sub_initial_iff h𝓕 hVsm (V := R) (Y := J_RV')).mp hJ_RV'
  exact ⟨J_RV', hVR, hJ_RC, hReq⟩

/-! #### Linearity and constants for covariations and integrals -/

/-- Linearity of semi-martingale covariation in the second variable. -/
private lemma isSemimartingaleCovariation_linear_right (h𝓕 : 𝓕.IsCompleteFor P)
    {X Y Y' C C' : ℝ≥0 → Ω → ℝ}
    (hC : IsSemimartingaleCovariation 𝓕 P X Y C)
    (hC' : IsSemimartingaleCovariation 𝓕 P X Y' C') (a b : ℝ) :
    IsSemimartingaleCovariation 𝓕 P X (fun t ω ↦ a * Y t ω + b * Y' t ω)
      (fun t ω ↦ a * C t ω + b * C' t ω) := by
  have h := isSemimartingaleCovariation_linear h𝓕
    (isSemimartingaleCovariation_comm.mp hC) (isSemimartingaleCovariation_comm.mp hC') a b
  exact isSemimartingaleCovariation_comm.mp h

omit [𝓕.IsRightContinuous] in
/-- A constant-in-time process measurable at time `0` has zero covariation with any continuous
semi-martingale. -/
private lemma isSemimartingaleCovariation_const_right (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingale 𝓕 P X)
    {c : Ω → ℝ} (hc : Measurable[𝓕 0] c) :
    IsSemimartingaleCovariation 𝓕 P X (fun _ ω ↦ c ω) (fun _ _ ↦ 0) := by
  have hconst : IsContinuousLocalMartingale 𝓕 P (fun _ ω ↦ c ω) := (isCovariation_const hc).1
  have hadapted : Adapted 𝓕 (fun _ ω ↦ c ω) := by
    intro t
    exact hc.mono (𝓕.mono (show (0 : ℝ≥0) ≤ t from zero_le)) le_rfl
  have hdec : IsContinuousSemimartingaleDecomposition 𝓕 P (fun _ ω ↦ c ω)
      (fun _ ω ↦ c ω) (fun _ _ ↦ 0) :=
    { adapted := hadapted
      isContinuousLocalMartingale := hconst
      adapted_variation := adapted_const 𝓕 (0 : ℝ)
      continuous_variation := .of_forall fun _ ↦ continuous_const
      zero_variation := .of_forall fun _ ↦ rfl
      hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero (P := P)
      indistinguishable := .of_forall fun _ _ ↦ by simp }
  exact isSemimartingaleCovariation_of_finiteVariation h𝓕 hX hdec (.of_forall fun _ _ ↦ rfl)

omit [𝓕.IsRightContinuous] in
/-- A deterministic constant process is a continuous semi-martingale. -/
private lemma isContinuousSemimartingale_const (c : ℝ) :
    IsContinuousSemimartingale 𝓕 P (fun _ _ ↦ c) := by
  refine ⟨fun _ _ ↦ c, fun _ _ ↦ 0, ?_⟩
  refine
    { adapted := adapted_const 𝓕 c
      isContinuousLocalMartingale :=
        (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ c) measurable_const).1
      adapted_variation := adapted_const 𝓕 (0 : ℝ)
      continuous_variation := .of_forall fun _ ↦ continuous_const
      zero_variation := .of_forall fun _ ↦ rfl
      hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero (P := P)
      indistinguishable := .of_forall fun _ _ ↦ by simp }

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- For a complete filtration, a process indistinguishable from a continuous semi-martingale is one.
-/
private lemma IsContinuousSemimartingale.congr (h𝓕 : 𝓕.IsCompleteFor P)
    {X X' : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingale 𝓕 P X)
    (hXX' : Indistinguishable P X X') : IsContinuousSemimartingale 𝓕 P X' := by
  obtain ⟨M, A, hdec⟩ := hX
  exact ⟨M, A, IsContinuousSemimartingaleDecomposition.congr h𝓕 hdec hXX'
    (Indistinguishable.refl P M) (Indistinguishable.refl P A)⟩

/-- Integrating a continuous adapted process against a constant-in-time variable of `𝓕 0` gives `0`.
-/
private lemma isSemimartingaleIntegral_const_process (h𝓕 : 𝓕.IsCompleteFor P)
    {c : Ω → ℝ} (hc : Measurable[𝓕 0] c) {G : ℝ≥0 → Ω → ℝ}
    (hG : Adapted 𝓕 G) (hGc : ∀ᵐ ω ∂P, Continuous fun t ↦ G t ω) :
    IsSemimartingaleIntegral 𝓕 P (fun _ ω ↦ c ω) G (fun _ _ ↦ 0) := by
  obtain ⟨G', hG'strong, hG'c, hGG'⟩ :=
    exists_continuous_indistinguishable h𝓕 hG.stronglyAdapted hGc
  have hG'prog : IsStronglyProgressive 𝓕 G' :=
    hG'strong.isStronglyProgressive_of_continuous hG'c
  let M : ℝ≥0 → Ω → ℝ := fun _ ω ↦ c ω
  have hM : IsContinuousLocalMartingale 𝓕 P M := (isCovariation_const hc).1
  have hMint : IsMartingaleIntegrand 𝓕 P M G' :=
    isMartingaleIntegrand_of_bounded h𝓕 hM hG'prog
      (.of_forall fun ω t ↦ exists_abs_le_of_continuous (hG'c ω) t)
  have hzeroLM : IsContinuousLocalMartingale 𝓕 P (fun _ _ ↦ (0 : ℝ)) :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const).1
  have hIst : IsStochasticIntegral 𝓕 P M G' (fun _ _ ↦ (0 : ℝ)) := by
    refine ⟨hM, hMint, hzeroLM, .of_forall fun _ ↦ rfl, ?_⟩
    intro N C hN hC
    have hC0 : IsCovariation 𝓕 P M N (fun _ _ ↦ (0 : ℝ)) :=
      (isCovariation_const hc).2.2 N hN
    have hCind : Indistinguishable P C (fun _ _ ↦ (0 : ℝ)) :=
      isCovariation_unique h𝓕 hM hN hC hC0
    have hFin : Indistinguishable P (finiteVariationIntegral G' C) (fun _ _ ↦ (0 : ℝ)) := by
      have hpm := (pathMeasure_congr_of_indistinguishable hCind).2.2 G'
      filter_upwards [hpm] with ω hω t
      rw [hω t]
      exact finiteVariationIntegral_zero_right G' t ω
    have hzeroCov : IsCovariation 𝓕 P (fun _ _ ↦ (0 : ℝ)) N (fun _ _ ↦ (0 : ℝ)) :=
      (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const).2.2 N hN
    exact IsCovariation.congr h𝓕 hzeroCov (Indistinguishable.refl P _)
      (Indistinguishable.refl P N) hFin.symm
  have hSM' : IsSemimartingaleIntegral 𝓕 P M G' (fun _ _ ↦ (0 : ℝ)) :=
    (isSemimartingaleIntegral_special_cases (V := G') (Y := fun _ _ ↦ (0 : ℝ)) h𝓕).1 M hM hMint |>.mpr hIst
  have hadaptedM : Adapted 𝓕 M := by
    intro t
    exact hc.mono (𝓕.mono (show (0 : ℝ≥0) ≤ t from zero_le)) le_rfl
  have hdec : IsContinuousSemimartingaleDecomposition 𝓕 P M M (fun _ _ ↦ (0 : ℝ)) :=
    { adapted := hadaptedM
      isContinuousLocalMartingale := hM
      adapted_variation := adapted_const 𝓕 (0 : ℝ)
      continuous_variation := .of_forall fun _ ↦ continuous_const
      zero_variation := .of_forall fun _ ↦ rfl
      hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero (P := P)
      indistinguishable := .of_forall fun _ _ ↦ by simp }
  have hEq : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M (fun _ _ ↦ (0 : ℝ)) ω, G' s ω = G s ω := by
    filter_upwards [hGG'] with ω hω
    exact ae_of_all _ fun s ↦ (hω s).symm
  exact IsSemimartingaleIntegral.congr_ae h𝓕 hdec hSM' hEq

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Two integrands that are equal everywhere have the same semimartingale integrals. -/
theorem IsSemimartingaleIntegral.congr_integrand
    {X V V' Y : ℝ≥0 → Ω → ℝ} (h : IsSemimartingaleIntegral 𝓕 P X V Y)
    (hVV' : ∀ t ω, V t ω = V' t ω) :
    IsSemimartingaleIntegral 𝓕 P X V' Y := by
  obtain ⟨M, A, W, I, hXdec, hI, hAV, hVW, hY⟩ := h
  refine ⟨M, A, W, I, hXdec, hI, hAV, ?_, hY⟩
  filter_upwards [hVW] with ω hω
  filter_upwards [hω] with s hs
  rw [← hVV' s ω]
  exact hs

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Changing an integrand almost surely at every time does not change whether a process is a version
of the integral. -/
private lemma IsSemimartingaleIntegral.congr_integrand_ae
    {X V V' Y : ℝ≥0 → Ω → ℝ} (h : IsSemimartingaleIntegral 𝓕 P X V Y)
    (hVV' : ∀ᵐ ω ∂P, ∀ t, V t ω = V' t ω) :
    IsSemimartingaleIntegral 𝓕 P X V' Y := by
  obtain ⟨M, A, W, I, hXdec, hI, hAV, hVW, hY⟩ := h
  refine ⟨M, A, W, I, hXdec, hI, hAV, ?_, hY⟩
  filter_upwards [hVW, hVV'] with ω hω hω'
  filter_upwards [hω] with s hs
  rw [← hω' s]
  exact hs

/-- An integral against a pure finite-variation continuous semi-martingale is itself a pure
finite-variation continuous semi-martingale. -/
private lemma isContinuousSemimartingaleDecomposition_of_finiteVariationIntegral (h𝓕 : 𝓕.IsCompleteFor P)
    {A V Y : ℝ≥0 → Ω → ℝ}
    (hA : IsContinuousSemimartingaleDecomposition 𝓕 P A (fun _ _ ↦ 0) A)
    (hVad : Adapted 𝓕 V) (hVc : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω)
    (hY : IsSemimartingaleIntegral 𝓕 P A V Y) :
    IsContinuousSemimartingaleDecomposition 𝓕 P Y (fun _ _ ↦ 0) Y := by
  obtain ⟨V', hV'strong, hV'cont, hVV'⟩ :=
    exists_continuous_indistinguishable h𝓕 hVad.stronglyAdapted hVc
  have hV'prog : IsStronglyProgressive 𝓕 V' := hV'strong.isStronglyProgressive_of_continuous hV'cont
  have hV'bounded : ∀ᵐ ω ∂P, ∀ t, ∃ C : ℝ, ∀ s ≤ t, |V' s ω| ≤ C :=
    .of_forall fun ω t ↦ exists_abs_le_of_continuous (hV'cont ω) t
  have hAV' : IsVariationIntegrand 𝓕 P A V' :=
    isVariationIntegrand_of_bounded hA.continuous_variation hA.hasLocallyFiniteVariation hV'prog hV'bounded
  have hEq : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P (fun _ _ ↦ (0 : ℝ)) A ω, V s ω = V' s ω := by
    filter_upwards [hVV'] with ω hω
    exact ae_of_all _ fun s ↦ hω s
  have hY' : IsSemimartingaleIntegral 𝓕 P A V' Y := IsSemimartingaleIntegral.congr_ae h𝓕 hA hY hEq
  have hYind : Indistinguishable P Y (finiteVariationIntegral V' A) :=
    ((isSemimartingaleIntegral_special_cases (V := V') (Y := Y) h𝓕).2 A hA hAV').mp hY'
  have hF := finiteVariationIntegral_adapted_continuous_zero_and_hasLocallyFiniteVariation h𝓕
    hA.adapted_variation hA.continuous_variation hA.hasLocallyFiniteVariation hAV'
  have hFdec : IsContinuousSemimartingaleDecomposition 𝓕 P (finiteVariationIntegral V' A)
      (fun _ _ ↦ 0) (finiteVariationIntegral V' A) :=
    { adapted := hF.1
      isContinuousLocalMartingale := (isCovariation_const (ξ := fun _ ↦ 0) measurable_const).1
      adapted_variation := hF.1
      continuous_variation := hF.2.1
      zero_variation := hF.2.2.1
      hasLocallyFiniteVariation := hF.2.2.2
      indistinguishable := .of_forall fun _ _ ↦ by simp }
  exact IsContinuousSemimartingaleDecomposition.congr h𝓕 hFdec hYind.symm
    (Indistinguishable.refl P _) hYind.symm

omit [IsProbabilityMeasure P] in
/-- Associativity of the Stieltjes integral for almost surely continuous integrands along an almost
surely continuous path of locally finite variation. -/
private lemma finiteVariationIntegral_assoc_of_continuous
    {A U V : ℝ≥0 → Ω → ℝ}
    (hAvar : HasLocallyFiniteVariation P A) (hAc : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω)
    (hUc : ∀ᵐ ω ∂P, Continuous fun t ↦ U t ω)
    (hVc : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω) :
    Indistinguishable P (finiteVariationIntegral U (finiteVariationIntegral V A))
      (finiteVariationIntegral (fun t ω ↦ U t ω * V t ω) A) := by
  filter_upwards [hAvar, hAc, hUc, hVc] with ω hAvarω hAcω hUcω hVcω t
  have hrc : IsRightContinuous fun s ↦ A s ω := hAcω.isRightContinuous
  have hVint : ∀ s : ℝ≥0, IntegrableOn (fun r ↦ V r ω) (Set.Ioc 0 s)
      (pathVariationMeasure fun r ↦ A r ω) := fun s ↦
    Kallenberg.Internal.BrownianCalculus.integrableOn_pathVariationMeasure_of_continuous_of_rightContinuous
      hAvarω hrc hVcω s
  have hUVint : IntegrableOn (fun r ↦ U r ω * V r ω) (Set.Ioc 0 t)
      (pathVariationMeasure fun r ↦ A r ω) :=
    Kallenberg.Internal.BrownianCalculus.integrableOn_pathVariationMeasure_of_continuous_of_rightContinuous
      hAvarω hrc (hUcω.mul hVcω) t
  simp only [finiteVariationIntegral]
  exact pathIntegral_pathIntegral hAvarω hrc hVint hUVint

omit [IsProbabilityMeasure P] in
/-- Linearity of the Stieltjes integral in the integrator for almost surely continuous integrands.
-/
private lemma finiteVariationIntegral_add_integrator_of_continuous
    {A B U : ℝ≥0 → Ω → ℝ}
    (hAvar : HasLocallyFiniteVariation P A) (hAc : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω)
    (hBvar : HasLocallyFiniteVariation P B) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hUc : ∀ᵐ ω ∂P, Continuous fun t ↦ U t ω) :
    Indistinguishable P (finiteVariationIntegral U (fun t ω ↦ A t ω + B t ω))
      (fun t ω ↦ finiteVariationIntegral U A t ω + finiteVariationIntegral U B t ω) := by
  filter_upwards [hAvar, hAc, hBvar, hBc, hUc] with ω hAvarω hAcω hBvarω hBcω hUcω t
  have hrcA : IsRightContinuous fun s ↦ A s ω := hAcω.isRightContinuous
  have hrcB : IsRightContinuous fun s ↦ B s ω := hBcω.isRightContinuous
  have hAint : IntegrableOn (fun s ↦ U s ω) (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ A s ω) :=
    Kallenberg.Internal.BrownianCalculus.integrableOn_pathVariationMeasure_of_continuous_of_rightContinuous
      hAvarω hrcA hUcω t
  have hBint : IntegrableOn (fun s ↦ U s ω) (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ B s ω) :=
    Kallenberg.Internal.BrownianCalculus.integrableOn_pathVariationMeasure_of_continuous_of_rightContinuous
      hBvarω hrcB hUcω t
  simp only [finiteVariationIntegral]
  exact pathIntegral_add_integrator hAvarω hrcA hBvarω hrcB hAint hBint

omit [IsProbabilityMeasure P] in
/-- The Stieltjes integral of `1` against a continuous path of locally finite variation vanishing at
`0` is the path itself. -/
private lemma finiteVariationIntegral_one_eq_of_zero_time {A : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω)
    (hvar : HasLocallyFiniteVariation P A)
    (hzero : ∀ᵐ ω ∂P, A 0 ω = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, finiteVariationIntegral (fun _ _ ↦ (1 : ℝ)) A t ω = A t ω := by
  filter_upwards [finiteVariationIntegral_one_eq_sub hcont hvar, hzero] with ω hω h0 t
  rw [hω t, h0, sub_zero]

omit [𝓕.IsRightContinuous] in
/-- The inverse exponential `R = exp (-(V - V_0) + C / 2)` is adapted when `V` and `C` are adapted.
-/
private lemma inv_realExponential_adapted {V C : ℝ≥0 → Ω → ℝ}
    (hV : Adapted 𝓕 V) (hC : Adapted 𝓕 C) :
    Adapted 𝓕 (fun t ω ↦ (realExponential (fun s ω ↦ V s ω - V 0 ω) C t ω)⁻¹) := by
  intro t
  have hV0 : Measurable[𝓕 t] (V 0) :=
    (hV 0).mono (𝓕.mono (show (0 : ℝ≥0) ≤ t from zero_le)) le_rfl
  have hmeas : Measurable[𝓕 t] (fun ω ↦ -(V t ω - V 0 ω) + C t ω / 2) :=
    (((hV t).sub hV0).neg).add ((hC t).div_const 2)
  have h := Real.continuous_exp.measurable.comp hmeas
  change Measurable[𝓕 t] (fun ω ↦ (realExponential (fun s ω ↦ V s ω - V 0 ω) C t ω)⁻¹)
  have hfun : (fun ω ↦ (realExponential (fun s ω ↦ V s ω - V 0 ω) C t ω)⁻¹) =
      fun ω ↦ Real.exp (-(V t ω - V 0 ω) + C t ω / 2) := by
    funext ω
    exact inv_realExponential_eq V C t ω
  rw [hfun]
  exact h

omit [IsProbabilityMeasure P] in
/-- The inverse exponential `R = exp (-(V - V_0) + C / 2)` has almost surely continuous paths when
`V` and `C` do. -/
private lemma inv_realExponential_continuous {V C : ℝ≥0 → Ω → ℝ}
    (hV : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω)
    (hC : ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ (realExponential (fun s ω ↦ V s ω - V 0 ω) C t ω)⁻¹ := by
  filter_upwards [hV, hC] with ω hVc hCc
  have hcont : Continuous fun t ↦ Real.exp (-(V t ω - V 0 ω) + C t ω / 2) :=
    Real.continuous_exp.comp (((hVc.sub continuous_const).neg).add (hCc.div_const 2))
  refine hcont.congr fun t ↦ ?_
  exact (inv_realExponential_eq V C t ω).symm

/-! #### Forward direction: the exponential formula solves the linear equation -/

/-- The formula `X = Z (ξ + K)` defines a solution of `dX = dU + X dV` started at `ξ`, for any
version `K` of the integral `R · (U - D)`. -/
private lemma linearEquationSolution_of_integral (h𝓕 : 𝓕.IsCompleteFor P)
    {U V C D : ℝ≥0 → Ω → ℝ} (hU : IsContinuousSemimartingale 𝓕 P U)
    (hV : IsContinuousSemimartingale 𝓕 P V) (hC : IsSemimartingaleCovariation 𝓕 P V V C)
    (hD : IsSemimartingaleCovariation 𝓕 P U V D)
    {ξ : Ω → ℝ} (hξ : Measurable[𝓕 0] ξ) {K : ℝ≥0 → Ω → ℝ}
    (hK : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ U t ω - D t ω)
      (fun t ω ↦ (realExponential (fun s ω ↦ V s ω - V 0 ω) C t ω)⁻¹) K) :
    IsLinearEquationSolution 𝓕 P U V
      (fun t ω ↦ realExponential (fun s ω ↦ V s ω - V 0 ω) C t ω * (ξ ω + K t ω)) ∧
      ∀ᵐ ω ∂P,
        realExponential (fun s ω ↦ V s ω - V 0 ω) C 0 ω * (ξ ω + K 0 ω) = ξ ω := by
  let V' : ℝ≥0 → Ω → ℝ := fun t ω ↦ V t ω - V 0 ω
  let Z : ℝ≥0 → Ω → ℝ := realExponential V' C
  let R : ℝ≥0 → Ω → ℝ := fun t ω ↦ (Z t ω)⁻¹
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ U t ω - D t ω
  let G : ℝ≥0 → Ω → ℝ := fun t ω ↦ ξ ω + K t ω
  let S : ℝ≥0 → Ω → ℝ := fun t ω ↦ Z t ω * G t ω
  let JZ : ℝ≥0 → Ω → ℝ := fun t ω ↦ Z t ω - 1
  have hZ : IsSemimartingaleIntegral 𝓕 P V Z JZ := by
    simpa only [V', Z, JZ] using isSemimartingaleIntegral_realExponential h𝓕 hV hC
  have hKWR : IsSemimartingaleIntegral 𝓕 P W R K := by
    simpa only [W, R, Z, V'] using hK
  have hVad : Adapted 𝓕 V := IsContinuousSemimartingale.adapted hV
  have hVc : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω := IsContinuousSemimartingale.continuous hV
  have hCad : Adapted 𝓕 C := IsSemimartingaleCovariation.adapted hC
  have hCc : ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω := IsSemimartingaleCovariation.continuous hC
  have hC0 : ∀ᵐ ω ∂P, C 0 ω = 0 := IsSemimartingaleCovariation.zero_time hC
  have hDad : Adapted 𝓕 D := IsSemimartingaleCovariation.adapted hD
  have hDc : ∀ᵐ ω ∂P, Continuous fun t ↦ D t ω := IsSemimartingaleCovariation.continuous hD
  have hD0 : ∀ᵐ ω ∂P, D 0 ω = 0 := IsSemimartingaleCovariation.zero_time hD
  have hDvar : HasLocallyFiniteVariation P D := IsSemimartingaleCovariation.hasLocallyFiniteVariation hD
  have hZad : Adapted 𝓕 Z := realExponential_adapted hVad hCad
  have hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω := realExponential_continuous hVc hCc
  have hRad : Adapted 𝓕 R := inv_realExponential_adapted hVad hCad
  have hRc : ∀ᵐ ω ∂P, Continuous fun t ↦ R t ω := inv_realExponential_continuous hVc hCc
  have hZ0 : ∀ᵐ ω ∂P, Z 0 ω = 1 := by
    filter_upwards [hC0] with ω hω
    simp [Z, V', realExponential, hω]
  have hK0 : ∀ᵐ ω ∂P, K 0 ω = 0 := IsSemimartingaleIntegral.zero_time hKWR
  have hKsm : IsContinuousSemimartingale 𝓕 P K :=
    (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hKWR).2
  have hKad : Adapted 𝓕 K := IsContinuousSemimartingale.adapted hKsm
  have hKc : ∀ᵐ ω ∂P, Continuous fun t ↦ K t ω := IsContinuousSemimartingale.continuous hKsm
  have hDsm : IsContinuousSemimartingale 𝓕 P D := isContinuousSemimartingale_of_covariation hD
  have hWraw : IsContinuousSemimartingale 𝓕 P (fun t ω ↦ U t ω + (-1 : ℝ) * D t ω) :=
    IsContinuousSemimartingale.add h𝓕 hU (IsContinuousSemimartingale.const_mul hDsm (-1))
  have hWsm : IsContinuousSemimartingale 𝓕 P W :=
    IsContinuousSemimartingale.congr h𝓕 hWraw (.of_forall fun ω t ↦ by simp only [W]; ring)
  have hJZsm : IsContinuousSemimartingale 𝓕 P JZ :=
    (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hZ).2
  have hZraw : IsContinuousSemimartingale 𝓕 P (fun t ω ↦ JZ t ω + (1 : ℝ)) :=
    IsContinuousSemimartingale.add_const h𝓕 hJZsm measurable_const
  have hZsm : IsContinuousSemimartingale 𝓕 P Z :=
    IsContinuousSemimartingale.congr h𝓕 hZraw (.of_forall fun ω t ↦ by simp only [JZ]; ring)
  have hGraw : IsContinuousSemimartingale 𝓕 P (fun t ω ↦ K t ω + ξ ω) :=
    IsContinuousSemimartingale.add_const h𝓕 hKsm hξ
  have hGsm : IsContinuousSemimartingale 𝓕 P G :=
    IsContinuousSemimartingale.congr h𝓕 hGraw (.of_forall fun ω t ↦ by simp only [G]; ring)
  have hGad : Adapted 𝓕 G := IsContinuousSemimartingale.adapted hGsm
  have hGc : ∀ᵐ ω ∂P, Continuous fun t ↦ G t ω := IsContinuousSemimartingale.continuous hGsm
  have hSad : Adapted 𝓕 S := hZad.mul hGad
  have hSc : ∀ᵐ ω ∂P, Continuous fun t ↦ S t ω := by
    filter_upwards [hZc, hGc] with ω h1 h2 using h1.mul h2
  -- `[W, V] = D`
  have hDzero : IsSemimartingaleCovariation 𝓕 P D V (fun _ _ ↦ 0) := by
    have hVD0 : IsSemimartingaleCovariation 𝓕 P V D (fun _ _ ↦ 0) :=
      isSemimartingaleCovariation_of_finiteVariation h𝓕 hV
        (isContinuousSemimartingaleDecomposition_of_covariation hD) (.of_forall fun _ _ ↦ rfl)
    exact isSemimartingaleCovariation_comm.mp hVD0
  have hUDV_raw := isSemimartingaleCovariation_linear h𝓕 hD hDzero (1 : ℝ) (-1 : ℝ)
  have hUDV : IsSemimartingaleCovariation 𝓕 P W V D := by
    refine isSemimartingaleCovariation_congr h𝓕 hUDV_raw ?_ (Indistinguishable.refl P V) ?_
    · exact .of_forall fun ω t ↦ by simp only [W]; ring
    · exact .of_forall fun ω t ↦ by simp
  -- `[W, Z] = Z · D`
  have hWJZ : IsSemimartingaleCovariation 𝓕 P W JZ (finiteVariationIntegral Z D) :=
    isSemimartingaleCovariation_integral h𝓕 hWsm hV hZad hZc hZ hUDV
  have hW1 : IsSemimartingaleCovariation 𝓕 P W (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ 0) :=
    isSemimartingaleCovariation_const_right h𝓕 hWsm measurable_const
  have hWZlin := isSemimartingaleCovariation_linear_right h𝓕 hW1 hWJZ (1 : ℝ) (1 : ℝ)
  have hWZ_cov : IsSemimartingaleCovariation 𝓕 P W Z (finiteVariationIntegral Z D) := by
    refine isSemimartingaleCovariation_congr h𝓕 hWZlin (Indistinguishable.refl P W) ?_ ?_
    · exact .of_forall fun ω t ↦ by simp only [JZ]; ring
    · exact .of_forall fun ω t ↦ by simp
  have hZW_cov : IsSemimartingaleCovariation 𝓕 P Z W (finiteVariationIntegral Z D) :=
    isSemimartingaleCovariation_comm.mp hWZ_cov
  -- `[Z, K] = R · (Z · D) = D`
  have hZK_raw : IsSemimartingaleCovariation 𝓕 P Z K
      (finiteVariationIntegral R (finiteVariationIntegral Z D)) :=
    isSemimartingaleCovariation_integral h𝓕 hZsm hWsm hRad hRc hKWR hZW_cov
  have hRZ : ∀ t ω, R t ω * Z t ω = (1 : ℝ) := by
    intro t ω
    simpa only [R, Z, V', mul_comm] using realExponential_mul_inv V C t ω
  have hFassoc := finiteVariationIntegral_assoc_of_continuous (A := D) (U := R) (V := Z)
    hDvar hDc hRc hZc
  have hRZint : Indistinguishable P (finiteVariationIntegral (fun t ω ↦ R t ω * Z t ω) D)
      (finiteVariationIntegral (fun _ _ ↦ (1 : ℝ)) D) :=
    Kallenberg.Internal.BrownianCalculus.finiteVariationIntegral_congr_fun hRZ
  have hF1 : Indistinguishable P (finiteVariationIntegral (fun _ _ ↦ (1 : ℝ)) D) D :=
    finiteVariationIntegral_one_eq_of_zero_time hDc hDvar hD0
  have hF_ind : Indistinguishable P (finiteVariationIntegral R (finiteVariationIntegral Z D)) D :=
    hFassoc.trans (hRZint.trans hF1)
  have hZK : IsSemimartingaleCovariation 𝓕 P Z K D :=
    isSemimartingaleCovariation_congr h𝓕 hZK_raw (Indistinguishable.refl P Z)
      (Indistinguishable.refl P K) hF_ind
  -- `[Z, G] = D`
  have hZconst : IsSemimartingaleCovariation 𝓕 P Z (fun _ ω ↦ ξ ω) (fun _ _ ↦ 0) :=
    isSemimartingaleCovariation_const_right h𝓕 hZsm hξ
  have hZGlin := isSemimartingaleCovariation_linear_right h𝓕 hZconst hZK (1 : ℝ) (1 : ℝ)
  have hZGcov : IsSemimartingaleCovariation 𝓕 P Z G D := by
    refine isSemimartingaleCovariation_congr h𝓕 hZGlin (Indistinguishable.refl P Z) ?_ ?_
    · exact .of_forall fun ω t ↦ by simp only [G]; ring
    · exact .of_forall fun ω t ↦ by simp
  -- `Z · G = W - W_0`
  let J_W : ℝ≥0 → Ω → ℝ := fun t ω ↦ W t ω - W 0 ω
  have hJ_W : IsSemimartingaleIntegral 𝓕 P W (fun _ _ ↦ (1 : ℝ)) J_W :=
    isSemimartingaleIntegral_one h𝓕 hWsm
  have hJ_W' : IsSemimartingaleIntegral 𝓕 P W (fun t ω ↦ Z t ω * R t ω) J_W := by
    refine IsSemimartingaleIntegral.congr_integrand hJ_W ?_
    intro t ω
    simp only [Z, R, V']
    exact (realExponential_mul_inv V C t ω).symm
  have hKZ_JW : IsSemimartingaleIntegral 𝓕 P K Z J_W :=
    (IsSemimartingaleIntegral.chain h𝓕 hZad hZc hKWR J_W).mpr hJ_W'
  have hKG_add : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ K t ω + ξ ω) Z J_W :=
    (isSemimartingaleIntegral_add_const_process_iff h𝓕 hKsm hξ (V := Z) (Y := J_W)).mpr hKZ_JW
  have hI_ZG : IsSemimartingaleIntegral 𝓕 P G Z J_W := by
    refine IsSemimartingaleIntegral.congr h𝓕 hKG_add ?_ (Indistinguishable.refl P J_W)
    exact .of_forall fun ω t ↦ by simp only [G]; ring
  -- `G · Z = S · V`
  obtain ⟨J_S, hJ_S⟩ := (exists_isSemimartingaleIntegral_of_continuous h𝓕 hV hSad).2 hSc
  have hJ_S_GZ : IsSemimartingaleIntegral 𝓕 P V (fun t ω ↦ G t ω * Z t ω) J_S := by
    refine IsSemimartingaleIntegral.congr_integrand hJ_S ?_
    intro t ω
    simp only [S]
    ring
  have hJZ_G : IsSemimartingaleIntegral 𝓕 P JZ G J_S :=
    (IsSemimartingaleIntegral.chain h𝓕 hGad hGc hZ J_S).mpr hJ_S_GZ
  have hG1 : IsSemimartingaleIntegral 𝓕 P (fun _ _ ↦ (1 : ℝ)) G (fun _ _ ↦ 0) :=
    isSemimartingaleIntegral_const_process h𝓕 (c := fun _ : Ω ↦ (1 : ℝ)) measurable_const hGad hGc
  have hlinZ := IsSemimartingaleIntegral.linear_integrator h𝓕 hGad hGc hG1 hJZ_G (1 : ℝ) (1 : ℝ)
  have hJ_ZG : IsSemimartingaleIntegral 𝓕 P Z G J_S := by
    refine IsSemimartingaleIntegral.congr h𝓕 hlinZ ?_ ?_
    · exact .of_forall fun ω t ↦ by simp only [JZ]; ring
    · exact .of_forall fun ω t ↦ by simp
  -- Product rule and final simplification
  have hparts := integration_by_parts h𝓕 hI_ZG hJ_ZG hZGcov
  have hS_eq : Indistinguishable P S (fun t ω ↦ ξ ω + (U t ω - U 0 ω) + J_S t ω) := by
    filter_upwards [hparts.1, hZ0, hK0, hD0] with ω hω hZ0ω hK0ω hD0ω t
    have ht := hω t
    simp only [G, W, J_W] at ht
    rw [hZ0ω, hK0ω, hD0ω] at ht
    linarith
  have hS0_eq : ∀ᵐ ω ∂P, S 0 ω = ξ ω := by
    filter_upwards [hZ0, hK0] with ω hZ0ω hK0ω
    simp [S, G, hZ0ω, hK0ω]
  have hsol : IsLinearEquationSolution 𝓕 P U V S :=
    { adapted := hSad
      exists_integral := ⟨J_S, hJ_S, by
        filter_upwards [hS_eq, hS0_eq] with ω hω h0 t
        rw [show S t ω = ξ ω + (U t ω - U 0 ω) + J_S t ω from hω t, show S 0 ω = ξ ω from h0]⟩ }
  simpa only [S, Z, G, V'] using ⟨hsol, hS0_eq⟩

/-! #### Uniqueness: every solution started at `ξ` is the exponential formula -/

/-- Any solution of `dX = dU + X dV` started at `ξ` is indistinguishable from `Z (ξ + K)`. -/
private lemma indistinguishable_of_linearEquationSolution (h𝓕 : 𝓕.IsCompleteFor P)
    {U V C D : ℝ≥0 → Ω → ℝ} (hU : IsContinuousSemimartingale 𝓕 P U)
    (hV : IsContinuousSemimartingale 𝓕 P V) (hC : IsSemimartingaleCovariation 𝓕 P V V C)
    (hD : IsSemimartingaleCovariation 𝓕 P U V D)
    {ξ : Ω → ℝ} {K X : ℝ≥0 → Ω → ℝ}
    (hK : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ U t ω - D t ω)
      (fun t ω ↦ (realExponential (fun s ω ↦ V s ω - V 0 ω) C t ω)⁻¹) K)
    (hXsol : IsLinearEquationSolution 𝓕 P U V X)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = ξ ω) :
    Indistinguishable P X
      (fun t ω ↦ realExponential (fun s ω ↦ V s ω - V 0 ω) C t ω * (ξ ω + K t ω)) := by
  let V' : ℝ≥0 → Ω → ℝ := fun t ω ↦ V t ω - V 0 ω
  let Z : ℝ≥0 → Ω → ℝ := realExponential V' C
  let R : ℝ≥0 → Ω → ℝ := fun t ω ↦ (Z t ω)⁻¹
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ U t ω - D t ω
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ X t ω * R t ω
  let JZ : ℝ≥0 → Ω → ℝ := fun t ω ↦ Z t ω - 1
  have hZ : IsSemimartingaleIntegral 𝓕 P V Z JZ := by
    simpa only [V', Z, JZ] using isSemimartingaleIntegral_realExponential h𝓕 hV hC
  have hKWR : IsSemimartingaleIntegral 𝓕 P W R K := by
    simpa only [W, R, Z, V'] using hK
  have hVad : Adapted 𝓕 V := IsContinuousSemimartingale.adapted hV
  have hVc : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω := IsContinuousSemimartingale.continuous hV
  have hCad : Adapted 𝓕 C := IsSemimartingaleCovariation.adapted hC
  have hCc : ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω := IsSemimartingaleCovariation.continuous hC
  have hC0 : ∀ᵐ ω ∂P, C 0 ω = 0 := IsSemimartingaleCovariation.zero_time hC
  have hCvar : HasLocallyFiniteVariation P C := IsSemimartingaleCovariation.hasLocallyFiniteVariation hC
  have hDad : Adapted 𝓕 D := IsSemimartingaleCovariation.adapted hD
  have hDc : ∀ᵐ ω ∂P, Continuous fun t ↦ D t ω := IsSemimartingaleCovariation.continuous hD
  have hD0 : ∀ᵐ ω ∂P, D 0 ω = 0 := IsSemimartingaleCovariation.zero_time hD
  have hDvar : HasLocallyFiniteVariation P D := IsSemimartingaleCovariation.hasLocallyFiniteVariation hD
  have hCdec : IsContinuousSemimartingaleDecomposition 𝓕 P C (fun _ _ ↦ 0) C :=
    isContinuousSemimartingaleDecomposition_of_covariation hC
  have hDdec : IsContinuousSemimartingaleDecomposition 𝓕 P D (fun _ _ ↦ 0) D :=
    isContinuousSemimartingaleDecomposition_of_covariation hD
  have hCsm : IsContinuousSemimartingale 𝓕 P C := isContinuousSemimartingale_of_covariation hC
  have hDsm : IsContinuousSemimartingale 𝓕 P D := isContinuousSemimartingale_of_covariation hD
  have hZad : Adapted 𝓕 Z := realExponential_adapted hVad hCad
  have hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω := realExponential_continuous hVc hCc
  have hRad : Adapted 𝓕 R := inv_realExponential_adapted hVad hCad
  have hRc : ∀ᵐ ω ∂P, Continuous fun t ↦ R t ω := inv_realExponential_continuous hVc hCc
  have hZ0 : ∀ᵐ ω ∂P, Z 0 ω = 1 := by
    filter_upwards [hC0] with ω hω
    simp [Z, V', realExponential, hω]
  have hK0 : ∀ᵐ ω ∂P, K 0 ω = 0 := IsSemimartingaleIntegral.zero_time hKWR
  have hKsm : IsContinuousSemimartingale 𝓕 P K :=
    (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hKWR).2
  have hWraw : IsContinuousSemimartingale 𝓕 P (fun t ω ↦ U t ω + (-1 : ℝ) * D t ω) :=
    IsContinuousSemimartingale.add h𝓕 hU (IsContinuousSemimartingale.const_mul hDsm (-1))
  have hWsm : IsContinuousSemimartingale 𝓕 P W :=
    IsContinuousSemimartingale.congr h𝓕 hWraw (.of_forall fun ω t ↦ by simp only [W]; ring)
  -- `X` is a continuous semi-martingale
  obtain ⟨J_X, hJ_X, hXind⟩ := hXsol.exists_integral
  have hXad : Adapted 𝓕 X := hXsol.adapted
  have hX0meas : Measurable[𝓕 0] (X 0) := hXad 0
  have hU0meas : Measurable[𝓕 0] (U 0) := IsContinuousSemimartingale.adapted hU 0
  have hJ_X_sm : IsContinuousSemimartingale 𝓕 P J_X :=
    (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hJ_X).2
  have hXeq : Indistinguishable P X
      (fun t ω ↦ (X 0 ω - U 0 ω) + (U t ω + J_X t ω)) :=
    hXind.trans (.of_forall fun ω t ↦ by ring)
  have hXraw : IsContinuousSemimartingale 𝓕 P
      (fun t ω ↦ (X 0 ω - U 0 ω) + (U t ω + J_X t ω)) := by
    have hUX := IsContinuousSemimartingale.add h𝓕 hU hJ_X_sm
    have h := IsContinuousSemimartingale.add_const h𝓕 hUX (hX0meas.sub hU0meas)
    exact IsContinuousSemimartingale.congr h𝓕 h (.of_forall fun ω t ↦ by simp only [Pi.sub_apply]; ring)
  have hXsm : IsContinuousSemimartingale 𝓕 P X :=
    IsContinuousSemimartingale.congr h𝓕 hXraw hXeq.symm
  have hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := IsContinuousSemimartingale.continuous hXsm
  have hYad : Adapted 𝓕 Y := hXad.mul hRad
  have hYc : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω := by
    filter_upwards [hXc, hRc] with ω h1 h2 using h1.mul h2
  -- Data for `R = 1 - R · V + R · C`
  obtain ⟨J_RV, hRV_int, hRC_int, hReq⟩ :=
    isSemimartingaleIntegral_inv_realExponential h𝓕 hV hC
  have hRV_int' : IsSemimartingaleIntegral 𝓕 P V R J_RV := by
    simpa only [V', Z, R] using hRV_int
  have hRC_int' : IsSemimartingaleIntegral 𝓕 P C R (finiteVariationIntegral R C) := by
    simpa only [V', Z, R] using hRC_int
  have hReq' : Indistinguishable P R
      (fun t ω ↦ (1 : ℝ) + (-J_RV t ω + finiteVariationIntegral R C t ω)) := by
    simpa only [V', Z, R] using hReq
  have hJ_RV_sm : IsContinuousSemimartingale 𝓕 P J_RV :=
    (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hRV_int').2
  have hJ_RC_sm : IsContinuousSemimartingale 𝓕 P (finiteVariationIntegral R C) :=
    (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hRC_int').2
  have hRraw : IsContinuousSemimartingale 𝓕 P
      (fun t ω ↦ (1 : ℝ) + ((-1 : ℝ) * J_RV t ω + finiteVariationIntegral R C t ω)) :=
    IsContinuousSemimartingale.add h𝓕
      (isContinuousSemimartingale_const (P := P) (𝓕 := 𝓕) (1 : ℝ))
      (IsContinuousSemimartingale.add h𝓕
        (IsContinuousSemimartingale.const_mul hJ_RV_sm (-1)) hJ_RC_sm)
  have hRraw_eq1 : Indistinguishable P
      (fun t ω ↦ (1 : ℝ) + ((-1 : ℝ) * J_RV t ω + finiteVariationIntegral R C t ω))
      (fun t ω ↦ (1 : ℝ) + (-J_RV t ω + finiteVariationIntegral R C t ω)) :=
    .of_forall fun ω t ↦ by ring
  have hRsm : IsContinuousSemimartingale 𝓕 P R :=
    IsContinuousSemimartingale.congr h𝓕 hRraw (hRraw_eq1.trans hReq'.symm)
  -- `[X, V] = D + X · C`
  let FXC : ℝ≥0 → Ω → ℝ := fun t ω ↦ finiteVariationIntegral X C t ω
  let CXV : ℝ≥0 → Ω → ℝ := fun t ω ↦ D t ω + FXC t ω
  have hCXV_const : IsSemimartingaleCovariation 𝓕 P (fun _ ω ↦ X 0 ω - U 0 ω) V (fun _ _ ↦ 0) :=
    isSemimartingaleCovariation_comm.mp
      (isSemimartingaleCovariation_const_right h𝓕 hV (hX0meas.sub hU0meas))
  have hVJX : IsSemimartingaleCovariation 𝓕 P V J_X FXC :=
    isSemimartingaleCovariation_integral h𝓕 hV hV hXad hXc hJ_X hC
  have hJXV : IsSemimartingaleCovariation 𝓕 P J_X V FXC :=
    isSemimartingaleCovariation_comm.mp hVJX
  have hUJX : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ U t ω + J_X t ω) V CXV := by
    have h := isSemimartingaleCovariation_linear h𝓕 hD hJXV (1 : ℝ) (1 : ℝ)
    refine isSemimartingaleCovariation_congr h𝓕 h ?_ (Indistinguishable.refl P V) ?_
    · exact .of_forall fun ω t ↦ by ring
    · exact .of_forall fun ω t ↦ by simp only [CXV, FXC]; ring
  have hConstAdd : IsSemimartingaleCovariation 𝓕 P
      (fun t ω ↦ (X 0 ω - U 0 ω) + (U t ω + J_X t ω)) V CXV := by
    have h := isSemimartingaleCovariation_linear h𝓕 hCXV_const hUJX (1 : ℝ) (1 : ℝ)
    refine isSemimartingaleCovariation_congr h𝓕 h ?_ (Indistinguishable.refl P V) ?_
    · exact .of_forall fun ω t ↦ by ring
    · exact .of_forall fun ω t ↦ by simp
  have hCXV : IsSemimartingaleCovariation 𝓕 P X V CXV :=
    isSemimartingaleCovariation_congr h𝓕 hConstAdd hXeq.symm (Indistinguishable.refl P V)
      (Indistinguishable.refl P CXV)
  -- `[X, R] = - R · [X, V]`
  have hXRV : IsSemimartingaleCovariation 𝓕 P X J_RV (finiteVariationIntegral R CXV) :=
    isSemimartingaleCovariation_integral h𝓕 hXsm hV hRad hRc hRV_int' hCXV
  have hJRC_dec : IsContinuousSemimartingaleDecomposition 𝓕 P (finiteVariationIntegral R C)
      (fun _ _ ↦ 0) (finiteVariationIntegral R C) :=
    isContinuousSemimartingaleDecomposition_of_finiteVariationIntegral h𝓕 hCdec hRad hRc hRC_int'
  have hXRC : IsSemimartingaleCovariation 𝓕 P X (finiteVariationIntegral R C) (fun _ _ ↦ 0) :=
    isSemimartingaleCovariation_of_finiteVariation h𝓕 hXsm hJRC_dec (.of_forall fun _ _ ↦ rfl)
  let FinRV : ℝ≥0 → Ω → ℝ := fun t ω ↦ finiteVariationIntegral R CXV t ω
  have hXnegJRV : IsSemimartingaleCovariation 𝓕 P X (fun t ω ↦ -J_RV t ω)
      (fun t ω ↦ -FinRV t ω) := by
    have h := isSemimartingaleCovariation_linear_right h𝓕 hXRV hXRV (-1 : ℝ) (0 : ℝ)
    refine isSemimartingaleCovariation_congr h𝓕 h (Indistinguishable.refl P X) ?_ ?_
    · exact .of_forall fun ω t ↦ by ring
    · exact .of_forall fun ω t ↦ by simp only [FinRV]; ring
  have hXsum_int : IsSemimartingaleCovariation 𝓕 P X
      (fun t ω ↦ (-J_RV t ω) + finiteVariationIntegral R C t ω)
      (fun t ω ↦ -FinRV t ω) := by
    have h := isSemimartingaleCovariation_linear_right h𝓕 hXnegJRV hXRC (1 : ℝ) (1 : ℝ)
    refine isSemimartingaleCovariation_congr h𝓕 h (Indistinguishable.refl P X) ?_ ?_
    · exact .of_forall fun ω t ↦ by ring
    · exact .of_forall fun ω t ↦ by simp only [FinRV]; ring
  have hX1 : IsSemimartingaleCovariation 𝓕 P X (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ 0) :=
    isSemimartingaleCovariation_const_right h𝓕 hXsm measurable_const
  have hX1_sum : IsSemimartingaleCovariation 𝓕 P X
      (fun t ω ↦ (1 : ℝ) + ((-J_RV t ω) + finiteVariationIntegral R C t ω))
      (fun t ω ↦ -FinRV t ω) := by
    have h := isSemimartingaleCovariation_linear_right h𝓕 hX1 hXsum_int (1 : ℝ) (1 : ℝ)
    refine isSemimartingaleCovariation_congr h𝓕 h (Indistinguishable.refl P X) ?_ ?_
    · exact .of_forall fun ω t ↦ by ring
    · exact .of_forall fun ω t ↦ by simp only [FinRV]; ring
  have hX_R : IsSemimartingaleCovariation 𝓕 P X R (fun t ω ↦ -FinRV t ω) := by
    refine isSemimartingaleCovariation_congr h𝓕 hX1_sum (Indistinguishable.refl P X) ?_ ?_
    · refine hReq'.symm.trans ?_
      exact .of_forall fun ω t ↦ by ring
    · exact Indistinguishable.refl P _
  -- Product rule for `Y = X R`
  obtain ⟨J_RX, hJ_RX⟩ := (exists_isSemimartingaleIntegral_of_continuous h𝓕 hRsm hXad).2 hXc
  obtain ⟨J_XR, hJ_XR⟩ := (exists_isSemimartingaleIntegral_of_continuous h𝓕 hXsm hRad).2 hRc
  have hparts := integration_by_parts h𝓕 hJ_RX hJ_XR hX_R
  -- `R · X = J_RU + Y · V`
  have hconst_meas : Measurable[𝓕 0] (fun ω ↦ X 0 ω - U 0 ω) := hX0meas.sub hU0meas
  have hR_const : IsSemimartingaleIntegral 𝓕 P (fun _ ω ↦ X 0 ω - U 0 ω) R (fun _ _ ↦ 0) :=
    isSemimartingaleIntegral_const_process h𝓕 hconst_meas hRad hRc
  obtain ⟨J_RU, hJ_RU⟩ := (exists_isSemimartingaleIntegral_of_continuous h𝓕 hU hRad).2 hRc
  have hConstU : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ (X 0 ω - U 0 ω) + U t ω) R J_RU := by
    have h := IsSemimartingaleIntegral.linear_integrator h𝓕 hRad hRc hR_const hJ_RU (1 : ℝ) (1 : ℝ)
    refine IsSemimartingaleIntegral.congr h𝓕 h ?_ ?_
    · exact .of_forall fun ω t ↦ by ring
    · exact .of_forall fun ω t ↦ by simp
  obtain ⟨J_YV, hJ_YV⟩ := (exists_isSemimartingaleIntegral_of_continuous h𝓕 hV hYad).2 hYc
  have hYV' : IsSemimartingaleIntegral 𝓕 P V (fun t ω ↦ R t ω * X t ω) J_YV := by
    refine IsSemimartingaleIntegral.congr_integrand hJ_YV ?_
    intro t ω
    simp only [Y]
    ring
  have hJX_R : IsSemimartingaleIntegral 𝓕 P J_X R J_YV :=
    (IsSemimartingaleIntegral.chain h𝓕 hRad hRc hJ_X J_YV).mpr hYV'
  have hRX : IsSemimartingaleIntegral 𝓕 P X R (fun t ω ↦ J_RU t ω + J_YV t ω) := by
    have h := IsSemimartingaleIntegral.linear_integrator h𝓕 hRad hRc hConstU hJX_R (1 : ℝ) (1 : ℝ)
    refine IsSemimartingaleIntegral.congr h𝓕 h ?_ ?_
    · have hstep : Indistinguishable P
          (fun t ω ↦ 1 * ((X 0 ω - U 0 ω) + U t ω) + 1 * J_X t ω)
          (fun t ω ↦ (X 0 ω - U 0 ω) + (U t ω + J_X t ω)) :=
        .of_forall fun ω t ↦ by ring
      exact hstep.trans hXeq.symm
    · exact .of_forall fun ω t ↦ by simp
  have hJ_XR_eq : Indistinguishable P J_XR (fun t ω ↦ J_RU t ω + J_YV t ω) :=
    isSemimartingaleIntegral_unique h𝓕 hJ_XR hRX
  -- `X · R = - Y · V + Y · C`
  have hX1_const : IsSemimartingaleIntegral 𝓕 P (fun _ _ ↦ (1 : ℝ)) X (fun _ _ ↦ 0) :=
    isSemimartingaleIntegral_const_process h𝓕 (c := fun _ : Ω ↦ (1 : ℝ)) measurable_const hXad hXc
  have hJX_RV : IsSemimartingaleIntegral 𝓕 P J_RV X J_YV :=
    (IsSemimartingaleIntegral.chain h𝓕 hXad hXc hRV_int' J_YV).mpr hJ_YV
  have hJX_negRV : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ -J_RV t ω) X
      (fun t ω ↦ -J_YV t ω) := by
    have h := IsSemimartingaleIntegral.linear_integrator h𝓕 hXad hXc hJX_RV hJX_RV (-1 : ℝ) (0 : ℝ)
    refine IsSemimartingaleIntegral.congr h𝓕 h ?_ ?_
    · exact .of_forall fun ω t ↦ by ring
    · exact .of_forall fun ω t ↦ by ring
  obtain ⟨J_YC, hJ_YC⟩ := (exists_isSemimartingaleIntegral_of_continuous h𝓕 hCsm hYad).2 hYc
  have hJX_RC : IsSemimartingaleIntegral 𝓕 P (finiteVariationIntegral R C) X J_YC :=
    (IsSemimartingaleIntegral.chain h𝓕 hXad hXc hRC_int' J_YC).mpr hJ_YC
  have hX1_negRV : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ (1 : ℝ) + (-J_RV t ω)) X
      (fun t ω ↦ -J_YV t ω) := by
    have h := IsSemimartingaleIntegral.linear_integrator h𝓕 hXad hXc hX1_const hJX_negRV (1 : ℝ) (1 : ℝ)
    refine IsSemimartingaleIntegral.congr h𝓕 h ?_ ?_
    · exact .of_forall fun ω t ↦ by ring
    · exact .of_forall fun ω t ↦ by simp
  have hXR_int : IsSemimartingaleIntegral 𝓕 P R X (fun t ω ↦ -J_YV t ω + J_YC t ω) := by
    have h := IsSemimartingaleIntegral.linear_integrator h𝓕 hXad hXc hX1_negRV hJX_RC (1 : ℝ) (1 : ℝ)
    refine IsSemimartingaleIntegral.congr h𝓕 h ?_ ?_
    · have hstep : Indistinguishable P
          (fun t ω ↦ 1 * ((1 : ℝ) + (-J_RV t ω)) + 1 * finiteVariationIntegral R C t ω)
          (fun t ω ↦ (1 : ℝ) + (-J_RV t ω + finiteVariationIntegral R C t ω)) :=
        .of_forall fun ω t ↦ by ring
      exact hstep.trans hReq'.symm
    · exact .of_forall fun ω t ↦ by simp
  have hJ_RX_eq : Indistinguishable P J_RX (fun t ω ↦ -J_YV t ω + J_YC t ω) :=
    isSemimartingaleIntegral_unique h𝓕 hJ_RX hXR_int
  -- `K = R · U - R · D`
  have hRD_int : IsSemimartingaleIntegral 𝓕 P D R (finiteVariationIntegral R D) :=
    isSemimartingaleIntegral_of_finiteVariation h𝓕 hDdec hRad hRc
  have hRU_minus_RD : IsSemimartingaleIntegral 𝓕 P W R
      (fun t ω ↦ J_RU t ω - finiteVariationIntegral R D t ω) := by
    have h := IsSemimartingaleIntegral.linear_integrator h𝓕 hRad hRc hJ_RU hRD_int (1 : ℝ) (-1 : ℝ)
    refine IsSemimartingaleIntegral.congr h𝓕 h ?_ ?_
    · exact .of_forall fun ω t ↦ by simp only [W]; ring
    · exact .of_forall fun ω t ↦ by ring
  have hK_eq : Indistinguishable P K
      (fun t ω ↦ J_RU t ω - finiteVariationIntegral R D t ω) :=
    isSemimartingaleIntegral_unique h𝓕 hKWR hRU_minus_RD
  have hJRU_eq : Indistinguishable P J_RU
      (fun t ω ↦ K t ω + finiteVariationIntegral R D t ω) := by
    filter_upwards [hK_eq] with ω hω t
    have h := hω t
    linarith
  -- `Y · C = R · (X · C)`
  have hXC_int : IsSemimartingaleIntegral 𝓕 P C X FXC :=
    isSemimartingaleIntegral_of_finiteVariation h𝓕 hCdec hXad hXc
  have hFXC_dec : IsContinuousSemimartingaleDecomposition 𝓕 P FXC (fun _ _ ↦ 0) FXC :=
    isContinuousSemimartingaleDecomposition_of_finiteVariationIntegral h𝓕 hCdec hXad hXc hXC_int
  have hFXC_sm : IsContinuousSemimartingale 𝓕 P FXC := ⟨_, _, hFXC_dec⟩
  have hFXC_c : ∀ᵐ ω ∂P, Continuous fun t ↦ FXC t ω :=
    IsContinuousSemimartingale.continuous hFXC_sm
  have hFXC_var : HasLocallyFiniteVariation P FXC := hFXC_dec.hasLocallyFiniteVariation
  have hFinRV_add : Indistinguishable P (finiteVariationIntegral R CXV)
      (fun t ω ↦ finiteVariationIntegral R D t ω + finiteVariationIntegral R FXC t ω) := by
    have h := finiteVariationIntegral_add_integrator_of_continuous (A := D) (B := FXC) (U := R)
      hDvar hDc hFXC_var hFXC_c hRc
    simpa only [CXV] using h
  have hFinRFXC_assoc : Indistinguishable P (finiteVariationIntegral R FXC)
      (finiteVariationIntegral (fun t ω ↦ R t ω * X t ω) C) :=
    finiteVariationIntegral_assoc_of_continuous (A := C) (U := R) (V := X) hCvar hCc hRc hXc
  have hFinRXC_Y : Indistinguishable P (finiteVariationIntegral (fun t ω ↦ R t ω * X t ω) C)
      (finiteVariationIntegral Y C) :=
    Kallenberg.Internal.BrownianCalculus.finiteVariationIntegral_congr_fun (fun t ω ↦ by simp only [Y]; ring)
  have hYC_int : IsSemimartingaleIntegral 𝓕 P C Y (finiteVariationIntegral Y C) :=
    isSemimartingaleIntegral_of_finiteVariation h𝓕 hCdec hYad hYc
  have hJYC_eq : Indistinguishable P J_YC (finiteVariationIntegral Y C) :=
    isSemimartingaleIntegral_unique h𝓕 hJ_YC hYC_int
  have hJYC_eq' : Indistinguishable P J_YC (finiteVariationIntegral R FXC) :=
    hJYC_eq.trans (hFinRXC_Y.symm.trans hFinRFXC_assoc.symm)
  have hJYC_eq'' : Indistinguishable P J_YC
      (fun t ω ↦ finiteVariationIntegral R CXV t ω - finiteVariationIntegral R D t ω) := by
    filter_upwards [hJYC_eq', hFinRV_add] with ω hω hRV t
    have h1 := hω t
    have h2 := hRV t
    linarith
  -- Combine the product rule
  have hY_eq : Indistinguishable P Y (fun t ω ↦ ξ ω + K t ω) := by
    filter_upwards [hparts.1, hX0, hZ0, hJ_RX_eq, hJ_XR_eq, hJYC_eq'', hJRU_eq] with
      ω hpartsω hX0ω hZ0ω hJRXω hJXRω hJYCω hJRUω t
    have hpt := hpartsω t
    have hR0 : R 0 ω = 1 := by simp [R, hZ0ω]
    have h1 := hJRXω t
    have h2 := hJXRω t
    have h3 := hJYCω t
    have h4 := hJRUω t
    simp only [FinRV] at hpt
    rw [hX0ω, hR0] at hpt
    linarith
  -- Recover `X = Z Y = Z (ξ + K)`
  have hX_Z : Indistinguishable P X (fun t ω ↦ Z t ω * Y t ω) := by
    filter_upwards with ω t
    have hZR : Z t ω * R t ω = 1 := by
      simpa only [Z, R, V'] using realExponential_mul_inv V C t ω
    simp only [Y]
    calc X t ω = X t ω * 1 := by ring
      _ = X t ω * (Z t ω * R t ω) := by rw [hZR]
      _ = Z t ω * (X t ω * R t ω) := by ring
  have hZY : Indistinguishable P (fun t ω ↦ Z t ω * Y t ω)
      (fun t ω ↦ Z t ω * (ξ ω + K t ω)) := by
    filter_upwards [hY_eq] with ω hω t
    rw [hω t]
  simpa only [Z, V'] using hX_Z.trans hZY

/-! ### Proposition 32.2: linear equations -/

/-- [kallenberg2021], Proposition 32.2: let `U` and `V` be real continuous semi-martingales, and
`Z = exp (V - V_0 - [V] / 2)`. For every `𝓕 0`-measurable initial value `ξ`, the equation
`dX = dU + X dV` has the almost surely unique solution `X = Z (ξ + Z⁻¹ · (U - [U, V]))`. Here `C`
and `D` are any versions of `[V]` and `[U, V]`. -/
theorem isLinearEquationSolution_iff_indistinguishable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {U V C D : ℝ≥0 → Ω → ℝ} (hU : IsContinuousSemimartingale 𝓕 P U)
    (hV : IsContinuousSemimartingale 𝓕 P V) (hC : IsSemimartingaleCovariation 𝓕 P V V C) (hD : IsSemimartingaleCovariation 𝓕 P U V D)
    {ξ : Ω → ℝ} (hξ : Measurable[𝓕 0] ξ) :
    (∃ K, IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ U t ω - D t ω)
      (fun t ω ↦ (realExponential (fun t ω ↦ V t ω - V 0 ω) C t ω)⁻¹) K) ∧
      ∀ K, IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ U t ω - D t ω)
        (fun t ω ↦ (realExponential (fun t ω ↦ V t ω - V 0 ω) C t ω)⁻¹) K →
          ∀ X, (IsLinearEquationSolution 𝓕 P U V X ∧ ∀ᵐ ω ∂P, X 0 ω = ξ ω) ↔
            Indistinguishable P X fun t ω ↦ realExponential (fun t ω ↦ V t ω - V 0 ω) C t ω * (ξ ω + K t ω) := by
  have hRad : Adapted 𝓕 (fun t ω ↦ (realExponential (fun s ω ↦ V s ω - V 0 ω) C t ω)⁻¹) :=
    inv_realExponential_adapted (IsContinuousSemimartingale.adapted hV)
      (IsSemimartingaleCovariation.adapted hC)
  have hRc : ∀ᵐ ω ∂P,
      Continuous fun t ↦ (realExponential (fun s ω ↦ V s ω - V 0 ω) C t ω)⁻¹ :=
    inv_realExponential_continuous (IsContinuousSemimartingale.continuous hV)
      (IsSemimartingaleCovariation.continuous hC)
  have hDsm : IsContinuousSemimartingale 𝓕 P D := isContinuousSemimartingale_of_covariation hD
  have hWraw : IsContinuousSemimartingale 𝓕 P (fun t ω ↦ U t ω + (-1 : ℝ) * D t ω) :=
    IsContinuousSemimartingale.add h𝓕 hU (IsContinuousSemimartingale.const_mul hDsm (-1))
  have hWsm : IsContinuousSemimartingale 𝓕 P (fun t ω ↦ U t ω - D t ω) :=
    IsContinuousSemimartingale.congr h𝓕 hWraw
      (.of_forall fun ω t ↦ by ring)
  constructor
  · obtain ⟨K, hK⟩ := (exists_isSemimartingaleIntegral_of_continuous h𝓕 hWsm hRad).2 hRc
    exact ⟨K, hK⟩
  · intro K hK X
    constructor
    · rintro ⟨hXsol, hX0⟩
      exact indistinguishable_of_linearEquationSolution h𝓕 hU hV hC hD hK hXsol hX0
    · intro hind
      obtain ⟨hSsol, hS0⟩ := linearEquationSolution_of_integral h𝓕 hU hV hC hD hξ hK
      obtain ⟨J, hJ, hJind⟩ := hSsol.exists_integral
      have hXad : Adapted 𝓕 X :=
        (stronglyAdapted_of_indistinguishable h𝓕 hSsol.adapted.stronglyAdapted hind.symm).adapted
      have hJX : IsSemimartingaleIntegral 𝓕 P V X J :=
        IsSemimartingaleIntegral.congr_integrand_ae hJ hind.symm
      have hXind' : Indistinguishable P X
          (fun t ω ↦ X 0 ω + (U t ω - U 0 ω) + J t ω) := by
        filter_upwards [hind, hJind] with ω hω hJω t
        have h0 := hω 0
        have hS := hJω t
        have hXt := hω t
        linarith
      have hXsol : IsLinearEquationSolution 𝓕 P U V X := ⟨hXad, J, hJX, hXind'⟩
      have hX0eq : ∀ᵐ ω ∂P, X 0 ω = ξ ω := by
        filter_upwards [hind, hS0] with ω hω hS0ω
        have h0 := hω 0
        linarith
      exact ⟨hXsol, hX0eq⟩

end General

end Kallenberg.Internal.StochasticEquations
