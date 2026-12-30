/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.BrownianCalculus.IntegralCovariation
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.StochasticCalculus.Ito
public import Kallenberg.StochasticCalculus.SemimartingaleIntegral
public import Kallenberg.StochasticCalculus.LocalMartingales
public import Kallenberg.StochasticCalculus.IntegrationByParts
public import Kallenberg.StochasticCalculus.MartingaleIntegral
public import Kallenberg.StochasticCalculus.QuadraticVariation
public import Kallenberg.StochasticCalculus.PathsAndSteps
public import Kallenberg.Internal.BrownianCalculus.ZeroIntegrator

/-! # Auxiliary results: positive continuous local martingales are exponentials

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Exponential`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-! ### Localized elementary facts -/

/-- The integral of the constant `1` against a path `x` of locally finite variation, `0` at time
`0`, is `x t`. -/
private lemma pathIntegral_one_eq_self {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) (h0 : x 0 = 0) (t : ℝ≥0) :
    pathIntegral (fun _ : ℝ≥0 ↦ (1 : ℝ)) x t = x t := by
  have h1 : pathIntegral (fun _ : ℝ≥0 ↦ (1 : ℝ)) x t =
      pathIntegral ({s : ℝ≥0 | (0 : WithTop ℝ≥0) < s ∧ s ≤ (⊤ : WithTop ℝ≥0)}.indicator
        (fun _ ↦ (1 : ℝ))) x t := by
    refine pathIntegral_congr x fun s hs0 _ => ?_
    have hs0' : (0 : WithTop ℝ≥0) < (s : WithTop ℝ≥0) := by exact_mod_cast hs0
    rw [Set.indicator_of_mem (show s ∈ {s : ℝ≥0 | (0 : WithTop ℝ≥0) < s ∧ s ≤ (⊤ : WithTop ℝ≥0)} from
      ⟨hs0', le_top⟩)]
  rw [h1, pathIntegral_indicator_Ioc hx hrc (le_top) t]
  simp only [untopA_min_top]
  rw [min_eq_right (zero_le : (0 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0))]
  simp [WithTop.untopA, h0]

/-! ### Continuous semimartingale decompositions and semimartingale integrals -/

omit [𝓕.IsRightContinuous] in
/-- A covariation of a continuous local martingale with itself has the canonical decomposition
`R = 0 + R`. -/
private lemma isContinuousSemimartingaleDecomposition_of_isCovariation
    {M R : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) (hR : IsCovariation 𝓕 P M M R) :
    IsContinuousSemimartingaleDecomposition 𝓕 P R (fun _ _ ↦ (0 : ℝ)) R :=
  { adapted := (stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hR).adapted
    isContinuousLocalMartingale := isContinuousLocalMartingale_zero (P := P) (𝓕 := 𝓕)
    adapted_variation := (stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hR).adapted
    continuous_variation := hR.continuous
    zero_variation := hR.zero
    hasLocallyFiniteVariation := hR.hasLocallyFiniteVariation
    indistinguishable := .of_forall fun _ _ ↦ by simp }

/-- The partial derivative in the first variable of `y ↦ exp (y 0 - y 1 / 2)`. -/
private lemma partialDeriv_zero_exp_sub_half (y : Fin 2 → ℝ) :
    partialDeriv 0 (fun y : Fin 2 → ℝ => Real.exp (y 0 - y 1 / 2)) y =
      Real.exp (y 0 - y 1 / 2) := by
  have hfd : DifferentiableAt ℝ (fun y : Fin 2 → ℝ => Real.exp (y 0 - y 1 / 2)) y := by fun_prop
  rw [(partialDeriv_spec (f := fun y : Fin 2 → ℝ => Real.exp (y 0 - y 1 / 2))).1 y 0 hfd]
  have hfun : (fun h => Real.exp ((Function.update y 0 h) 0 - (Function.update y 0 h) 1 / 2)) =
      fun h => Real.exp (h - y 1 / 2) := by
    funext h
    simp [Function.update]
  rw [hfun]
  simp

/-- The partial derivative in the second variable of `y ↦ exp (y 0 - y 1 / 2)`. -/
private lemma partialDeriv_one_exp_sub_half (y : Fin 2 → ℝ) :
    partialDeriv 1 (fun y : Fin 2 → ℝ => Real.exp (y 0 - y 1 / 2)) y =
      -(1 / 2) * Real.exp (y 0 - y 1 / 2) := by
  have hfd : DifferentiableAt ℝ (fun y : Fin 2 → ℝ => Real.exp (y 0 - y 1 / 2)) y := by fun_prop
  rw [(partialDeriv_spec (f := fun y : Fin 2 → ℝ => Real.exp (y 0 - y 1 / 2))).1 y 1 hfd]
  have hfun : (fun h => Real.exp ((Function.update y 1 h) 0 - (Function.update y 1 h) 1 / 2)) =
      fun h => Real.exp (y 0 - h / 2) := by
    funext h
    simp [Function.update]
  rw [hfun]
  simp [mul_comm]

/-- The second partial derivative in the first variable of `y ↦ exp (y 0 - y 1 / 2)`. -/
private lemma partialDeriv_zero_partialDeriv_zero_exp_sub_half (y : Fin 2 → ℝ) :
    partialDeriv 0 (partialDeriv 0 (fun y : Fin 2 → ℝ => Real.exp (y 0 - y 1 / 2))) y =
      Real.exp (y 0 - y 1 / 2) := by
  have hfun : partialDeriv 0 (fun y : Fin 2 → ℝ => Real.exp (y 0 - y 1 / 2)) =
      fun y : Fin 2 → ℝ => Real.exp (y 0 - y 1 / 2) :=
    funext partialDeriv_zero_exp_sub_half
  rw [hfun]
  exact partialDeriv_zero_exp_sub_half y

/-- The partial derivative of `y ↦ log (y 0)` on `Fin 1 → ℝ`. -/
private lemma partialDeriv_log_finOne (y : Fin 1 → ℝ) :
    partialDeriv 0 (fun y : Fin 1 → ℝ => Real.log (y 0)) y = (y 0)⁻¹ := by
  by_cases hy : y 0 = 0
  · have hnot : ¬ DifferentiableAt ℝ (fun y : Fin 1 → ℝ => Real.log (y 0)) y := by
      intro hfd
      have hupd : DifferentiableAt ℝ (fun t : ℝ => Function.update y 0 t) (y 0) :=
        (hasDerivAt_update y 0 (y 0)).differentiableAt
      have hf' : DifferentiableAt ℝ (fun z : Fin 1 → ℝ => Real.log (z 0))
          (Function.update y 0 (y 0)) := by
        simpa [Function.update_eq_self] using hfd
      have hcomp : DifferentiableAt ℝ (fun t : ℝ => Real.log ((Function.update y 0 t) 0)) (y 0) :=
        DifferentiableAt.comp (y 0) (f := fun t : ℝ => Function.update y 0 t)
          (g := fun z : Fin 1 → ℝ => Real.log (z 0)) hf' hupd
      have hfun : (fun t : ℝ => Real.log ((Function.update y 0 t) 0)) = Real.log := by
        funext t
        simp [Function.update]
      have hdiff : DifferentiableAt ℝ Real.log (y 0) := by
        rwa [hfun] at hcomp
      exact (Real.differentiableAt_log_iff.mp hdiff) hy
    rw [partialDeriv, fderiv_zero_of_not_differentiableAt hnot]
    simp [hy]
  · have hfd : DifferentiableAt ℝ (fun y : Fin 1 → ℝ => Real.log (y 0)) y :=
      DifferentiableAt.comp y (f := fun y : Fin 1 → ℝ => y 0) (g := Real.log)
        (Real.differentiableAt_log hy) (differentiableAt_apply (𝕜 := ℝ) 0 y)
    rw [(partialDeriv_spec (f := fun y : Fin 1 → ℝ => Real.log (y 0))).1 y 0 hfd]
    have hfun : (fun h => Real.log ((Function.update y 0 h) 0)) = Real.log := by
      funext h
      simp [Function.update]
    rw [hfun, Real.deriv_log]

/-- The second partial derivative of `y ↦ log (y 0)` on `Fin 1 → ℝ`. -/
private lemma partialDeriv_partialDeriv_log_finOne (y : Fin 1 → ℝ) :
    partialDeriv 0 (partialDeriv 0 (fun y : Fin 1 → ℝ => Real.log (y 0))) y = -((y 0) ^ 2)⁻¹ := by
  have hfun : partialDeriv 0 (fun y : Fin 1 → ℝ => Real.log (y 0)) =
      fun y : Fin 1 → ℝ => (y 0)⁻¹ :=
    funext partialDeriv_log_finOne
  rw [hfun]
  by_cases hy : y 0 = 0
  · have hnot : ¬ DifferentiableAt ℝ (fun y : Fin 1 → ℝ => (y 0)⁻¹) y := by
      intro hfd
      have hupd : DifferentiableAt ℝ (fun t : ℝ => Function.update y 0 t) (y 0) :=
        (hasDerivAt_update y 0 (y 0)).differentiableAt
      have hf' : DifferentiableAt ℝ (fun z : Fin 1 → ℝ => (z 0)⁻¹)
          (Function.update y 0 (y 0)) := by
        simpa [Function.update_eq_self] using hfd
      have hcomp : DifferentiableAt ℝ (fun t : ℝ => ((Function.update y 0 t) 0)⁻¹) (y 0) :=
        DifferentiableAt.comp (y 0) (f := fun t : ℝ => Function.update y 0 t)
          (g := fun z : Fin 1 → ℝ => (z 0)⁻¹) hf' hupd
      have hfun' : (fun t : ℝ => ((Function.update y 0 t) 0)⁻¹) = fun t : ℝ => t⁻¹ := by
        funext t
        simp [Function.update]
      have hdiff : DifferentiableAt ℝ (fun t : ℝ => t⁻¹) (y 0) := by
        rwa [hfun'] at hcomp
      exact (differentiableAt_inv_iff.mp hdiff) hy
    rw [partialDeriv, fderiv_zero_of_not_differentiableAt hnot]
    simp [hy]
  · have hgd : DifferentiableAt ℝ (fun y : Fin 1 → ℝ => (y 0)⁻¹) y :=
      DifferentiableAt.comp y (f := fun y : Fin 1 → ℝ => y 0) (g := fun x : ℝ => x⁻¹)
        (differentiableAt_inv_iff.mpr hy) (differentiableAt_apply (𝕜 := ℝ) 0 y)
    rw [(partialDeriv_spec (f := fun y : Fin 1 → ℝ => (y 0)⁻¹)).1 y 0 hgd]
    have hfun' : (fun h : ℝ => ((Function.update y 0 h) 0)⁻¹) = fun h : ℝ => h⁻¹ := by
      funext h
      simp [Function.update]
    rw [hfun', deriv_inv]

/-! ### The exponential of a continuous local martingale -/

/-- [kallenberg2021], proof of Lemma 19.22: if `M` is a continuous local martingale and `R = [M]`,
then the real exponential `E = exp (M - R / 2)` satisfies `E = exp (M_0) + I`, where `I` is a
semimartingale integral of `E` with respect to `M`. -/
theorem exists_isSemimartingaleIntegral_realExponential (h𝓕 : 𝓕.IsCompleteFor P)
    {M R : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) (hR : IsCovariation 𝓕 P M M R) :
    ∃ I : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P M (realExponential M R) I ∧
      Indistinguishable P (realExponential M R) fun t ω ↦ Real.exp (M 0 ω) + I t ω := by
  classical
  let E : ℝ≥0 → Ω → ℝ := realExponential M R
  let X : ℝ≥0 → Ω → Fin 2 → ℝ := fun t ω i ↦ if i = 0 then M t ω else R t ω
  let F : (Fin 2 → ℝ) → ℝ := fun y ↦ Real.exp (y 0 - y 1 / 2)
  have hRad : StronglyAdapted 𝓕 R :=
    stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hR
  have hEstrong : StronglyAdapted 𝓕 E := by
    intro t
    exact Real.continuous_exp.comp_stronglyMeasurable
      ((hM.stronglyAdapted t).sub ((hRad t).div stronglyMeasurable_const))
  have hEc : ∀ᵐ ω ∂P, Continuous fun t ↦ E t ω := by
    filter_upwards [hM.continuous, hR.continuous] with ω hMω hRω
    exact Real.continuous_exp.comp (hMω.sub (hRω.div_const 2))
  have hMdec : IsContinuousSemimartingaleDecomposition 𝓕 P M M (fun _ _ ↦ (0 : ℝ)) :=
    isContinuousSemimartingaleDecomposition_self hM
  have hRdec : IsContinuousSemimartingaleDecomposition 𝓕 P R (fun _ _ ↦ (0 : ℝ)) R :=
    isContinuousSemimartingaleDecomposition_of_isCovariation hM hR
  have hMsm : IsContinuousSemimartingale 𝓕 P M := ⟨M, fun _ _ ↦ (0 : ℝ), hMdec⟩
  obtain ⟨I, hI⟩ := (exists_isSemimartingaleIntegral_of_continuous h𝓕 hMsm hEstrong.adapted).2 hEc
  have hF : ContDiff ℝ 2 F := by
    have h1 : ContDiff ℝ 2 (fun y : Fin 2 → ℝ => y 0 - y 1 / 2) := by fun_prop
    exact Real.contDiff_exp.comp h1
  have hXsm : IsVectorContinuousSemimartingale 𝓕 P X := by
    intro i
    fin_cases i
    · change IsContinuousSemimartingale 𝓕 P (fun t ω => X t ω 0)
      have hfun : (fun t ω => X t ω 0) = M := by
        funext t ω; simp [X]
      rw [hfun]
      exact hMsm
    · change IsContinuousSemimartingale 𝓕 P (fun t ω => X t ω 1)
      have hfun : (fun t ω => X t ω 1) = R := by
        funext t ω; simp [X]
      rw [hfun]
      exact ⟨fun _ _ ↦ (0 : ℝ), R, hRdec⟩
  have hM0 : IsCovariation 𝓕 P M (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) := by
    have h := (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω => (0 : ℝ)) measurable_const).2.2 M hM
    exact isCovariation_comm.mp h
  have hMR : IsSemimartingaleCovariation 𝓕 P M R (fun _ _ ↦ (0 : ℝ)) :=
    (isSemimartingaleCovariation_iff h𝓕 hMdec hRdec (fun _ _ ↦ (0 : ℝ))).mpr hM0
  have hRM : IsSemimartingaleCovariation 𝓕 P R M (fun _ _ ↦ (0 : ℝ)) :=
    isSemimartingaleCovariation_comm.mp hMR
  let C : Fin 2 → Fin 2 → ℝ≥0 → Ω → ℝ := fun i j ↦
    if i = 0 ∧ j = 0 then R else fun _ _ ↦ (0 : ℝ)
  have hC : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (C i j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · change IsSemimartingaleCovariation 𝓕 P (fun t ω => X t ω 0) (fun t ω => X t ω 0) (C 0 0)
      have hX0 : (fun t ω => X t ω 0) = M := by funext t ω; simp [X]
      have hC00 : C 0 0 = R := by simp [C]
      rw [hX0, hC00]
      exact (isSemimartingaleCovariation_iff h𝓕 hMdec hMdec R).mpr hR
    · change IsSemimartingaleCovariation 𝓕 P (fun t ω => X t ω 0) (fun t ω => X t ω 1) (C 0 1)
      have hX0 : (fun t ω => X t ω 0) = M := by funext t ω; simp [X]
      have hX1 : (fun t ω => X t ω 1) = R := by funext t ω; simp [X]
      have hC01 : C 0 1 = fun _ _ => (0 : ℝ) := by simp [C]
      rw [hX0, hX1, hC01]
      exact hMR
    · change IsSemimartingaleCovariation 𝓕 P (fun t ω => X t ω 1) (fun t ω => X t ω 0) (C 1 0)
      have hX0 : (fun t ω => X t ω 1) = R := by funext t ω; simp [X]
      have hX1 : (fun t ω => X t ω 0) = M := by funext t ω; simp [X]
      have hC10 : C 1 0 = fun _ _ => (0 : ℝ) := by simp [C]
      rw [hX0, hX1, hC10]
      exact hRM
    · change IsSemimartingaleCovariation 𝓕 P (fun t ω => X t ω 1) (fun t ω => X t ω 1) (C 1 1)
      have hX1 : (fun t ω => X t ω 1) = R := by funext t ω; simp [X]
      have hC11 : C 1 1 = fun _ _ => (0 : ℝ) := by simp [C]
      rw [hX1, hC11]
      exact (isSemimartingaleCovariation_iff h𝓕 hRdec hRdec (fun _ _ ↦ (0 : ℝ))).mpr
        ((isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω => (0 : ℝ)) measurable_const).2.1)
  let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ partialDeriv 1 F (X t ω)
  let Vcont : ℝ≥0 → Ω → ℝ := fun t ω ↦ (-(1 / 2)) * E t ω
  have hV_eq : V = Vcont := by
    funext t ω
    simp only [V, Vcont, F, E, X, realExponential]
    rw [partialDeriv_one_exp_sub_half]
    norm_num
  have hVstrong : StronglyAdapted 𝓕 V := by
    rw [hV_eq]
    intro t
    exact (hEstrong t).const_mul (-(1 / 2))
  have hVc : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω := by
    filter_upwards [hEc] with ω hω
    rw [hV_eq]
    exact continuous_const.mul hω
  obtain ⟨V', hV'strong, hV'cont, hVV'⟩ :=
    exists_continuous_indistinguishable h𝓕 hVstrong hVc
  have hV'prog : IsStronglyProgressive 𝓕 V' := hV'strong.isStronglyProgressive_of_continuous hV'cont
  have hV'var : IsVariationIntegrand 𝓕 P R V' :=
    isVariationIntegrand_of_continuous hR.continuous hR.hasLocallyFiniteVariation hV'prog
      (.of_forall hV'cont)
  have hIzero : IsStochasticIntegral 𝓕 P (fun _ _ ↦ (0 : ℝ)) V' (fun _ _ ↦ (0 : ℝ)) :=
    isStochasticIntegral_zero_integrator h𝓕 hV'prog
  have hVV'int : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P (fun _ _ ↦ (0 : ℝ)) R ω, V s ω = V' s ω := by
    filter_upwards [hVV'] with ω hω
    exact ae_of_all _ fun s => hω s
  have hFV : Indistinguishable P (finiteVariationIntegral V R) (finiteVariationIntegral V' R) := by
    filter_upwards [hVV'] with ω hω t
    simp only [finiteVariationIntegral]
    have hfun : (fun s => V s ω) = fun s => V' s ω := funext hω
    rw [hfun]
  have hVsm : IsSemimartingaleIntegral 𝓕 P R V (finiteVariationIntegral V R) := by
    refine (isSemimartingaleIntegral_iff_of_decomposition h𝓕 hRdec hIzero hV'var hVV'int).mpr ?_
    filter_upwards [hFV] with ω hω t
    simpa using hω t
  let Iarr : Fin 2 → ℝ≥0 → Ω → ℝ := fun i =>
    if i = 0 then I else finiteVariationIntegral (fun t ω => partialDeriv 1 F (X t ω)) R
  have hI0 : IsSemimartingaleIntegral 𝓕 P M (fun t ω ↦ partialDeriv 0 F (X t ω)) I := by
    have hfun : (fun t ω => partialDeriv 0 F (X t ω)) = E := by
      funext t ω
      simp only [F, E, X, realExponential]
      rw [partialDeriv_zero_exp_sub_half]
      norm_num
    rw [hfun]
    exact hI
  have hI1 : IsSemimartingaleIntegral 𝓕 P R (fun t ω ↦ partialDeriv 1 F (X t ω)) (Iarr 1) := by
    have hIarr1 : Iarr 1 = finiteVariationIntegral V R := by
      change (if (1 : Fin 2) = 0 then I else
        finiteVariationIntegral (fun t ω => partialDeriv 1 F (X t ω)) R) =
        finiteVariationIntegral (fun t ω => partialDeriv 1 F (X t ω)) R
      rw [ite_eq_right (by decide : ¬ ((1 : Fin 2) = 0))]
    rw [hIarr1]
    exact hVsm
  have hIarr : ∀ i, IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ X t ω i)
      (fun t ω ↦ partialDeriv i F (X t ω)) (Iarr i) := by
    intro i
    fin_cases i
    · change IsSemimartingaleIntegral 𝓕 P (fun t ω => X t ω 0)
        (fun t ω => partialDeriv 0 F (X t ω)) (Iarr 0)
      have hX0 : (fun t ω => X t ω 0) = M := by funext t ω; simp [X]
      have hIarr0 : Iarr 0 = I := by simp [Iarr]
      rw [hX0, hIarr0]
      exact hI0
    · change IsSemimartingaleIntegral 𝓕 P (fun t ω => X t ω 1)
        (fun t ω => partialDeriv 1 F (X t ω)) (Iarr 1)
      have hX1 : (fun t ω => X t ω 1) = R := by funext t ω; simp [X]
      rw [hX1]
      exact hI1
  have hformula := ito_formula h𝓕 hXsm hF hIarr hC
  have hEind : Indistinguishable P E fun t ω ↦ Real.exp (M 0 ω) + I t ω := by
    have hFVneg : ∀ t ω, finiteVariationIntegral V R t ω = -(1 / 2) * finiteVariationIntegral E R t ω := by
      intro t ω
      rw [hV_eq]
      simp only [finiteVariationIntegral, Vcont]
      exact pathIntegral_const_mul (-(1 / 2)) (fun s => E s ω) (fun s => R s ω) t
    have hFV00 : ∀ t ω, finiteVariationIntegral (fun s ω ↦ partialDeriv 0 (partialDeriv 0 F) (X s ω))
        (C 0 0) t ω = finiteVariationIntegral E R t ω := by
      intro t ω
      have hC00 : C 0 0 = R := by simp [C]
      rw [hC00]
      have hpd00 : (fun s ω => partialDeriv 0 (partialDeriv 0 F) (X s ω)) = E := by
        funext s ω
        simp only [F, E, X, realExponential]
        rw [partialDeriv_zero_partialDeriv_zero_exp_sub_half]
        norm_num
      rw [hpd00]
    filter_upwards [hformula, hR.zero] with ω hformω hR0 t
    have hLHS : F (X t ω) = E t ω := by
      simp [F, E, X, realExponential]
    have hF0 : F (X 0 ω) = Real.exp (M 0 ω) := by
      simp [F, X, hR0]
    have hsumI : (∑ i : Fin 2, Iarr i t ω) = I t ω + finiteVariationIntegral V R t ω := by
      simp [Iarr, Fin.sum_univ_two, V]
    have hsumC : (∑ i : Fin 2, ∑ j : Fin 2,
        finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j F) (X s ω)) (C i j) t ω) =
        finiteVariationIntegral E R t ω := by
      have hC01 : C 0 1 = fun _ _ => (0 : ℝ) := by simp [C]
      have hC10 : C 1 0 = fun _ _ => (0 : ℝ) := by simp [C]
      have hC11 : C 1 1 = fun _ _ => (0 : ℝ) := by simp [C]
      simp only [Fin.sum_univ_two]
      rw [hFV00 t ω, hC01, hC10, hC11,
        finiteVariationIntegral_zero_right, finiteVariationIntegral_zero_right,
        finiteVariationIntegral_zero_right]
      ring
    have hEq : F (X t ω) = F (X 0 ω) + ∑ i : Fin 2, Iarr i t ω +
        1 / 2 * ∑ i : Fin 2, ∑ j : Fin 2,
          finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j F) (X s ω)) (C i j) t ω :=
      hformω t
    rw [hLHS, hsumI, hFVneg t ω, hsumC, hF0] at hEq
    linarith
  exact ⟨I, hI, hEind⟩

/-- [kallenberg2021], proof of Lemma 19.22: the real exponential of a continuous local martingale is
a continuous local martingale. -/
theorem isContinuousLocalMartingale_realExponential (h𝓕 : 𝓕.IsCompleteFor P)
    {M R : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) (hR : IsCovariation 𝓕 P M M R) :
    IsContinuousLocalMartingale 𝓕 P (realExponential M R) := by
  obtain ⟨I, hI, hEind⟩ := exists_isSemimartingaleIntegral_realExponential h𝓕 hM hR
  obtain ⟨hIclm, -⟩ := isContinuousLocalMartingale_of_isSemimartingaleIntegral h𝓕 hM hI
  have hexp_meas : Measurable[𝓕 0] (fun ω => Real.exp (M 0 ω)) :=
    Real.measurable_exp.comp (hM.stronglyAdapted 0).measurable
  have hExp0clm : IsContinuousLocalMartingale 𝓕 P (fun t ω => Real.exp (M 0 ω)) :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun ω => Real.exp (M 0 ω)) hexp_meas).1
  have hclm : IsContinuousLocalMartingale 𝓕 P (fun t ω => Real.exp (M 0 ω) + I t ω) :=
    IsContinuousLocalMartingale.add h𝓕 hExp0clm hIclm
  exact IsContinuousLocalMartingale.congr h𝓕 hclm hEind.symm

/-- [kallenberg2021], proof of Lemma 19.22: the integral `I` in `𝓔(M) = exp (M_0) + I` is a
continuous local martingale vanishing at time `0`. -/
theorem exists_continuousLocalMartingale_realExponential (h𝓕 : 𝓕.IsCompleteFor P)
    {M R : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) (hR : IsCovariation 𝓕 P M M R) :
    ∃ I : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P I ∧ (∀ᵐ ω ∂P, I 0 ω = 0) ∧
      Indistinguishable P (realExponential M R) fun t ω ↦ Real.exp (M 0 ω) + I t ω := by
  obtain ⟨I, hI, hE⟩ := exists_isSemimartingaleIntegral_realExponential h𝓕 hM hR
  obtain ⟨hIclm, hI0⟩ := isContinuousLocalMartingale_of_isSemimartingaleIntegral h𝓕 hM hI
  exact ⟨I, hIclm, hI0, hE⟩

/-- [kallenberg2021], Lemma 19.22, uniqueness: the continuous local martingale `M` with `Z = 𝓔(M)`
is almost surely unique, `M_0` included. -/
theorem indistinguishable_of_indistinguishable_realExponential (h𝓕 : 𝓕.IsCompleteFor P) {M M' R R' : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hM' : IsContinuousLocalMartingale 𝓕 P M')
    (hR : IsCovariation 𝓕 P M M R) (hR' : IsCovariation 𝓕 P M' M' R')
    (h : Indistinguishable P (realExponential M R) (realExponential M' R')) : Indistinguishable P M M' := by
  let D : ℝ≥0 → Ω → ℝ := fun t ω => M t ω - M' t ω
  have hlog : ∀ᵐ ω ∂P, ∀ t, M t ω - R t ω / 2 = M' t ω - R' t ω / 2 := by
    filter_upwards [h] with ω hω t
    exact Real.exp_injective (hω t)
  have hD_eq : Indistinguishable P D (fun t ω => (R t ω - R' t ω) / 2) := by
    filter_upwards [hlog] with ω hω t
    simp only [D]
    linarith [hω t]
  have hDclm : IsContinuousLocalMartingale 𝓕 P D :=
    IsContinuousLocalMartingale.sub h𝓕 hM hM'
  have hDcont : ∀ᵐ ω ∂P, Continuous fun t => D t ω := by
    filter_upwards [hM.continuous, hM'.continuous] with ω h1 h2
    exact h1.sub h2
  have hD0 : ∀ᵐ ω ∂P, D 0 ω = 0 := by
    filter_upwards [hD_eq, hR.zero, hR'.zero] with ω hω h0 h0'
    rw [hω 0, h0, h0']
    ring
  have hDvar : HasLocallyFiniteVariation P D := by
    have hvar0 := hasLocallyFiniteVariation_sub hR.hasLocallyFiniteVariation hR'.hasLocallyFiniteVariation
    have hvar1 := hasLocallyFiniteVariation_const_mul hvar0 (1 / 2)
    filter_upwards [hD_eq, hvar1] with ω hω hvar
    have hfun : (fun t => D t ω) = fun t => (1 / 2) * (R t ω - R' t ω) := by
      funext t
      rw [hω t]
      ring
    rwa [hfun]
  have hzero := ae_eq_zero_of_isLocalMartingale_of_finiteVariation h𝓕 hDclm.toIsLocalMartingale hDcont hD0 hDvar
  filter_upwards [hzero] with ω hω t
  exact sub_eq_zero.mp (hω t)

/-- The hard direction of [kallenberg2021], Lemma 19.22: a positive continuous local martingale `Z`
admits a continuous local martingale `M` with `[M] = R` and `Z = exp (M - R / 2)`. -/
private lemma exists_realExponential_of_isLocalMartingale (h𝓕 : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsLocalMartingale 𝓕 P Z) (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω)
    (hpos : ∀ᵐ ω ∂P, ∀ t, 0 < Z t ω) :
    ∃ M R : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P M ∧ IsCovariation 𝓕 P M M R ∧
      Indistinguishable P Z (realExponential M R) := by
  classical
  have hZclm : IsContinuousLocalMartingale 𝓕 P Z := ⟨hZ, hcont⟩
  have hZdec : IsContinuousSemimartingaleDecomposition 𝓕 P Z Z (fun _ _ ↦ (0 : ℝ)) :=
    isContinuousSemimartingaleDecomposition_self hZclm
  obtain ⟨Z', hZ'strong, hZ'cont, hZZ'⟩ :=
    exists_continuous_indistinguishable h𝓕 hZ.stronglyAdapted hcont
  let V' : ℝ≥0 → Ω → ℝ := fun t ω => (Z' t ω)⁻¹
  have hZ'prog : IsStronglyProgressive 𝓕 Z' := hZ'strong.isStronglyProgressive_of_continuous hZ'cont
  have hV'prog : IsStronglyProgressive 𝓕 V' := by
    intro t
    exact ((hZ'prog t).measurable.inv).stronglyMeasurable
  have hV'cont : ∀ᵐ ω ∂P, Continuous fun t => V' t ω := by
    filter_upwards [hpos, hZZ'] with ω hωpos hω
    have hZ'pos : ∀ t, 0 < Z' t ω := fun t => by rw [← hω t]; exact hωpos t
    refine continuous_iff_continuousAt.2 fun t => ?_
    have hne : Z' t ω ≠ 0 := ne_of_gt (hZ'pos t)
    exact ((hZ'cont ω).continuousAt (x := t)).inv₀ hne
  have hb : ∀ᵐ ω ∂P, ∀ t, ∃ C : ℝ, ∀ s ≤ t, |V' s ω| ≤ C := by
    filter_upwards [hV'cont] with ω hω t
    exact exists_abs_le_of_continuous hω t
  have hV'mi : IsMartingaleIntegrand 𝓕 P Z V' :=
    isMartingaleIntegrand_of_bounded h𝓕 hZclm hV'prog hb
  obtain ⟨I', hI', -⟩ := exists_isStochasticIntegral h𝓕 hZclm hV'mi
  have hV'var : IsVariationIntegrand 𝓕 P (fun _ _ ↦ (0 : ℝ)) V' :=
    isVariationIntegrand_of_continuous (A := fun _ _ ↦ (0 : ℝ))
      (.of_forall fun _ => continuous_const) (hasLocallyFiniteVariation_zero (P := P)) hV'prog hV'cont
  have hVV' : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P Z (fun _ _ ↦ (0 : ℝ)) ω,
      (Z s ω)⁻¹ = V' s ω := by
    filter_upwards [hZZ'] with ω hω
    exact ae_of_all _ fun s => by simp only [V']; rw [hω s]
  have hI'sm : IsSemimartingaleIntegral 𝓕 P Z (fun t ω => (Z t ω)⁻¹) I' := by
    refine (isSemimartingaleIntegral_iff_of_decomposition h𝓕 hZdec hI' hV'var hVV').mpr ?_
    filter_upwards with ω t
    simp [finiteVariationIntegral_zero_right]
  let R0 : ℝ≥0 → Ω → ℝ := covariation 𝓕 P Z Z
  have hR0 : IsCovariation 𝓕 P Z Z R0 := (isCovariation_covariation h𝓕 hZclm hZclm).1
  have hR0sm : IsSemimartingaleCovariation 𝓕 P Z Z R0 :=
    (isSemimartingaleCovariation_iff h𝓕 hZdec hZdec R0).mpr hR0
  let X : ℝ≥0 → Ω → Fin 1 → ℝ := fun t ω _ => Z t ω
  let D : Set (Fin 1 → ℝ) := {y | 0 < y 0}
  let F : (Fin 1 → ℝ) → ℝ := fun y => Real.log (y 0)
  have hD : IsOpen D := isOpen_Ioi.preimage (continuous_apply (0 : Fin 1))
  have hF : ContDiffOn ℝ 2 F D := by
    have h1 : ContDiffOn ℝ 2 (fun y : Fin 1 → ℝ => y 0) D :=
      (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) (0 : Fin 1)).contDiffOn
    exact (Real.contDiffOn_log (n := 2)).comp h1 (by intro y hy; exact ne_of_gt hy)
  have hXad : Adapted 𝓕 X := by
    intro t
    exact (@measurable_pi_iff Ω (Fin 1) (fun _ => ℝ) (𝓕 t) (fun _ => inferInstance)
      (fun ω => X t ω)).mpr fun _ => (hZ.stronglyAdapted t).measurable
  have hXcont : ∀ᵐ ω ∂P, Continuous fun t => X t ω := by
    filter_upwards [hcont] with ω hω
    exact continuous_pi fun _ => hω
  have hζ_ann : IsAnnouncedBy 𝓕 P (firstExitTime X D) (approachTime X D) :=
    isAnnouncedBy_firstExitTime h𝓕 hXad hXcont hD
  have hX_before : ∀ i, IsContinuousSemimartingaleBefore 𝓕 P (firstExitTime X D)
      (fun t ω => X t ω i) := by
    intro i
    refine (isContinuousSemimartingaleBefore_iff h𝓕 hζ_ann (fun t ω => X t ω i)).mpr fun n => ?_
    fin_cases i
    change IsContinuousSemimartingale 𝓕 P
      (stoppedProcess (fun t ω => X t ω 0) (approachTime X D n))
    have hX0 : (fun t ω => X t ω 0) = Z := by funext t ω; rfl
    rw [hX0]
    have hdec := IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 hZdec (hζ_ann.isStoppingTime n)
    exact ⟨stoppedProcess Z (approachTime X D n),
      stoppedProcess (fun _ _ => (0 : ℝ)) (approachTime X D n), hdec⟩
  have hζ_top : ∀ᵐ ω ∂P, firstExitTime X D ω = ⊤ := by
    filter_upwards [hpos] with ω hω
    have hempty : ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
        {t | (t, ω) ∈ {p : ℝ≥0 × Ω | X p.1 p.2 ∉ D}}) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨t, ht, _⟩
      exact ht (show 0 < X t ω 0 from hω t)
    simp only [firstExitTime, debut, hempty, WithTop.sInf_empty]
  let σ : ℕ → Ω → WithTop ℝ≥0 := fun n _ => ((n : ℝ≥0) : WithTop ℝ≥0)
  have hσ : IsAnnouncedBy 𝓕 P (firstExitTime X D) σ := by
    refine ⟨fun n => isStoppingTime_const 𝓕 (n : ℝ≥0), ?_, ?_, ?_⟩
    · filter_upwards with ω n k hnk
      exact WithTop.coe_le_coe.2 (Nat.cast_le.2 hnk)
    · filter_upwards [hζ_top] with ω hω
      rw [hω]
      exact WithTop.tendsto_coe_atTop.comp tendsto_natCast_atTop_atTop
    · filter_upwards [hζ_top] with ω hω _ n
      rw [hω]
      simp [σ]
  let I : Fin 1 → ℝ≥0 → Ω → ℝ := fun _ => I'
  have hpd0 : ∀ s ω, partialDeriv 0 F (X s ω) = (Z s ω)⁻¹ := by
    intro s ω
    simp only [F, X]
    exact partialDeriv_log_finOne _
  have hI_before : ∀ i, IsSemimartingaleIntegralBefore 𝓕 P (firstExitTime X D)
      (fun t ω => X t ω i) (fun t ω => partialDeriv i F (X t ω)) (I i) := by
    intro i
    fin_cases i
    refine ⟨σ, hσ, fun n => ?_⟩
    change IsSemimartingaleIntegral 𝓕 P (stoppedProcess (fun t ω => X t ω 0) (σ n))
      (fun t ω => partialDeriv 0 F (X t ω)) (stoppedProcess (I 0) (σ n))
    have hX0 : (fun t ω => X t ω 0) = Z := by funext t ω; rfl
    have hIeq : (fun t ω => partialDeriv 0 F (X t ω)) = fun t ω => (Z t ω)⁻¹ := by
      funext t ω; exact hpd0 t ω
    have hI0 : I 0 = I' := rfl
    rw [hX0, hIeq, hI0]
    exact IsSemimartingaleIntegral.stoppedProcess h𝓕 hI'sm (hσ.isStoppingTime n)
  let C : Fin 1 → Fin 1 → ℝ≥0 → Ω → ℝ := fun _ _ => R0
  have hC_before : ∀ i j, IsSemimartingaleCovariationBefore 𝓕 P (firstExitTime X D)
      (fun t ω => X t ω i) (fun t ω => X t ω j) (C i j) := by
    intro i j
    fin_cases i
    fin_cases j
    refine ⟨σ, hσ, fun n => ?_⟩
    change IsSemimartingaleCovariation 𝓕 P (stoppedProcess (fun t ω => X t ω 0) (σ n))
      (stoppedProcess (fun t ω => X t ω 0) (σ n)) (stoppedProcess R0 (σ n))
    have hX0 : (fun t ω => X t ω 0) = Z := by funext t ω; rfl
    rw [hX0]
    exact IsSemimartingaleCovariation.stoppedProcess h𝓕 hR0sm (hσ.isStoppingTime n)
  have hformula := (local_ito_formula h𝓕 hD hX_before hF).2.2 I C hI_before hC_before
  let W : ℝ≥0 → Ω → ℝ := fun s ω => ((Z s ω) ^ 2)⁻¹
  let Rfinal : ℝ≥0 → Ω → ℝ := finiteVariationIntegral W R0
  let M : ℝ≥0 → Ω → ℝ := fun t ω => Real.log (Z 0 ω) + I' t ω
  have hpd00 : ∀ s ω, partialDeriv 0 (partialDeriv 0 F) (X s ω) = -W s ω := by
    intro s ω
    simp only [F, X]
    rw [partialDeriv_partialDeriv_log_finOne]
  have hlogZ : ∀ᵐ ω ∂P, ∀ t, Real.log (Z t ω) = M t ω - Rfinal t ω / 2 := by
    filter_upwards [hformula, hpos, hR0.zero, hR0.hasLocallyFiniteVariation, hR0.continuous] with
      ω hformω hposω hR0_0 hR0varω hR0contω t
    have hζω : firstExitTime X D ω = ⊤ := by
      have hempty : ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
          {t | (t, ω) ∈ {p : ℝ≥0 × Ω | X p.1 p.2 ∉ D}}) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨s, hs, _⟩
        exact hs (show 0 < X s ω 0 from hposω s)
      simp only [firstExitTime, debut, hempty, WithTop.sInf_empty]
    have hform := hformω t (by rw [hζω]; exact WithTop.coe_lt_top t)
    rw [show F (X t ω) = Real.log (Z t ω) by simp [F, X],
      show F (X 0 ω) = Real.log (Z 0 ω) by simp [F, X]] at hform
    simp only [Fin.sum_univ_one, I, C] at hform
    have hFVstep : finiteVariationIntegral (fun s ω => partialDeriv 0 (partialDeriv 0 F) (X s ω))
        (fun s ω => R0 (min s t) ω) t ω = -Rfinal t ω := by
      have hfun1 : (fun s ω => partialDeriv 0 (partialDeriv 0 F) (X s ω)) = fun s ω => -W s ω := by
        funext s ω; exact hpd00 s ω
      rw [hfun1]
      simp only [finiteVariationIntegral, Rfinal, W]
      rw [pathIntegral_neg]
      have hstop : pathIntegral (fun s : ℝ≥0 => ((Z s ω) ^ 2)⁻¹)
          (fun s : ℝ≥0 => R0 (min s t) ω) t =
          pathIntegral (fun s : ℝ≥0 => ((Z s ω) ^ 2)⁻¹) (fun s : ℝ≥0 => R0 s ω) t := by
        simpa only [min_self] using
          pathIntegral_stop hR0varω hR0contω.isRightContinuous
            (fun s : ℝ≥0 => ((Z s ω) ^ 2)⁻¹) t t
      rw [hstop]
    rw [hFVstep] at hform
    simp only [M]
    linarith [hform]
  have hlog_meas : Measurable[𝓕 0] (fun ω => Real.log (Z 0 ω)) :=
    Real.measurable_log.comp (hZ.stronglyAdapted 0).measurable
  have hC0clm : IsContinuousLocalMartingale 𝓕 P (fun t ω => Real.log (Z 0 ω)) :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun ω => Real.log (Z 0 ω)) hlog_meas).1
  have hMclm : IsContinuousLocalMartingale 𝓕 P M :=
    IsContinuousLocalMartingale.add h𝓕 hC0clm hI'.isContinuousLocalMartingale
  have hII0 : IsCovariation 𝓕 P I' I' (finiteVariationIntegral (fun t ω => V' t ω * V' t ω) R0) :=
    isCovariation_isStochasticIntegral h𝓕 hI' hI' hR0
  have hVVW : ∀ᵐ ω ∂P, ∀ s, V' s ω * V' s ω = W s ω := by
    filter_upwards [hpos, hZZ'] with ω hposω hω s
    simp only [V', W]
    rw [← hω s]
    have hz : Z s ω ≠ 0 := ne_of_gt (hposω s)
    field_simp [hz]
  have hFVVRfinal : Indistinguishable P (finiteVariationIntegral (fun t ω => V' t ω * V' t ω) R0)
      Rfinal := by
    filter_upwards [hVVW] with ω hω t
    simp only [finiteVariationIntegral, Rfinal]
    have hfun : (fun s => V' s ω * V' s ω) = fun s => W s ω := funext hω
    rw [hfun]
  have hIIfinal : IsCovariation 𝓕 P I' I' Rfinal :=
    IsCovariation.congr h𝓕 hII0 (Indistinguishable.refl P I') (Indistinguishable.refl P I') hFVVRfinal
  have hMsubI : Indistinguishable P (fun t ω => M t ω - M 0 ω) I' := by
    filter_upwards [hI'.zero] with ω h0 t
    simp only [M, h0]
    ring
  have hsub : IsCovariation 𝓕 P (fun t ω => M t ω - M 0 ω) (fun t ω => M t ω - M 0 ω) Rfinal :=
    IsCovariation.congr h𝓕 hIIfinal hMsubI.symm hMsubI.symm (Indistinguishable.refl P Rfinal)
  have hRfinal : IsCovariation 𝓕 P M M Rfinal :=
    (isCovariation_sub_initial_iff h𝓕 hMclm hMclm).2.mpr hsub
  have hZind : Indistinguishable P Z (realExponential M Rfinal) := by
    filter_upwards [hlogZ, hpos] with ω hlogω hposω t
    have hlogeq : Real.log (Z t ω) = M t ω - Rfinal t ω / 2 := hlogω t
    rw [show realExponential M Rfinal t ω = Real.exp (M t ω - Rfinal t ω / 2) from rfl, ← hlogeq,
      Real.exp_log (hposω t)]
  exact ⟨M, Rfinal, hMclm, hRfinal, hZind⟩

/-- [kallenberg2021], Lemma 19.22, first assertion: a process `Z`, almost surely continuous and
positive at all times, is a local martingale iff `Z_t = exp (M_t - [M]_t / 2)` almost surely, for
all `t` together, for some continuous local martingale `M`. The values `Z_0` and `M_0` are
arbitrary, and need not be integrable. -/
theorem isLocalMartingale_iff_exists_realExponential (h𝓕 : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) (hpos : ∀ᵐ ω ∂P, ∀ t, 0 < Z t ω) :
    IsLocalMartingale 𝓕 P Z ↔ ∃ M R : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P M ∧ IsCovariation 𝓕 P M M R ∧
      Indistinguishable P Z (realExponential M R) := by
  constructor
  · intro hZ
    exact exists_realExponential_of_isLocalMartingale h𝓕 hZ hcont hpos
  · rintro ⟨M, R, hM, hR, hZ⟩
    exact (IsContinuousLocalMartingale.congr h𝓕 (isContinuousLocalMartingale_realExponential h𝓕 hM hR)
      hZ.symm).toIsLocalMartingale

/-- [kallenberg2021], Lemma 19.22, last assertion: if `Z = 𝓔(M)`, then `[M, N] = Z⁻¹ · [Z, N]` for
every continuous local martingale `N`. Here `R = [M]`, `C = [Z, N]`, and the integral is a Stieltjes
integral, for each `ω`. -/
theorem isCovariation_of_indistinguishable_realExponential (h𝓕 : 𝓕.IsCompleteFor P) {Z M R N C : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hR : IsCovariation 𝓕 P M M R)
    (hZ : Indistinguishable P Z (realExponential M R)) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hC : IsCovariation 𝓕 P Z N C) : IsCovariation 𝓕 P M N (finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) C) := by
  classical
  let E : ℝ≥0 → Ω → ℝ := realExponential M R
  have hEclm : IsContinuousLocalMartingale 𝓕 P E := isContinuousLocalMartingale_realExponential h𝓕 hM hR
  have hZclm : IsContinuousLocalMartingale 𝓕 P Z := IsContinuousLocalMartingale.congr h𝓕 hEclm hZ.symm
  have hEcont : ∀ᵐ ω ∂P, Continuous fun t => E t ω := by
    filter_upwards [hM.continuous, hR.continuous] with ω hMω hRω
    exact Real.continuous_exp.comp (hMω.sub (hRω.div_const 2))
  have hZcont : ∀ᵐ ω ∂P, Continuous fun t => Z t ω := by
    filter_upwards [hEcont, hZ] with ω hE hZω
    have hfun : (fun t => Z t ω) = fun t => E t ω := funext hZω
    rwa [hfun]
  have hZpos : ∀ᵐ ω ∂P, ∀ t, 0 < Z t ω := by
    filter_upwards [hZ] with ω hZω t
    rw [hZω t]
    exact Real.exp_pos _
  obtain ⟨J, hJ, hJE⟩ := exists_isSemimartingaleIntegral_realExponential h𝓕 hM hR
  obtain ⟨hJclm, hJ0⟩ := isContinuousLocalMartingale_of_isSemimartingaleIntegral h𝓕 hM hJ
  obtain ⟨M', A', V', I', hdec', hI', hVA', hVV', hJind⟩ := hJ
  have hMdec : IsContinuousSemimartingaleDecomposition 𝓕 P M M (fun _ _ ↦ (0 : ℝ)) :=
    isContinuousSemimartingaleDecomposition_self hM
  obtain ⟨hMM', h0A'⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hMdec hdec'
  have hI'M : IsStochasticIntegral 𝓕 P M V' I' :=
    isStochasticIntegral_congr h𝓕 hI' hMM'.symm (Indistinguishable.refl P I')
  let K : ℝ≥0 → Ω → ℝ := covariation 𝓕 P M N
  have hK : IsCovariation 𝓕 P M N K := (isCovariation_covariation h𝓕 hM hN).1
  have hI'K : IsCovariation 𝓕 P I' N (finiteVariationIntegral V' K) :=
    hI'M.isCovariation N K hN hK
  have hFV0 : Indistinguishable P (fun t ω => finiteVariationIntegral V' A' t ω) (fun _ _ => (0 : ℝ)) := by
    filter_upwards [h0A'] with ω hω t
    simp only [finiteVariationIntegral]
    have hfun : (fun s => A' s ω) = fun _ => (0 : ℝ) := funext fun s => (hω s).symm
    rw [hfun]
    exact finiteVariationIntegral_zero_right V' t ω
  have hJI' : Indistinguishable P J I' := by
    filter_upwards [hJind, hFV0] with ω h1 h2 t
    rw [h1 t, h2 t, add_zero]
  have hJNK' : IsCovariation 𝓕 P J N (finiteVariationIntegral V' K) :=
    IsCovariation.congr h𝓕 hI'K hJI'.symm (Indistinguishable.refl P N) (Indistinguishable.refl P _)
  have hμ_eq : ∀ᵐ ω ∂P, integratorMeasure 𝓕 P M' A' ω =
      pathMeasure (fun t => covariation 𝓕 P M' M' t ω) := by
    filter_upwards [h0A'] with ω hω
    simp only [integratorMeasure]
    have hvar : pathVariationMeasure (fun t => A' t ω) = 0 := by
      have hfun : (fun t => A' t ω) = fun _ => (0 : ℝ) := funext fun t => (hω t).symm
      rw [hfun, pathVariationMeasure_const 0]
    rw [hvar, add_zero]
  have hVV'_path : ∀ᵐ ω ∂P,
      ∀ᵐ s ∂pathMeasure (fun t => covariation 𝓕 P M' M' t ω), E s ω = V' s ω := by
    filter_upwards [hVV', hμ_eq] with ω h1 h2
    have h1' : ∀ᵐ s ∂integratorMeasure 𝓕 P M' A' ω, E s ω = V' s ω := h1
    rwa [h2] at h1'
  have hR' : IsCovariation 𝓕 P M' M' R :=
    IsCovariation.congr h𝓕 hR hMM' hMM' (Indistinguishable.refl P R)
  have hCovR : Indistinguishable P (covariation 𝓕 P M' M') R :=
    isCovariation_unique h𝓕 hI'.integrator hI'.integrator
      ((isCovariation_covariation h𝓕 hI'.integrator hI'.integrator).1) hR'
  have hRpath_eq : ∀ᵐ ω ∂P,
      pathMeasure (fun t => covariation 𝓕 P M' M' t ω) = pathMeasure (fun t => R t ω) :=
    (pathMeasure_congr_of_indistinguishable hCovR).1
  have hVV'_R : ∀ᵐ ω ∂P, ∀ᵐ s ∂pathMeasure (fun t => R t ω), E s ω = V' s ω := by
    filter_upwards [hVV'_path, hRpath_eq] with ω h1 h2
    rwa [h2] at h1
  have hNN : IsCovariation 𝓕 P N N (covariation 𝓕 P N N) :=
    (isCovariation_covariation h𝓕 hN hN).1
  have hAC : ∀ᵐ ω ∂P,
      pathVariationMeasure (fun t => K t ω) ≪ pathMeasure (fun t => R t ω) :=
    ae_absolutelyContinuous_covariation h𝓕 hM hN hK hR hNN
  have hFVeq : Indistinguishable P (finiteVariationIntegral V' K) (finiteVariationIntegral E K) := by
    filter_upwards [hVV'_R, hAC, hK.hasLocallyFiniteVariation, hK.continuous] with
      ω hVR hACω hKvarω hKcontω t
    have hKrc : IsRightContinuous fun s => K s ω := hKcontω.isRightContinuous
    have hEqμ : (fun s : ℝ≥0 => V' s ω) =ᵐ[(pathVariationMeasure (fun s => K s ω)).restrict (Set.Ioc 0 t)]
        (fun s : ℝ≥0 => E s ω) :=
      ae_restrict_of_ae (hACω.ae_eq hVR).symm
    simpa only [finiteVariationIntegral] using pathIntegral_congr_ae hKvarω hKrc hEqμ
  have hJNE : IsCovariation 𝓕 P J N (finiteVariationIntegral E K) :=
    IsCovariation.congr h𝓕 hJNK' (Indistinguishable.refl P J) (Indistinguishable.refl P N) hFVeq
  have hEsubJ : Indistinguishable P (fun t ω => E t ω - E 0 ω) J := by
    filter_upwards [hJE, hJ0] with ω hω h0 t
    simp only [E]
    rw [hω t, hω 0, h0, add_zero]
    ring
  have hsubcov : IsCovariation 𝓕 P (fun t ω => E t ω - E 0 ω) N (finiteVariationIntegral E K) :=
    IsCovariation.congr h𝓕 hJNE hEsubJ.symm (Indistinguishable.refl P N) (Indistinguishable.refl P _)
  have hE_cov : IsCovariation 𝓕 P E N (finiteVariationIntegral E K) :=
    (isCovariation_sub_initial_iff h𝓕 hEclm hN).1.mpr hsubcov
  have hZ_cov : IsCovariation 𝓕 P Z N (finiteVariationIntegral E K) :=
    IsCovariation.congr h𝓕 hE_cov hZ.symm (Indistinguishable.refl P N) (Indistinguishable.refl P _)
  have hCeq : Indistinguishable P C (finiteVariationIntegral E K) :=
    isCovariation_unique h𝓕 hZclm hN hC hZ_cov
  have hFVEZ : Indistinguishable P (finiteVariationIntegral E K) (finiteVariationIntegral Z K) := by
    filter_upwards [hZ] with ω hω t
    simp only [finiteVariationIntegral]
    have hfun : (fun s => E s ω) = fun s => Z s ω := funext fun s => (hω s).symm
    rw [hfun]
  have hCeqZ : Indistinguishable P C (finiteVariationIntegral Z K) := hCeq.trans hFVEZ
  have hCint : Indistinguishable P (finiteVariationIntegral (fun s ω => (Z s ω)⁻¹) C)
      (finiteVariationIntegral (fun s ω => (Z s ω)⁻¹) (finiteVariationIntegral Z K)) :=
    (pathMeasure_congr_of_indistinguishable hCeqZ).2.2 (fun s ω => (Z s ω)⁻¹)
  have hfinalC : Indistinguishable P (finiteVariationIntegral (fun s ω => (Z s ω)⁻¹) C) K := by
    filter_upwards [hCint, hZcont, hZpos, hK.hasLocallyFiniteVariation, hK.continuous, hK.zero] with
      ω hCintω hZcontω hZposω hKvarω hKcontω hK0ω t
    rw [hCintω t]
    have hKrc : IsRightContinuous fun s => K s ω := hKcontω.isRightContinuous
    have hint_v : ∀ t, IntegrableOn (fun s => Z s ω) (Set.Ioc 0 t)
        (pathVariationMeasure fun s => K s ω) :=
      fun t => integrableOn_pathVariationMeasure_of_continuous_of_rightContinuous hKvarω hKrc hZcontω t
    have hint_u : IntegrableOn (fun s => (Z s ω)⁻¹ * Z s ω) (Set.Ioc 0 t)
        (pathVariationMeasure fun s => K s ω) := by
      have h1 : IntegrableOn (fun _ : ℝ≥0 => (1 : ℝ)) (Set.Ioc 0 t)
          (pathVariationMeasure fun s => K s ω) :=
        integrableOn_const (pathVariationMeasure_Ioc_lt_top hKvarω hKrc t).ne
      refine h1.congr_fun ?_ measurableSet_Ioc
      intro s _
      exact (inv_mul_cancel₀ (ne_of_gt (hZposω s))).symm
    have hcomp := pathIntegral_pathIntegral hKvarω hKrc hint_v
      (u := fun s => (Z s ω)⁻¹) hint_u
    have hleft : finiteVariationIntegral (fun s ω => (Z s ω)⁻¹) (finiteVariationIntegral Z K) t ω =
        pathIntegral (fun s => (Z s ω)⁻¹) (pathIntegral (fun s => Z s ω) (fun s => K s ω)) t := by
      simp only [finiteVariationIntegral]
    rw [hleft, hcomp]
    have hprod : pathIntegral (fun s => (Z s ω)⁻¹ * Z s ω) (fun s => K s ω) t =
        pathIntegral (fun _ : ℝ≥0 => (1 : ℝ)) (fun s => K s ω) t := by
      refine pathIntegral_congr (fun s => K s ω) fun s _ _ => ?_
      exact inv_mul_cancel₀ (ne_of_gt (hZposω s))
    rw [hprod, pathIntegral_one_eq_self hKvarω hKrc hK0ω t]
  exact IsCovariation.congr h𝓕 hK (Indistinguishable.refl P M) (Indistinguishable.refl P N) hfinalC.symm

end Kallenberg.Internal.BrownianCalculus
