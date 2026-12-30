/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Zero
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.VariationIntegrands
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralDefinition
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralExistence
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralAlgebra
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.StieltjesMeasureChecks
public import Kallenberg.Internal.StochasticCalculus.CovariationIntegrability
public import Kallenberg.Internal.StochasticCalculus.BasicCovariationChecks
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity

/-! # Auxiliary results: continuous integrands, special cases, step processes, bilinearity

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.SemimartingaleIntegral`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

section Helpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A variation integrand remains a variation integrand when the variation process is changed to an
indistinguishable version. -/
private lemma isVariationIntegrand_congr_indistinguishable {A A' V : ℝ≥0 → Ω → ℝ}
    (h : IsVariationIntegrand 𝓕 P A V) (hAA' : Indistinguishable P A A') :
    IsVariationIntegrand 𝓕 P A' V := by
  refine ⟨h.isStronglyProgressive, ?_⟩
  have hvar := (pathMeasure_congr_of_indistinguishable hAA').2.1
  filter_upwards [h.lt_top, hvar] with ω hlt hω t
  rw [← hω]
  exact hlt t

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The zero process belongs to `L(A)` for every progressive process. -/
private lemma isVariationIntegrand_zero_of_stronglyProgressive {V : ℝ≥0 → Ω → ℝ}
    (hV : IsStronglyProgressive 𝓕 V) :
    IsVariationIntegrand 𝓕 P (fun _ _ ↦ (0 : ℝ)) V := by
  refine ⟨hV, ?_⟩
  filter_upwards with ω t
  simp [pathVariationMeasure_const 0]

omit [𝓕.IsRightContinuous] in
/-- The zero process is a continuous local martingale. -/
private lemma isContinuousLocalMartingale_zero :
    IsContinuousLocalMartingale 𝓕 P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) :=
  (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const).1

/-- The zero process is an integrand of `L(M)` for every continuous local martingale `M`. -/
private lemma isMartingaleIntegrand_zero_integrator (h𝓕 : 𝓕.IsCompleteFor P) {V : ℝ≥0 → Ω → ℝ}
    (hV : IsStronglyProgressive 𝓕 V) :
    IsMartingaleIntegrand 𝓕 P (fun _ _ ↦ (0 : ℝ)) V := by
  have hzero := isContinuousLocalMartingale_zero (P := P) (𝓕 := 𝓕)
  have hcov0 : IsCovariation 𝓕 P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ))
      (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const).2.1
  have hind : Indistinguishable P (covariation 𝓕 P (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)))
      (fun _ _ ↦ (0 : ℝ)) :=
    ((isCovariation_covariation h𝓕 hzero hzero).2 _ hcov0).symm
  refine ⟨hV, ?_⟩
  filter_upwards [hind] with ω hω t
  simp only [increasingIntegral]
  have hpath : (fun s ↦ covariation 𝓕 P (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) s ω) = fun _ ↦ 0 := by
    funext s
    exact hω s
  rw [hpath, pathMeasure_const 0]
  simp

/-- The zero process is a version of the stochastic integral against the zero integrator. -/
private lemma isStochasticIntegral_zero_integrator (h𝓕 : 𝓕.IsCompleteFor P) {V : ℝ≥0 → Ω → ℝ}
    (hV : IsStronglyProgressive 𝓕 V) :
    IsStochasticIntegral 𝓕 P (fun _ _ ↦ (0 : ℝ)) V (fun _ _ ↦ (0 : ℝ)) := by
  have hzero := isContinuousLocalMartingale_zero (P := P) (𝓕 := 𝓕)
  have hconst := isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const
  refine ⟨hzero, isMartingaleIntegrand_zero_integrator h𝓕 hV, hzero, ?_, ?_⟩
  · filter_upwards with ω
    rfl
  · intro N C hN hC
    have h0N : IsCovariation 𝓕 P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) N (fun _ _ ↦ (0 : ℝ)) :=
      hconst.2.2 N hN
    have hCN : Indistinguishable P C (fun _ _ ↦ (0 : ℝ)) :=
      isCovariation_unique h𝓕 hzero hN hC h0N
    have hFV : Indistinguishable P (finiteVariationIntegral V C) (fun _ _ ↦ (0 : ℝ)) := by
      have hpm := (pathMeasure_congr_of_indistinguishable hCN).2.2 V
      filter_upwards [hpm] with ω hω t
      rw [hω t, finiteVariationIntegral_zero_right]
    exact IsCovariation.congr h𝓕 h0N (Indistinguishable.refl P _) (Indistinguishable.refl P N) hFV.symm

end Helpers

/-! ### Continuous integrands -/

section ContinuousIntegrand

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- A progressive process that is almost surely bounded on every finite interval `[0, t]` belongs to
`L(X)` for every continuous semi-martingale `X`. -/
theorem isSemimartingaleIntegrand_of_bounded (h𝓕 : 𝓕.IsCompleteFor P) {X V : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (hV : IsStronglyProgressive 𝓕 V)
    (hb : ∀ᵐ ω ∂P, ∀ t, ∃ C : ℝ, ∀ s ≤ t, |V s ω| ≤ C) :
    IsSemimartingaleIntegrand 𝓕 P X V := by
  obtain ⟨M, A, hXdec⟩ := hX
  exact ⟨M, A, hXdec,
    isMartingaleIntegrand_of_bounded h𝓕 hXdec.isContinuousLocalMartingale hV hb,
    isVariationIntegrand_of_bounded hXdec.continuous_variation hXdec.hasLocallyFiniteVariation hV hb⟩

/-- Check of `IsSemimartingaleIntegrand` and `IsSemimartingaleIntegral`: an adapted process with
continuous paths for every `ω` is in `L(X)`. If the paths are continuous almost surely, the integral
still exists. -/
theorem exists_isSemimartingaleIntegral_of_continuous (h𝓕 : 𝓕.IsCompleteFor P) {X V : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (hV : Adapted 𝓕 V) :
    ((∀ ω, Continuous fun t ↦ V t ω) → IsSemimartingaleIntegrand 𝓕 P X V) ∧
      ((∀ᵐ ω ∂P, Continuous fun t ↦ V t ω) → ∃ Y : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P X V Y) := by
  constructor
  · intro hVc
    have hprog : IsStronglyProgressive 𝓕 V :=
      hV.stronglyAdapted.isStronglyProgressive_of_continuous hVc
    exact isSemimartingaleIntegrand_of_bounded h𝓕 hX hprog (.of_forall fun ω t ↦ exists_abs_le_of_continuous (hVc ω) t)
  · intro hVc
    obtain ⟨V', hV'ad, hV'c, hVV'⟩ :=
      exists_continuous_indistinguishable h𝓕 hV.stronglyAdapted hVc
    have hV'prog : IsStronglyProgressive 𝓕 V' :=
      hV'ad.isStronglyProgressive_of_continuous hV'c
    have hV'sm : IsSemimartingaleIntegrand 𝓕 P X V' :=
      isSemimartingaleIntegrand_of_bounded h𝓕 hX hV'prog (.of_forall fun ω t ↦ exists_abs_le_of_continuous (hV'c ω) t)
    have hExt : IsExtendedSemimartingaleIntegrand 𝓕 P X V' :=
      (exists_isSemimartingaleIntegral h𝓕 (X := X) (V := V')).1 hV'sm
    obtain ⟨Y, hY⟩ := (exists_isSemimartingaleIntegral h𝓕 (X := X) (V := V')).2 hExt
    obtain ⟨M, A, hXdec⟩ := hX
    have hveq : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω, V' s ω = V s ω := by
      filter_upwards [hVV'] with ω hω
      exact ae_of_all _ fun s ↦ (hω s).symm
    exact ⟨Y, (IsSemimartingaleIntegral.congr_ae h𝓕 hXdec hY hveq)⟩

end ContinuousIntegrand

/-! ### Special cases: local martingales and finite variation processes -/

section SpecialCases

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Check of `IsSemimartingaleIntegral`: for a continuous local martingale it is the integral of
`[kallenberg2021]`, Theorem 18.11, and for a process of locally finite variation it is the Stieltjes
integral. -/
theorem isSemimartingaleIntegral_special_cases (h𝓕 : 𝓕.IsCompleteFor P) {V Y : ℝ≥0 → Ω → ℝ} :
    (∀ M : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P M → IsMartingaleIntegrand 𝓕 P M V →
      (IsSemimartingaleIntegral 𝓕 P M V Y ↔ IsStochasticIntegral 𝓕 P M V Y)) ∧
      ∀ A : ℝ≥0 → Ω → ℝ, IsContinuousSemimartingaleDecomposition 𝓕 P A (fun _ _ ↦ 0) A → IsVariationIntegrand 𝓕 P A V →
        (IsSemimartingaleIntegral 𝓕 P A V Y ↔ Indistinguishable P Y (finiteVariationIntegral V A)) := by
  constructor
  · intro M hM hMV
    have hdec : IsContinuousSemimartingaleDecomposition 𝓕 P M M (fun _ _ ↦ (0 : ℝ)) :=
      { adapted := hM.toIsLocalMartingale.stronglyAdapted.adapted
        isContinuousLocalMartingale := hM
        adapted_variation := adapted_const 𝓕 (0 : ℝ)
        continuous_variation := .of_forall fun _ ↦ continuous_const
        zero_variation := .of_forall fun _ ↦ rfl
        hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero (P := P)
        indistinguishable := .of_forall fun _ _ ↦ by simp }
    have hzeroVar : IsVariationIntegrand 𝓕 P (fun _ _ ↦ (0 : ℝ)) V :=
      isVariationIntegrand_zero_of_stronglyProgressive hMV.isStronglyProgressive
    obtain ⟨I, hI, -⟩ := exists_isStochasticIntegral h𝓕 hM hMV
    have hvv : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M (fun _ _ ↦ (0 : ℝ)) ω, V s ω = V s ω := by
      filter_upwards with ω
      exact ae_of_all _ fun s ↦ rfl
    have hiff := isSemimartingaleIntegral_iff_of_decomposition h𝓕 hdec hI hzeroVar hvv (Y := Y)
    have hfun : (fun t ω ↦ I t ω + finiteVariationIntegral V (fun _ _ ↦ (0 : ℝ)) t ω) = I := by
      funext t ω
      simp [finiteVariationIntegral_zero_right]
    rw [hfun] at hiff
    constructor
    · intro hSM
      exact isStochasticIntegral_congr h𝓕 hI (Indistinguishable.refl P M) (hiff.mp hSM).symm
    · intro hY
      exact hiff.mpr (isStochasticIntegral_unique h𝓕 hY hI)
  · intro A hAdec hAV
    have hI0 : IsStochasticIntegral 𝓕 P (fun _ _ ↦ (0 : ℝ)) V (fun _ _ ↦ (0 : ℝ)) :=
      isStochasticIntegral_zero_integrator h𝓕 hAV.isStronglyProgressive
    have hvv : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P (fun _ _ ↦ (0 : ℝ)) A ω, V s ω = V s ω := by
      filter_upwards with ω
      exact ae_of_all _ fun s ↦ rfl
    have hiff := isSemimartingaleIntegral_iff_of_decomposition h𝓕 hAdec hI0 hAV hvv (Y := Y)
    have hfun : (fun t ω ↦ (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) t ω +
        finiteVariationIntegral V A t ω) = finiteVariationIntegral V A := by
      funext t ω
      simp
    rw [hfun] at hiff
    exact hiff

end SpecialCases

/-! ### Step processes -/

section StepProcesses

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A step process is bounded on each `[0, t]` by the sum of the absolute values of its
coefficients. -/
private lemma stepProcess_toProcess_bound (V : StepProcess 𝓕) (ω : Ω) (t : ℝ≥0) :
    ∃ C : ℝ, ∀ s ≤ t, |V.toProcess s ω| ≤ C := by
  refine ⟨∑ k, |V.coeff k ω|, fun s _ ↦ ?_⟩
  simp only [StepProcess.toProcess]
  calc |∑ k, ({x | V.time k.castSucc x < (s : WithTop ℝ≥0) ∧
              (s : WithTop ℝ≥0) ≤ V.time k.succ x}.indicator (V.coeff k)) ω|
      ≤ ∑ k, |({x | V.time k.castSucc x < (s : WithTop ℝ≥0) ∧
          (s : WithTop ℝ≥0) ≤ V.time k.succ x}.indicator (V.coeff k)) ω| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |V.coeff k ω| := Finset.sum_le_sum fun k _ ↦ by
        by_cases h : V.time k.castSucc ω < (s : WithTop ℝ≥0) ∧
            (s : WithTop ℝ≥0) ≤ V.time k.succ ω
        · rw [Set.indicator_of_mem (show ω ∈ {x | V.time k.castSucc x < (s : WithTop ℝ≥0) ∧
            (s : WithTop ℝ≥0) ≤ V.time k.succ x} from h)]
        · rw [Set.indicator_of_notMem (show ω ∉ {x | V.time k.castSucc x < (s : WithTop ℝ≥0) ∧
            (s : WithTop ℝ≥0) ≤ V.time k.succ x} from h), abs_zero]
          exact abs_nonneg _

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The elementary integral of a step process is additive in the integrator. -/
private lemma stepProcess_integral_add (V : StepProcess 𝓕) {X M A : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h : ∀ t, X t ω = M t ω + A t ω) (t : ℝ≥0) :
    V.integral X t ω = V.integral M t ω + V.integral A t ω := by
  have hop : ∀ (u : Ω → WithTop ℝ≥0), stoppedProcess X u t ω =
      stoppedProcess M u t ω + stoppedProcess A u t ω := by
    intro u
    simp only [stoppedProcess]
    exact h _
  simp only [StepProcess.integral]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hop (V.time k.succ), hop (V.time k.castSucc)]
  ring

/-- Check of `IsSemimartingaleIntegral`: a step process is in `L(X)`, and its integral is the
elementary one. -/
theorem isSemimartingaleIntegral_stepProcess (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (V : StepProcess 𝓕) :
    IsSemimartingaleIntegrand 𝓕 P X V.toProcess ∧ IsSemimartingaleIntegral 𝓕 P X V.toProcess (V.integral X) := by
  obtain ⟨M, A, hXdec⟩ := hX
  have hprog : IsStronglyProgressive 𝓕 V.toProcess :=
    (stepProcess_isStronglyPredictable_and_zero V).1.isStronglyProgressive
  obtain ⟨Q, hQ, -⟩ :=
    exists_isCovariation h𝓕 hXdec.isContinuousLocalMartingale hXdec.isContinuousLocalMartingale
  have hMV : IsMartingaleIntegrand 𝓕 P M V.toProcess :=
    (isMartingaleIntegrand_iff_and_stepProcess h𝓕 hXdec.isContinuousLocalMartingale hQ).2 V
  have hAV : IsVariationIntegrand 𝓕 P A V.toProcess :=
    isVariationIntegrand_of_bounded hXdec.continuous_variation hXdec.hasLocallyFiniteVariation hprog
      (.of_forall fun ω t ↦ stepProcess_toProcess_bound V ω t)
  have hSM : IsSemimartingaleIntegrand 𝓕 P X V.toProcess := ⟨M, A, hXdec, hMV, hAV⟩
  have hI : IsStochasticIntegral 𝓕 P M V.toProcess (V.integral M) :=
    isStochasticIntegral_stepProcess h𝓕 hXdec.isContinuousLocalMartingale V
  have hvv : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω, V.toProcess s ω = V.toProcess s ω := by
    filter_upwards with ω
    exact ae_of_all _ fun s ↦ rfl
  have hFV : ∀ᵐ ω ∂P, ∀ t, finiteVariationIntegral V.toProcess A t ω = V.integral A t ω := by
    filter_upwards [hXdec.hasLocallyFiniteVariation, hXdec.continuous_variation] with ω hvar hcont t
    exact finiteVariationIntegral_toProcess V A hvar hcont.isRightContinuous t
  have hind : Indistinguishable P (V.integral X)
      (fun t ω ↦ V.integral M t ω + finiteVariationIntegral V.toProcess A t ω) := by
    filter_upwards [hXdec.indistinguishable, hFV] with ω hXω hFVω t
    rw [stepProcess_integral_add V hXω t, hFVω t]
  exact ⟨hSM, (isSemimartingaleIntegral_iff_of_decomposition h𝓕 hXdec hI hAV hvv (Y := V.integral X)).mpr hind⟩

end StepProcesses

/-! ### Linearity of the class of integrands and of the integral -/

section Linearity

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The class `L(A)` is closed under linear combinations. -/
private lemma isVariationIntegrand_linear {A U V : ℝ≥0 → Ω → ℝ}
    (hU : IsVariationIntegrand 𝓕 P A U) (hV : IsVariationIntegrand 𝓕 P A V) (a b : ℝ) :
    IsVariationIntegrand 𝓕 P A (fun t ω ↦ a * U t ω + b * V t ω) := by
  have hprog : IsStronglyProgressive 𝓕 fun t ω ↦ a * U t ω + b * V t ω :=
    ((isStronglyProgressive_const 𝓕 a).mul hU.isStronglyProgressive).add
      ((isStronglyProgressive_const 𝓕 b).mul hV.isStronglyProgressive)
  refine ⟨hprog, ?_⟩
  filter_upwards [hU.lt_top, hV.lt_top] with ω hUω hVω t
  have hUsec : Measurable fun s : ℝ≥0 ↦ U s ω :=
    (IsStronglyProgressive.measurable_uncurry hU.isStronglyProgressive).comp
      (measurable_id.prodMk measurable_const)
  have hVsec : Measurable fun s : ℝ≥0 ↦ V s ω :=
    (IsStronglyProgressive.measurable_uncurry hV.isStronglyProgressive).comp
      (measurable_id.prodMk measurable_const)
  have hstep : ∫⁻ s in Set.Ioc 0 t, ‖a * U s ω + b * V s ω‖ₑ
        ∂pathVariationMeasure (fun s ↦ A s ω) ≤
      ‖a‖ₑ * ∫⁻ s in Set.Ioc 0 t, ‖U s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω) +
        ‖b‖ₑ * ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω) := by
    calc ∫⁻ s in Set.Ioc 0 t, ‖a * U s ω + b * V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω)
        ≤ ∫⁻ s in Set.Ioc 0 t, (‖a * U s ω‖ₑ + ‖b * V s ω‖ₑ)
            ∂pathVariationMeasure (fun s ↦ A s ω) :=
          lintegral_mono fun s ↦ enorm_add_le _ _
      _ = ∫⁻ s in Set.Ioc 0 t, ‖a * U s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω) +
          ∫⁻ s in Set.Ioc 0 t, ‖b * V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω) := by
          rw [lintegral_add_left (hUsec.const_mul a).enorm]
      _ = ‖a‖ₑ * ∫⁻ s in Set.Ioc 0 t, ‖U s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω) +
          ‖b‖ₑ * ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω) := by
          simp_rw [enorm_mul]
          rw [lintegral_const_mul _ hUsec.enorm, lintegral_const_mul _ hVsec.enorm]
  exact lt_of_le_of_lt hstep (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (enorm_lt_top (x := a)) (hUω t),
      ENNReal.mul_lt_top (enorm_lt_top (x := b)) (hVω t)⟩)

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The Stieltjes integral `V · A` is linear in the integrand. -/
private lemma finiteVariationIntegral_linear_integrand {A U V : ℝ≥0 → Ω → ℝ}
    (hAcont : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω)
    (hAvar : HasLocallyFiniteVariation P A)
    (hU : IsVariationIntegrand 𝓕 P A U) (hV : IsVariationIntegrand 𝓕 P A V) (a b : ℝ) :
    ∀ᵐ ω ∂P, ∀ t, finiteVariationIntegral (fun t ω ↦ a * U t ω + b * V t ω) A t ω =
      a * finiteVariationIntegral U A t ω + b * finiteVariationIntegral V A t ω := by
  filter_upwards [hAcont, hAvar, hU.lt_top, hV.lt_top] with ω hAc hAv hUfin hVfin t
  have hrc : IsRightContinuous fun s ↦ A s ω := hAc.isRightContinuous
  have hvar : LocallyBoundedVariationOn (fun s ↦ A s ω) Set.univ := hAv
  have hUsec : Measurable fun s : ℝ≥0 ↦ U s ω :=
    (IsStronglyProgressive.measurable_uncurry hU.isStronglyProgressive).comp
      (measurable_id.prodMk measurable_const)
  have hVsec : Measurable fun s : ℝ≥0 ↦ V s ω :=
    (IsStronglyProgressive.measurable_uncurry hV.isStronglyProgressive).comp
      (measurable_id.prodMk measurable_const)
  have hUint : IntegrableOn (fun s ↦ U s ω) (Set.Ioc 0 t)
      (pathVariationMeasure fun s ↦ A s ω) :=
    integrableOn_of_lintegral_lt_top hUsec (hUfin t)
  have hVint : IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t)
      (pathVariationMeasure fun s ↦ A s ω) :=
    integrableOn_of_lintegral_lt_top hVsec (hVfin t)
  have hUa : IntegrableOn (fun s ↦ a * U s ω) (Set.Ioc 0 t)
      (pathVariationMeasure fun s ↦ A s ω) := hUint.const_mul a
  have hVb : IntegrableOn (fun s ↦ b * V s ω) (Set.Ioc 0 t)
      (pathVariationMeasure fun s ↦ A s ω) := hVint.const_mul b
  simp only [finiteVariationIntegral]
  rw [pathIntegral_add hvar hrc hUa hVb,
    pathIntegral_const_mul a (fun s ↦ U s ω) (fun s ↦ A s ω) t,
    pathIntegral_const_mul b (fun s ↦ V s ω) (fun s ↦ A s ω) t]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The Stieltjes integral `V · A` is linear in the integrator. -/
private lemma finiteVariationIntegral_linear_integrator {A A' V : ℝ≥0 → Ω → ℝ}
    (hAc : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω)
    (hAv : HasLocallyFiniteVariation P A)
    (hAc' : ∀ᵐ ω ∂P, Continuous fun t ↦ A' t ω)
    (hAv' : HasLocallyFiniteVariation P A')
    (hVA : IsVariationIntegrand 𝓕 P A V)
    (hVA' : IsVariationIntegrand 𝓕 P A' V) (a b : ℝ) :
    ∀ᵐ ω ∂P, ∀ t, finiteVariationIntegral V (fun t ω ↦ a * A t ω + b * A' t ω) t ω =
      a * finiteVariationIntegral V A t ω + b * finiteVariationIntegral V A' t ω := by
  filter_upwards [hAc, hAv, hAc', hAv', hVA.lt_top, hVA'.lt_top] with
    ω hAcω hAvω hAc'ω hAv'ω hVAfin hVA'fin t
  have hrc : IsRightContinuous fun s ↦ A s ω := hAcω.isRightContinuous
  have hrc' : IsRightContinuous fun s ↦ A' s ω := hAc'ω.isRightContinuous
  have hvar : LocallyBoundedVariationOn (fun s ↦ A s ω) Set.univ := hAvω
  have hvar' : LocallyBoundedVariationOn (fun s ↦ A' s ω) Set.univ := hAv'ω
  have hVsec : Measurable fun s : ℝ≥0 ↦ V s ω :=
    (IsStronglyProgressive.measurable_uncurry hVA.isStronglyProgressive).comp
      (measurable_id.prodMk measurable_const)
  have hVint : IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t)
      (pathVariationMeasure fun s ↦ A s ω) :=
    integrableOn_of_lintegral_lt_top hVsec (hVAfin t)
  have hVint' : IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t)
      (pathVariationMeasure fun s ↦ A' s ω) :=
    integrableOn_of_lintegral_lt_top hVsec (hVA'fin t)
  have hVa : IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t)
      (pathVariationMeasure fun s ↦ a * A s ω) := by
    rw [pathVariationMeasure_const_mul a hvar hrc, IntegrableOn, Measure.restrict_smul]
    exact hVint.integrable.smul_measure enorm_ne_top
  have hVb : IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t)
      (pathVariationMeasure fun s ↦ b * A' s ω) := by
    rw [pathVariationMeasure_const_mul b hvar' hrc', IntegrableOn, Measure.restrict_smul]
    exact hVint'.integrable.smul_measure enorm_ne_top
  simp only [finiteVariationIntegral]
  rw [show (fun s : ℝ≥0 ↦ a * A s ω + b * A' s ω) =
      fun s ↦ (fun s ↦ a * A s ω) s + (fun s ↦ b * A' s ω) s from rfl,
    pathIntegral_add_integrator (locallyBoundedVariationOn_const_mul hvar a) (hrc.const_smul a)
      (locallyBoundedVariationOn_const_mul hvar' b) (hrc'.const_smul b) hVa hVb,
    pathIntegral_const_mul_integrator a (fun s ↦ V s ω) hvar hrc t,
    pathIntegral_const_mul_integrator b (fun s ↦ V s ω) hvar' hrc' t]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- `V` is in `L(a A + b A')` when it is in `L(A)` and `L(A')`. -/
private lemma isVariationIntegrand_linear_integrator {A A' V : ℝ≥0 → Ω → ℝ}
    (hAc : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω)
    (hAv : HasLocallyFiniteVariation P A)
    (hAc' : ∀ᵐ ω ∂P, Continuous fun t ↦ A' t ω)
    (hAv' : HasLocallyFiniteVariation P A')
    (hVA : IsVariationIntegrand 𝓕 P A V)
    (hVA' : IsVariationIntegrand 𝓕 P A' V) (a b : ℝ) :
    IsVariationIntegrand 𝓕 P (fun t ω ↦ a * A t ω + b * A' t ω) V := by
  have hprog : IsStronglyProgressive 𝓕 V := hVA.isStronglyProgressive
  refine ⟨hprog, ?_⟩
  filter_upwards [hAc, hAv, hAc', hAv', hVA.lt_top, hVA'.lt_top] with
    ω hAcω hAvω hAc'ω hAv'ω hVAfin hVA'fin t
  have hrc : IsRightContinuous fun s ↦ A s ω := hAcω.isRightContinuous
  have hrc' : IsRightContinuous fun s ↦ A' s ω := hAc'ω.isRightContinuous
  have hvar : LocallyBoundedVariationOn (fun s ↦ A s ω) Set.univ := hAvω
  have hvar' : LocallyBoundedVariationOn (fun s ↦ A' s ω) Set.univ := hAv'ω
  let μA : Measure ℝ≥0 := pathVariationMeasure fun s ↦ A s ω
  let μA' : Measure ℝ≥0 := pathVariationMeasure fun s ↦ A' s ω
  let μC : Measure ℝ≥0 := pathVariationMeasure fun s ↦ a * A s ω + b * A' s ω
  have hle : μC ≤ ‖a‖ₑ • μA + ‖b‖ₑ • μA' := by
    calc μC = pathVariationMeasure (fun s ↦ (fun s ↦ a * A s ω) s + (fun s ↦ b * A' s ω) s) := rfl
      _ ≤ pathVariationMeasure (fun s ↦ a * A s ω) +
            pathVariationMeasure (fun s ↦ b * A' s ω) :=
          pathVariationMeasure_add_le (locallyBoundedVariationOn_const_mul hvar a) (hrc.const_smul a)
            (locallyBoundedVariationOn_const_mul hvar' b) (hrc'.const_smul b)
      _ = ‖a‖ₑ • μA + ‖b‖ₑ • μA' := by
          rw [pathVariationMeasure_const_mul a hvar hrc,
            pathVariationMeasure_const_mul b hvar' hrc']
  have hint : ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂μC ≤
      ‖a‖ₑ * ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂μA +
        ‖b‖ₑ * ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂μA' := by
    have h1 : ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂μC ≤
        ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂(‖a‖ₑ • μA + ‖b‖ₑ • μA') :=
      lintegral_mono' (Measure.restrict_mono_measure hle (Set.Ioc 0 t)) le_rfl
    simpa only [Measure.restrict_add, Measure.restrict_smul, lintegral_add_measure,
      lintegral_smul_measure, smul_eq_mul] using h1
  exact lt_of_le_of_lt hint (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (enorm_lt_top (x := a)) (hVAfin t),
      ENNReal.mul_lt_top (enorm_lt_top (x := b)) (hVA'fin t)⟩)

/-- With a fixed canonical decomposition, the integral is linear in the integrand. -/
private lemma isSemimartingaleIntegral_linear_integrand_of_decomposition
    (h𝓕 : 𝓕.IsCompleteFor P) {X M A U V I J : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A)
    (hUM : IsMartingaleIntegrand 𝓕 P M U) (hUA : IsVariationIntegrand 𝓕 P A U)
    (hVM : IsMartingaleIntegrand 𝓕 P M V) (hVA : IsVariationIntegrand 𝓕 P A V)
    (hI : IsSemimartingaleIntegral 𝓕 P X U I) (hJ : IsSemimartingaleIntegral 𝓕 P X V J) (a b : ℝ) :
    IsSemimartingaleIntegrand 𝓕 P X (fun t ω ↦ a * U t ω + b * V t ω) ∧
      IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ a * U t ω + b * V t ω)
        fun t ω ↦ a * I t ω + b * J t ω := by
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ a * U t ω + b * V t ω
  let K : ℝ≥0 → Ω → ℝ := fun t ω ↦ a * I t ω + b * J t ω
  obtain ⟨I₀, hI₀, -⟩ := exists_isStochasticIntegral h𝓕 hX.isContinuousLocalMartingale hUM
  obtain ⟨J₀, hJ₀, -⟩ := exists_isStochasticIntegral h𝓕 hX.isContinuousLocalMartingale hVM
  have hLinI : IsStochasticIntegral 𝓕 P M W (fun t ω ↦ a * I₀ t ω + b * J₀ t ω) :=
    isStochasticIntegral_linear_integrand h𝓕 hI₀ hJ₀ a b
  have hAcomb : IsVariationIntegrand 𝓕 P A W :=
    isVariationIntegrand_linear hUA hVA a b
  have hvvU : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω, U s ω = U s ω := by
    filter_upwards with ω
    exact ae_of_all _ fun s ↦ rfl
  have hvvV : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω, V s ω = V s ω := by
    filter_upwards with ω
    exact ae_of_all _ fun s ↦ rfl
  have hvvW : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω, W s ω = W s ω := by
    filter_upwards with ω
    exact ae_of_all _ fun s ↦ rfl
  have hIind : Indistinguishable P I (fun t ω ↦ I₀ t ω + finiteVariationIntegral U A t ω) :=
    (isSemimartingaleIntegral_iff_of_decomposition h𝓕 hX hI₀ hUA hvvU (Y := I)).mp hI
  have hJind : Indistinguishable P J (fun t ω ↦ J₀ t ω + finiteVariationIntegral V A t ω) :=
    (isSemimartingaleIntegral_iff_of_decomposition h𝓕 hX hJ₀ hVA hvvV (Y := J)).mp hJ
  have hFVlin := finiteVariationIntegral_linear_integrand hX.continuous_variation hX.hasLocallyFiniteVariation
    hUA hVA a b
  have hind : Indistinguishable P K
      (fun t ω ↦ (fun t ω ↦ a * I₀ t ω + b * J₀ t ω) t ω + finiteVariationIntegral W A t ω) := by
    filter_upwards [hIind, hJind, hFVlin] with ω h1 h2 h3 t
    change a * I t ω + b * J t ω = (a * I₀ t ω + b * J₀ t ω) +
      finiteVariationIntegral (fun s ω ↦ a * U s ω + b * V s ω) A t ω
    rw [h1 t, h2 t, h3 t]
    ring
  refine ⟨⟨M, A, hX, hLinI.integrand, hAcomb⟩, ?_⟩
  exact (isSemimartingaleIntegral_iff_of_decomposition h𝓕 hX hLinI hAcomb hvvW (Y := K)).mpr hind

/-- With fixed canonical decompositions, the integral is linear in the integrator. -/
private lemma isSemimartingaleIntegral_linear_integrator_of_decomposition
    (h𝓕 : 𝓕.IsCompleteFor P) {X M A X' M' A' V J J' : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A)
    (hX' : IsContinuousSemimartingaleDecomposition 𝓕 P X' M' A')
    (hVM : IsMartingaleIntegrand 𝓕 P M V) (hVA : IsVariationIntegrand 𝓕 P A V)
    (hVM' : IsMartingaleIntegrand 𝓕 P M' V) (hVA' : IsVariationIntegrand 𝓕 P A' V)
    (hJ : IsSemimartingaleIntegral 𝓕 P X V J) (hJ' : IsSemimartingaleIntegral 𝓕 P X' V J') (a b : ℝ) :
    IsSemimartingaleIntegrand 𝓕 P (fun t ω ↦ a * X t ω + b * X' t ω) V ∧
      IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ a * X t ω + b * X' t ω) V
        fun t ω ↦ a * J t ω + b * J' t ω := by
  let Mcomb : ℝ≥0 → Ω → ℝ := fun t ω ↦ a * M t ω + b * M' t ω
  let Acomb : ℝ≥0 → Ω → ℝ := fun t ω ↦ a * A t ω + b * A' t ω
  let Xcomb : ℝ≥0 → Ω → ℝ := fun t ω ↦ a * X t ω + b * X' t ω
  have hXcomb : IsContinuousSemimartingaleDecomposition 𝓕 P Xcomb Mcomb Acomb :=
    IsContinuousSemimartingaleDecomposition.add h𝓕
      (IsContinuousSemimartingaleDecomposition.const_mul a hX)
      (IsContinuousSemimartingaleDecomposition.const_mul b hX')
  obtain ⟨I, hI, -⟩ := exists_isStochasticIntegral h𝓕 hX.isContinuousLocalMartingale hVM
  obtain ⟨I', hI', -⟩ := exists_isStochasticIntegral h𝓕 hX'.isContinuousLocalMartingale hVM'
  have hILin : IsStochasticIntegral 𝓕 P Mcomb V (fun t ω ↦ a * I t ω + b * I' t ω) :=
    isStochasticIntegral_linear_integrator h𝓕 hI hI' a b
  have hAcomb : IsVariationIntegrand 𝓕 P Acomb V :=
    isVariationIntegrand_linear_integrator hX.continuous_variation hX.hasLocallyFiniteVariation
      hX'.continuous_variation hX'.hasLocallyFiniteVariation hVA hVA' a b
  have hSM : IsSemimartingaleIntegrand 𝓕 P Xcomb V :=
    ⟨Mcomb, Acomb, hXcomb, hILin.integrand, hAcomb⟩
  have hvv : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω, V s ω = V s ω := by
    filter_upwards with ω
    exact ae_of_all _ fun s ↦ rfl
  have hvv' : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M' A' ω, V s ω = V s ω := by
    filter_upwards with ω
    exact ae_of_all _ fun s ↦ rfl
  have hvvcomb : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P Mcomb Acomb ω, V s ω = V s ω := by
    filter_upwards with ω
    exact ae_of_all _ fun s ↦ rfl
  have hJind : Indistinguishable P J (fun t ω ↦ I t ω + finiteVariationIntegral V A t ω) :=
    (isSemimartingaleIntegral_iff_of_decomposition h𝓕 hX hI hVA hvv (Y := J)).mp hJ
  have hJind' : Indistinguishable P J' (fun t ω ↦ I' t ω + finiteVariationIntegral V A' t ω) :=
    (isSemimartingaleIntegral_iff_of_decomposition h𝓕 hX' hI' hVA' hvv' (Y := J')).mp hJ'
  have hFVlin := finiteVariationIntegral_linear_integrator hX.continuous_variation hX.hasLocallyFiniteVariation
    hX'.continuous_variation hX'.hasLocallyFiniteVariation hVA hVA' a b
  have hind : Indistinguishable P (fun t ω ↦ a * J t ω + b * J' t ω)
      (fun t ω ↦ (fun t ω ↦ a * I t ω + b * I' t ω) t ω + finiteVariationIntegral V Acomb t ω) := by
    filter_upwards [hJind, hJind', hFVlin] with ω h1 h2 h3 t
    change a * J t ω + b * J' t ω = (a * I t ω + b * I' t ω) +
      finiteVariationIntegral V (fun s ω ↦ a * A s ω + b * A' s ω) t ω
    rw [h1 t, h2 t, h3 t]
    ring
  refine ⟨hSM, ?_⟩
  exact (isSemimartingaleIntegral_iff_of_decomposition h𝓕 hXcomb hILin hAcomb hvvcomb
    (Y := fun t ω ↦ a * J t ω + b * J' t ω)).mpr hind

/-- Bilinearity of the integral, for continuous semi-martingales:
`(a U + b V) · X = a (U · X) + b (V · X)` for `U` and `V` in `L(X)`, and
`V · (a X + b X') = a (V · X) + b (V · X')` for `V` in `L(X) ∩ L(X')`. -/
theorem isSemimartingaleIntegral_linear (h𝓕 : 𝓕.IsCompleteFor P) {X X' U V I J J' : ℝ≥0 → Ω → ℝ}
    (hU : IsSemimartingaleIntegrand 𝓕 P X U) (hV : IsSemimartingaleIntegrand 𝓕 P X V)
    (hV' : IsSemimartingaleIntegrand 𝓕 P X' V) (hI : IsSemimartingaleIntegral 𝓕 P X U I)
    (hJ : IsSemimartingaleIntegral 𝓕 P X V J) (hJ' : IsSemimartingaleIntegral 𝓕 P X' V J') (a b : ℝ) :
    (IsSemimartingaleIntegrand 𝓕 P X (fun t ω ↦ a * U t ω + b * V t ω) ∧
      IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ a * U t ω + b * V t ω) fun t ω ↦ a * I t ω + b * J t ω) ∧
      IsSemimartingaleIntegrand 𝓕 P (fun t ω ↦ a * X t ω + b * X' t ω) V ∧
        IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ a * X t ω + b * X' t ω) V fun t ω ↦ a * J t ω + b * J' t ω := by
  obtain ⟨M, A, hXdec, hUM, hUA⟩ := hU
  obtain ⟨M₁, A₁, hX₁dec, hVM₁, hVA₁⟩ := hV
  obtain ⟨hMM₁, hAA₁⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hXdec hX₁dec
  have hVM : IsMartingaleIntegrand 𝓕 P M V :=
    IsMartingaleIntegrand.congr_integrator h𝓕 hX₁dec.isContinuousLocalMartingale hMM₁.symm hVM₁
  have hVA : IsVariationIntegrand 𝓕 P A V :=
    isVariationIntegrand_congr_indistinguishable hVA₁ hAA₁.symm
  obtain ⟨M₂, A₂, hX₂dec, hVM₂, hVA₂⟩ := hV'
  refine ⟨?_, ?_⟩
  · exact isSemimartingaleIntegral_linear_integrand_of_decomposition h𝓕 hXdec hUM hUA hVM hVA hI hJ a b
  · exact isSemimartingaleIntegral_linear_integrator_of_decomposition h𝓕 hXdec hX₂dec
      hVM hVA hVM₂ hVA₂ hJ hJ' a b

end Linearity

/-! ### Zero integrand, relation-only linearity and finite sums -/

section RelationLinearity

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- A progressive process that is almost surely bounded on every finite interval `[0, t]` belongs to
`L(M)` for every continuous local martingale `M`. -/
private lemma isMartingaleIntegrand_const_zero (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) :
    IsMartingaleIntegrand 𝓕 P M (fun _ _ ↦ (0 : ℝ)) :=
  isMartingaleIntegrand_of_bounded h𝓕 hM (isStronglyProgressive_const 𝓕 (0 : ℝ))
    (.of_forall fun _ t ↦ ⟨0, fun _ _ ↦ by simp⟩)

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The finite-variation integral of the zero integrand is zero. -/
private lemma finiteVariationIntegral_zero_integrand (C : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    finiteVariationIntegral (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) C t ω = 0 := by
  simp [finiteVariationIntegral, pathIntegral]

/-- The zero process is a version of the stochastic integral of the zero integrand. -/
private lemma isStochasticIntegral_zero_integrand (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) :
    IsStochasticIntegral 𝓕 P M (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) := by
  have hzero := isContinuousLocalMartingale_zero (P := P) (𝓕 := 𝓕)
  refine ⟨hM, isMartingaleIntegrand_const_zero h𝓕 hM, hzero, ?_, ?_⟩
  · filter_upwards with ω
    rfl
  · intro N C hN hC
    have h0N : IsCovariation 𝓕 P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) N
        (fun _ _ ↦ (0 : ℝ)) :=
      (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const).2.2 N hN
    have hind : Indistinguishable P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ))
        (finiteVariationIntegral (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) C) := by
      refine .of_forall fun ω t ↦ ?_
      exact (finiteVariationIntegral_zero_integrand C t ω).symm
    exact IsCovariation.congr h𝓕 h0N (Indistinguishable.refl P _) (Indistinguishable.refl P N) hind

/-- For a continuous semi-martingale `X`, the zero integrand is in `L(X)` and its integral is `0`.
-/
private lemma isSemimartingaleIntegral_zero_integrand (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingale 𝓕 P X) :
    IsSemimartingaleIntegrand 𝓕 P X (fun _ _ ↦ (0 : ℝ)) ∧
      IsSemimartingaleIntegral 𝓕 P X (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) := by
  obtain ⟨M, A, hXdec⟩ := hX
  have hM0 : IsMartingaleIntegrand 𝓕 P M (fun _ _ ↦ (0 : ℝ)) :=
    isMartingaleIntegrand_const_zero h𝓕 hXdec.isContinuousLocalMartingale
  have hA0 : IsVariationIntegrand 𝓕 P A (fun _ _ ↦ (0 : ℝ)) :=
    isVariationIntegrand_of_bounded hXdec.continuous_variation hXdec.hasLocallyFiniteVariation
      (isStronglyProgressive_const 𝓕 (0 : ℝ)) (.of_forall fun _ t ↦ ⟨0, fun _ _ ↦ by simp⟩)
  have hI0 : IsStochasticIntegral 𝓕 P M (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) :=
    isStochasticIntegral_zero_integrand h𝓕 hXdec.isContinuousLocalMartingale
  have hvv : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω,
      (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) s ω = (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) s ω := by
    filter_upwards with ω
    exact ae_of_all _ fun s ↦ rfl
  have hInt : IsSemimartingaleIntegral 𝓕 P X (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) := by
    refine (isSemimartingaleIntegral_iff_of_decomposition h𝓕 hXdec hI0 hA0 hvv
      (Y := fun _ _ ↦ (0 : ℝ))).mpr ?_
    filter_upwards with ω t
    simp [finiteVariationIntegral_zero_integrand]
  exact ⟨⟨M, A, hXdec, hM0, hA0⟩, hInt⟩

/-- The class `L(X)` is closed under linear combinations. -/
private lemma isSemimartingaleIntegrand_linear (h𝓕 : 𝓕.IsCompleteFor P)
    {X U V : ℝ≥0 → Ω → ℝ} (hU : IsSemimartingaleIntegrand 𝓕 P X U)
    (hV : IsSemimartingaleIntegrand 𝓕 P X V) (a b : ℝ) :
    IsSemimartingaleIntegrand 𝓕 P X (fun t ω ↦ a * U t ω + b * V t ω) := by
  obtain ⟨M, A, hXdec, hUM, hUA⟩ := hU
  obtain ⟨M₁, A₁, hX₁dec, hVM₁, hVA₁⟩ := hV
  obtain ⟨hMM₁, hAA₁⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hXdec hX₁dec
  have hVM : IsMartingaleIntegrand 𝓕 P M V :=
    IsMartingaleIntegrand.congr_integrator h𝓕 hX₁dec.isContinuousLocalMartingale hMM₁.symm hVM₁
  have hVA : IsVariationIntegrand 𝓕 P A V :=
    isVariationIntegrand_congr_indistinguishable hVA₁ hAA₁.symm
  obtain ⟨I, hI, -⟩ := exists_isStochasticIntegral h𝓕 hXdec.isContinuousLocalMartingale hUM
  obtain ⟨J, hJ, -⟩ := exists_isStochasticIntegral h𝓕 hXdec.isContinuousLocalMartingale hVM
  have hLinI : IsStochasticIntegral 𝓕 P M (fun t ω ↦ a * U t ω + b * V t ω)
      (fun t ω ↦ a * I t ω + b * J t ω) :=
    isStochasticIntegral_linear_integrand h𝓕 hI hJ a b
  exact ⟨M, A, hXdec, hLinI.integrand, isVariationIntegrand_linear hUA hVA a b⟩

/-- The integrator measure is unchanged when the canonical decomposition is changed to an
indistinguishable one. -/
private lemma integratorMeasure_eq_of_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P)
    {M M' A A' : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hM' : IsContinuousLocalMartingale 𝓕 P M') (hMM' : Indistinguishable P M M')
    (hAA' : Indistinguishable P A A') :
    ∀ᵐ ω ∂P, integratorMeasure 𝓕 P M A ω = integratorMeasure 𝓕 P M' A' ω := by
  have hchosen : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hM hM).1
  have hchosen' : IsCovariation 𝓕 P M' M' (covariation 𝓕 P M' M') :=
    (isCovariation_covariation h𝓕 hM' hM').1
  have hcongr : IsCovariation 𝓕 P M' M' (covariation 𝓕 P M M) :=
    IsCovariation.congr h𝓕 hchosen hMM' hMM' (.of_forall fun _ _ ↦ rfl)
  have hcov : Indistinguishable P (covariation 𝓕 P M M) (covariation 𝓕 P M' M') :=
    isCovariation_unique h𝓕 hM' hM' hcongr hchosen'
  have hpm := (pathMeasure_congr_of_indistinguishable hcov).1
  have hvar := (pathMeasure_congr_of_indistinguishable hAA').2.1
  filter_upwards [hpm, hvar] with ω h1 h2
  simp only [integratorMeasure]
  rw [h1, h2]

/-- For a continuous semi-martingale, the relation `Y = U · X` is linear in the integrand, with
hypotheses on the relations alone. -/
theorem IsSemimartingaleIntegral.linear_integrand (h𝓕 : 𝓕.IsCompleteFor P)
    {X U V I J : ℝ≥0 → Ω → ℝ} (hI : IsSemimartingaleIntegral 𝓕 P X U I)
    (hJ : IsSemimartingaleIntegral 𝓕 P X V J) (a b : ℝ) :
    IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ a * U t ω + b * V t ω)
      (fun t ω ↦ a * I t ω + b * J t ω) := by
  obtain ⟨M₁, A₁, U', hX₁, hUsm, hUeq, hI'⟩ := IsSemimartingaleIntegral.exists_integrand hI
  obtain ⟨M₂, A₂, V', hX₂, hVsm, hVeq, hJ'⟩ := IsSemimartingaleIntegral.exists_integrand hJ
  obtain ⟨MU, AU, hXU, hUM, hUA⟩ := hUsm
  obtain ⟨hMUM₁, hAUA₁⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hXU hX₁
  have hUM₁ : IsMartingaleIntegrand 𝓕 P M₁ U' :=
    IsMartingaleIntegrand.congr_integrator h𝓕 hXU.isContinuousLocalMartingale hMUM₁ hUM
  have hUA₁ : IsVariationIntegrand 𝓕 P A₁ U' :=
    isVariationIntegrand_congr_indistinguishable hUA hAUA₁
  obtain ⟨MV, AV, hXV, hVM, hVA⟩ := hVsm
  obtain ⟨hMVM₁, hAVA₁⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hXV hX₁
  have hVM₁ : IsMartingaleIntegrand 𝓕 P M₁ V' :=
    IsMartingaleIntegrand.congr_integrator h𝓕 hXV.isContinuousLocalMartingale hMVM₁ hVM
  have hVA₁ : IsVariationIntegrand 𝓕 P A₁ V' :=
    isVariationIntegrand_congr_indistinguishable hVA hAVA₁
  obtain ⟨hM₁₂, hA₁₂⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hX₁ hX₂
  have hμ : ∀ᵐ ω ∂P, integratorMeasure 𝓕 P M₁ A₁ ω = integratorMeasure 𝓕 P M₂ A₂ ω :=
    integratorMeasure_eq_of_indistinguishable h𝓕 hX₁.isContinuousLocalMartingale
      hX₂.isContinuousLocalMartingale hM₁₂ hA₁₂
  have hVeq₁ : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M₁ A₁ ω, V s ω = V' s ω := by
    filter_upwards [hVeq, hμ] with ω h1 h2
    simpa [h2] using h1
  have hab : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M₁ A₁ ω,
      (fun t ω ↦ a * U' t ω + b * V' t ω) s ω =
        (fun t ω ↦ a * U t ω + b * V t ω) s ω := by
    filter_upwards [hUeq, hVeq₁] with ω h1 h2
    filter_upwards [h1, h2] with s hs1 hs2
    rw [← hs1, ← hs2]
  have hlin := isSemimartingaleIntegral_linear_integrand_of_decomposition h𝓕 hX₁
    hUM₁ hUA₁ hVM₁ hVA₁ hI' hJ' a b
  exact IsSemimartingaleIntegral.congr_ae h𝓕 hX₁ hlin.2 hab

/-- For a continuous semi-martingale, the integral is linear in the integrand over finite sums, with
hypotheses on the relations alone. -/
theorem IsSemimartingaleIntegral.finset_sum (h𝓕 : 𝓕.IsCompleteFor P) {ι : Type*}
    (S : Finset ι) {X : ℝ≥0 → Ω → ℝ} {U : ι → ℝ≥0 → Ω → ℝ} {I : ι → ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X)
    (hI : ∀ i ∈ S, IsSemimartingaleIntegral 𝓕 P X (U i) (I i)) :
    IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ ∑ i ∈ S, U i t ω)
      (fun t ω ↦ ∑ i ∈ S, I i t ω) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have hz := (isSemimartingaleIntegral_zero_integrand h𝓕 hX).2
      have hsumU : (fun t ω ↦ ∑ i ∈ (∅ : Finset ι), U i t ω) =
          (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) := by
        funext t ω
        simp
      have hsumI : (fun t ω ↦ ∑ i ∈ (∅ : Finset ι), I i t ω) =
          (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) := by
        funext t ω
        simp
      rw [hsumU, hsumI]
      exact hz
  | @insert a s ha ih =>
      have hIs : ∀ i ∈ s, IsSemimartingaleIntegral 𝓕 P X (U i) (I i) :=
        fun i hi ↦ hI i (Finset.mem_insert_of_mem hi)
      have hsumI := ih hIs
      have hIa := hI a (Finset.mem_insert_self a s)
      have hcomb := IsSemimartingaleIntegral.linear_integrand h𝓕 hIa hsumI 1 1
      have hsumA : (fun t ω ↦ ∑ i ∈ insert a s, U i t ω) =
          fun t ω ↦ (1 : ℝ) * U a t ω + 1 * (∑ i ∈ s, U i t ω) := by
        funext t ω
        rw [Finset.sum_insert ha]
        ring_nf
      have hsumB : (fun t ω ↦ ∑ i ∈ insert a s, I i t ω) =
          fun t ω ↦ (1 : ℝ) * I a t ω + 1 * (∑ i ∈ s, I i t ω) := by
        funext t ω
        rw [Finset.sum_insert ha]
        ring_nf
      rw [hsumA, hsumB]
      exact hcomb

/-- For a continuous semi-martingale, finite linear combinations of integrands in `L(X)` are in
`L(X)` and their integrals are the corresponding finite combinations. -/
theorem isSemimartingaleIntegral_finset_sum (h𝓕 : 𝓕.IsCompleteFor P) {ι : Type*}
    (S : Finset ι) {X : ℝ≥0 → Ω → ℝ} {U : ι → ℝ≥0 → Ω → ℝ} {I : ι → ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X)
    (hU : ∀ i ∈ S, IsSemimartingaleIntegrand 𝓕 P X (U i))
    (hI : ∀ i ∈ S, IsSemimartingaleIntegral 𝓕 P X (U i) (I i)) :
    IsSemimartingaleIntegrand 𝓕 P X (fun t ω ↦ ∑ i ∈ S, U i t ω) ∧
      IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ ∑ i ∈ S, U i t ω)
        (fun t ω ↦ ∑ i ∈ S, I i t ω) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have hz := isSemimartingaleIntegral_zero_integrand h𝓕 hX
      have hsumU : (fun t ω ↦ ∑ i ∈ (∅ : Finset ι), U i t ω) =
          (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) := by
        funext t ω
        simp
      have hsumI : (fun t ω ↦ ∑ i ∈ (∅ : Finset ι), I i t ω) =
          (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) := by
        funext t ω
        simp
      rw [hsumU, hsumI]
      exact hz
  | @insert a s ha ih =>
      have hUs : ∀ i ∈ s, IsSemimartingaleIntegrand 𝓕 P X (U i) :=
        fun i hi ↦ hU i (Finset.mem_insert_of_mem hi)
      have hIs : ∀ i ∈ s, IsSemimartingaleIntegral 𝓕 P X (U i) (I i) :=
        fun i hi ↦ hI i (Finset.mem_insert_of_mem hi)
      obtain ⟨hUsm, hIsum⟩ := ih hUs hIs
      have hUa := hU a (Finset.mem_insert_self a s)
      have hIa := hI a (Finset.mem_insert_self a s)
      have hSMcomb := isSemimartingaleIntegrand_linear h𝓕 hUa hUsm 1 1
      have hIntcomb := IsSemimartingaleIntegral.linear_integrand h𝓕 hIa hIsum 1 1
      have hsumA : (fun t ω ↦ ∑ i ∈ insert a s, U i t ω) =
          fun t ω ↦ (1 : ℝ) * U a t ω + 1 * (∑ i ∈ s, U i t ω) := by
        funext t ω
        rw [Finset.sum_insert ha]
        ring_nf
      have hsumB : (fun t ω ↦ ∑ i ∈ insert a s, I i t ω) =
          fun t ω ↦ (1 : ℝ) * I a t ω + 1 * (∑ i ∈ s, I i t ω) := by
        funext t ω
        rw [Finset.sum_insert ha]
        ring_nf
      rw [hsumA, hsumB]
      exact ⟨hSMcomb, hIntcomb⟩

/-- For two continuous semi-martingales with a common adapted integrand whose paths are almost
surely continuous, the relation `V · X = Y` is linear in the integrator, with hypotheses on the
relations alone. -/
theorem IsSemimartingaleIntegral.linear_integrator (h𝓕 : 𝓕.IsCompleteFor P)
    {X X' V J J' : ℝ≥0 → Ω → ℝ} (hV : Adapted 𝓕 V)
    (hVc : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω)
    (hJ : IsSemimartingaleIntegral 𝓕 P X V J)
    (hJ' : IsSemimartingaleIntegral 𝓕 P X' V J') (a b : ℝ) :
    IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ a * X t ω + b * X' t ω) V
      (fun t ω ↦ a * J t ω + b * J' t ω) := by
  obtain ⟨V', hV'ad, hV'c, hVV'⟩ :=
    exists_continuous_indistinguishable h𝓕 hV.stronglyAdapted hVc
  have hV'prog : IsStronglyProgressive 𝓕 V' :=
    hV'ad.isStronglyProgressive_of_continuous hV'c
  obtain ⟨hXsm, -⟩ := IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hJ
  obtain ⟨hX'sm, -⟩ := IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hJ'
  have hSMX : IsSemimartingaleIntegrand 𝓕 P X V' :=
    isSemimartingaleIntegrand_of_bounded h𝓕 hXsm hV'prog
      (.of_forall fun ω t ↦ exists_abs_le_of_continuous (hV'c ω) t)
  have hSMX' : IsSemimartingaleIntegrand 𝓕 P X' V' :=
    isSemimartingaleIntegrand_of_bounded h𝓕 hX'sm hV'prog
      (.of_forall fun ω t ↦ exists_abs_le_of_continuous (hV'c ω) t)
  obtain ⟨M, A, hXdec⟩ := hXsm
  obtain ⟨M', A', hX'dec⟩ := hX'sm
  have hVeq : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω, V s ω = V' s ω := by
    filter_upwards [hVV'] with ω hω
    exact ae_of_all _ fun s ↦ hω s
  have hVeq' : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M' A' ω, V s ω = V' s ω := by
    filter_upwards [hVV'] with ω hω
    exact ae_of_all _ fun s ↦ hω s
  have hJv' : IsSemimartingaleIntegral 𝓕 P X V' J :=
    IsSemimartingaleIntegral.congr_ae h𝓕 hXdec hJ hVeq
  have hJv'' : IsSemimartingaleIntegral 𝓕 P X' V' J' :=
    IsSemimartingaleIntegral.congr_ae h𝓕 hX'dec hJ' hVeq'
  have hlin := isSemimartingaleIntegral_linear h𝓕 hSMX hSMX hSMX' hJv' hJv' hJv'' a b
  obtain ⟨MX, AX, hXcomb, -, -⟩ := hlin.2.1
  have hback : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P MX AX ω, V' s ω = V s ω := by
    filter_upwards [hVV'] with ω hω
    exact ae_of_all _ fun s ↦ (hω s).symm
  exact IsSemimartingaleIntegral.congr_ae h𝓕 hXcomb hlin.2.2 hback

/-- For a progressive process `V`, the zero process is a continuous semi-martingale, and `V`
belongs to `L(0)` with integral `0`. -/
private lemma isSemimartingaleIntegral_zero_integrator (h𝓕 : 𝓕.IsCompleteFor P)
    {V : ℝ≥0 → Ω → ℝ} (hV : IsStronglyProgressive 𝓕 V) :
    IsSemimartingaleIntegral 𝓕 P (fun _ _ ↦ (0 : ℝ)) V (fun _ _ ↦ (0 : ℝ)) := by
  have hzero := isContinuousLocalMartingale_zero (P := P) (𝓕 := 𝓕)
  have hdec : IsContinuousSemimartingaleDecomposition 𝓕 P
      (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) :=
    { adapted := adapted_const 𝓕 (0 : ℝ)
      isContinuousLocalMartingale := hzero
      adapted_variation := adapted_const 𝓕 (0 : ℝ)
      continuous_variation := .of_forall fun _ ↦ continuous_const
      zero_variation := .of_forall fun _ ↦ rfl
      hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero (P := P)
      indistinguishable := .of_forall fun _ _ ↦ by simp }
  have hI0 : IsStochasticIntegral 𝓕 P (fun _ _ ↦ (0 : ℝ)) V (fun _ _ ↦ (0 : ℝ)) :=
    isStochasticIntegral_zero_integrator h𝓕 hV
  have hV0 : IsVariationIntegrand 𝓕 P (fun _ _ ↦ (0 : ℝ)) V :=
    isVariationIntegrand_zero_of_stronglyProgressive hV
  have hvv : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) ω,
      V s ω = V s ω := by
    filter_upwards with ω
    exact ae_of_all _ fun s ↦ rfl
  refine (isSemimartingaleIntegral_iff_of_decomposition h𝓕 hdec hI0 hV0 hvv
    (Y := fun _ _ ↦ (0 : ℝ))).mpr ?_
  filter_upwards with ω t
  simp [finiteVariationIntegral_zero_right]

/-- For a common integrand `V` adapted with almost surely continuous paths, the relation
`J = V · X` is linear in the integrator over finite sums. -/
theorem isSemimartingaleIntegral_finset_sum_integrator (h𝓕 : 𝓕.IsCompleteFor P) {ι : Type*}
    (S : Finset ι) {X : ι → ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω → ℝ} {J : ι → ℝ≥0 → Ω → ℝ}
    (hV : Adapted 𝓕 V) (hVc : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω)
    (hJ : ∀ i ∈ S, IsSemimartingaleIntegral 𝓕 P (X i) V (J i)) :
    IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ ∑ i ∈ S, X i t ω) V
      (fun t ω ↦ ∑ i ∈ S, J i t ω) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      obtain ⟨V', hV'ad, hV'c, hVV'⟩ :=
        exists_continuous_indistinguishable h𝓕 hV.stronglyAdapted hVc
      have hV'prog : IsStronglyProgressive 𝓕 V' :=
        hV'ad.isStronglyProgressive_of_continuous hV'c
      have h0 : IsSemimartingaleIntegral 𝓕 P (fun _ _ ↦ (0 : ℝ)) V' (fun _ _ ↦ (0 : ℝ)) :=
        isSemimartingaleIntegral_zero_integrator h𝓕 hV'prog
      -- Move from `V'` back to `V`, using the decomposition `0 = 0 + 0`.
      have hzero := isContinuousLocalMartingale_zero (P := P) (𝓕 := 𝓕)
      have hdec : IsContinuousSemimartingaleDecomposition 𝓕 P
          (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) :=
        { adapted := adapted_const 𝓕 (0 : ℝ)
          isContinuousLocalMartingale := hzero
          adapted_variation := adapted_const 𝓕 (0 : ℝ)
          continuous_variation := .of_forall fun _ ↦ continuous_const
          zero_variation := .of_forall fun _ ↦ rfl
          hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero (P := P)
          indistinguishable := .of_forall fun _ _ ↦ by simp }
      have hback : ∀ᵐ ω ∂P,
          ∀ᵐ s ∂integratorMeasure 𝓕 P (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) ω,
            V' s ω = V s ω := by
        filter_upwards [hVV'] with ω hω
        exact ae_of_all _ fun s ↦ (hω s).symm
      have hVint : IsSemimartingaleIntegral 𝓕 P (fun _ _ ↦ (0 : ℝ)) V (fun _ _ ↦ (0 : ℝ)) :=
        IsSemimartingaleIntegral.congr_ae h𝓕 hdec h0 hback
      have hsumX : (fun t ω ↦ ∑ i ∈ (∅ : Finset ι), X i t ω) =
          (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) := by
        funext t ω; simp
      have hsumJ : (fun t ω ↦ ∑ i ∈ (∅ : Finset ι), J i t ω) =
          (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) := by
        funext t ω; simp
      rw [hsumX, hsumJ]
      exact hVint
  | @insert a s ha ih =>
      have hJs : ∀ i ∈ s, IsSemimartingaleIntegral 𝓕 P (X i) V (J i) :=
        fun i hi ↦ hJ i (Finset.mem_insert_of_mem hi)
      have hsumJ := ih hJs
      have hJa := hJ a (Finset.mem_insert_self a s)
      have hcomb := IsSemimartingaleIntegral.linear_integrator h𝓕 hV hVc hJa hsumJ 1 1
      have hsumA : (fun t ω ↦ ∑ i ∈ insert a s, X i t ω) =
          fun t ω ↦ (1 : ℝ) * X a t ω + 1 * (∑ i ∈ s, X i t ω) := by
        funext t ω
        rw [Finset.sum_insert ha]
        ring_nf
      have hsumB : (fun t ω ↦ ∑ i ∈ insert a s, J i t ω) =
          fun t ω ↦ (1 : ℝ) * J a t ω + 1 * (∑ i ∈ s, J i t ω) := by
        funext t ω
        rw [Finset.sum_insert ha]
        ring_nf
      rw [hsumA, hsumB]
      exact hcomb

end RelationLinearity

end Kallenberg.Internal.StochasticCalculus
