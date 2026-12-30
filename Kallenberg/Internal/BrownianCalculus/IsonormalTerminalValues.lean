/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.BrownianCalculus.FiniteLinearCombination
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.ComplexExponentialMartingale
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Independence.Process.Basic

/-! # Auxiliary results: isonormal terminal values; the conditional Gaussian lemma

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.TimeChange`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

section Terminal

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The bracket of a continuous local martingale is almost surely bounded by its limit at infinity.
-/
theorem ae_forall_le_of_tendsto_covariation (h𝓕 : 𝓕.IsCompleteFor P) {N Q : ℝ≥0 → Ω → ℝ} {q : Ω → ℝ}
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hQ : IsCovariation 𝓕 P N N Q)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ Q t ω) atTop (𝓝 (q ω))) : ∀ᵐ ω ∂P, ∀ t, Q t ω ≤ q ω := by
  filter_upwards [(covariation_properties h𝓕 hN hN hN).2.2.2.1, (isCovariation_covariation h𝓕 hN hN).2 Q hQ, hlim]
    with ω hmono heq hl t
  have hm : Monotone fun t ↦ Q t ω := by
    intro s t hst
    simpa only [heq s, heq t] using hmono hst
  exact hm.ge_of_tendsto hl t

/-- Project helper for the proof of [kallenberg2021], Lemma 19.2: a continuous local martingale
whose bracket has a finite limit has a measurable terminal variable. -/
theorem exists_measurable_tendsto_of_tendsto_covariation (h𝓕 : 𝓕.IsCompleteFor P) {N Q : ℝ≥0 → Ω → ℝ} {q : Ω → ℝ}
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hQ : IsCovariation 𝓕 P N N Q)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ Q t ω) atTop (𝓝 (q ω))) :
    ∃ ξ : Ω → ℝ, Measurable ξ ∧ ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ξ ω)) := by
  have hex : ∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto (fun t : ℝ≥0 ↦ N t ω) atTop (𝓝 l) := by
    filter_upwards [ae_tendsto_of_terminalValue_lt_top h𝓕 hN hQ, ae_forall_le_of_tendsto_covariation h𝓕 hN hQ hlim]
      with ω h1 h2
    exact h1 (lt_of_le_of_lt (iSup_le fun t ↦ ENNReal.ofReal_le_ofReal (h2 t)) ENNReal.ofReal_lt_top)
  obtain ⟨ξ, hξ, hξl⟩ := measurable_limit_of_tendsto_metrizable_ae (μ := P) (L := atTop)
    (f := fun (n : ℕ) ω ↦ N n ω) (fun n ↦ ((hN.stronglyAdapted n).mono (𝓕.le _)).measurable.aemeasurable)
    (hex.mono fun ω ⟨l, hl⟩ ↦ ⟨l, hl.comp tendsto_natCast_atTop_atTop⟩)
  refine ⟨ξ, hξ, ?_⟩
  filter_upwards [hex, hξl] with ω ⟨l, hl⟩ h2
  rwa [tendsto_nhds_unique h2 (hl.comp tendsto_natCast_atTop_atTop)]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A real continuous linear form of a complex local martingale is a local martingale. -/
theorem isLocalMartingale_clm {Z : ℝ≥0 → Ω → ℂ} (hZ : IsLocalMartingale 𝓕 P Z) (θ : ℂ →L[ℝ] ℝ) :
    IsLocalMartingale 𝓕 P fun t ω ↦ θ (Z t ω) := by
  obtain ⟨τ, hτ, hm⟩ := hZ.exists_localizing
  refine ⟨fun t ↦ θ.continuous.comp_stronglyMeasurable (hZ.stronglyAdapted t), τ, hτ, fun n ↦ ?_⟩
  have e : (fun t ω ↦ stoppedProcess (fun t ω ↦ θ (Z t ω)) (τ n) t ω - θ (Z 0 ω)) =
      fun t ω ↦ θ (stoppedProcess Z (τ n) t ω - Z 0 ω) := by
    funext t ω
    rw [map_sub]
    rfl
  rw [e]
  refine ⟨fun t ↦ θ.continuous.comp_stronglyMeasurable ((hm n).stronglyAdapted t), fun s t hst ↦ ?_⟩
  have h1 := θ.comp_condExp_comm (m := 𝓕 s) ((hm n).integrable t)
  filter_upwards [h1, (hm n).condExp_ae_eq hst] with ω h1 h2
  exact h1.symm.trans (congrArg θ h2)

/-- The integrals of `exp (i ξ)` on the events of `𝓕 0`, for a real linear form. The process
`exp (-q / 2) θ (exp (i N + Q / 2))` is a local martingale bounded by `1`, hence a martingale. -/
theorem setIntegral_clm_exp_terminal (h𝓕 : 𝓕.IsCompleteFor P) {N Q : ℝ≥0 → Ω → ℝ} {q ξ : Ω → ℝ}
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0) (hQ : IsCovariation 𝓕 P N N Q)
    (hq : Measurable[𝓕 0] q) (hlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ Q t ω) atTop (𝓝 (q ω)))
    (hξ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ξ ω))) (θ : ℂ →L[ℝ] ℝ) (hθ : ∀ z, |θ z| ≤ ‖z‖)
    {A : Set Ω} (hA : MeasurableSet[𝓕 0] A) :
    ∫ ω in A, θ (Complex.exp (Complex.I * ξ ω)) ∂P = ∫ ω in A, θ (Complex.exp (-(q ω / 2 : ℝ))) ∂P := by
  have hle := ae_forall_le_of_tendsto_covariation h𝓕 hN hQ hlim
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (-(q ω / 2)) * θ (complexExponential N Q t ω)
  have hYl : IsLocalMartingale 𝓕 P Y :=
    Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.mul_initial
      (isLocalMartingale_clm (isContinuousLocalMartingale_complexExponential h𝓕 hN hN0 hQ).1.toIsLocalMartingale θ)
      (Real.measurable_exp.comp (hq.div_const 2).neg)
  have hYeq (t : ℝ≥0) (ω : Ω) : Y t ω =
      θ (Complex.exp (Complex.I * N t ω + ((Q t ω - q ω) / 2 : ℝ))) := by
    show Real.exp (-(q ω / 2)) * θ (complexExponential N Q t ω) = _
    rw [← smul_eq_mul, ← map_smul, Complex.real_smul, Complex.ofReal_exp, complexExponential, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hYb : ∀ᵐ ω ∂P, ∀ t, |Y t ω| ≤ 1 := by
    filter_upwards [hle] with ω hω t
    rw [hYeq]
    refine (hθ _).trans ?_
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have h3 := hω t
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    linarith
  have hYm : Martingale Y 𝓕 P := martingale_of_isLocalMartingale_of_bounded hYl hYb
  have h1 (n : ℕ) : ∫ ω in A, Y n ω ∂P = ∫ ω in A, Y 0 ω ∂P := (hYm.setIntegral_eq (zero_le) hA).symm
  have h2 : Tendsto (fun n : ℕ ↦ ∫ ω in A, Y n ω ∂P) atTop (𝓝 (∫ ω in A, θ (Complex.exp (Complex.I * ξ ω)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ (hYm.integrable n).aestronglyMeasurable.restrict) (integrable_const _)
      (fun n ↦ ae_restrict_of_ae (hYb.mono fun ω h ↦ h n)) (ae_restrict_of_ae ?_)
    filter_upwards [hlim, hξ] with ω h3 h4
    simp only [hYeq]
    have h5 : Tendsto (fun t : ℝ≥0 ↦ θ (Complex.exp (Complex.I * N t ω + ((Q t ω - q ω) / 2 : ℝ)))) atTop
        (𝓝 (θ (Complex.exp (Complex.I * ξ ω + ((q ω - q ω) / 2 : ℝ))))) := by
      refine (θ.continuous.tendsto _).comp ((Complex.continuous_exp.tendsto _).comp ?_)
      exact (((Complex.continuous_ofReal.tendsto _).comp h4).const_mul _).add
        ((Complex.continuous_ofReal.tendsto _).comp ((h3.sub_const _).div_const 2))
    have h6 := h5.comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h6
  simp only [h1] at h2
  rw [tendsto_nhds_unique h2 tendsto_const_nhds]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hN0, hQ.zero] with ω h3 h4
  rw [hYeq, h3, h4]
  congr 2
  push_cast
  ring

/-- [kallenberg2021], Lemma 19.2; general terminal conditional-characteristic-function identity: if
`N` is a real continuous local martingale, `0` at time `0`, whose bracket tends to a real
`𝓕 0`-measurable variable `q`, then its terminal variable `ξ` satisfies
`E (exp (i ξ) | 𝓕 0) = exp (-q / 2)`. No integrability of `exp (q / 2)` is needed. -/
theorem condExp_exp_terminal (h𝓕 : 𝓕.IsCompleteFor P) {N Q : ℝ≥0 → Ω → ℝ} {q ξ : Ω → ℝ}
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0) (hQ : IsCovariation 𝓕 P N N Q)
    (hq : Measurable[𝓕 0] q) (hlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ Q t ω) atTop (𝓝 (q ω)))
    (hξ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ξ ω))) :
    P[fun ω ↦ Complex.exp (Complex.I * ξ ω) | 𝓕 0] =ᵐ[P] fun ω ↦ Complex.exp (-(q ω / 2 : ℝ)) := by
  have hξm : AEStronglyMeasurable ξ P :=
    aestronglyMeasurable_of_tendsto_ae atTop (f := fun (n : ℕ) ω ↦ N n ω)
      (fun n ↦ ((hN.stronglyAdapted n).mono (𝓕.le _)).aestronglyMeasurable)
      (hξ.mono fun ω h ↦ h.comp tendsto_natCast_atTop_atTop)
  have hint : Integrable (fun ω ↦ Complex.exp (Complex.I * ξ ω)) P := by
    refine Integrable.of_bound ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * x)).comp_aestronglyMeasurable
      hξm) 1 (.of_forall fun ω ↦ ?_)
    rw [Complex.norm_exp_I_mul_ofReal]
  have hgm : StronglyMeasurable[𝓕 0] fun ω ↦ Complex.exp (-(q ω / 2 : ℝ)) :=
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-(x / 2 : ℝ))).comp_stronglyMeasurable hq.stronglyMeasurable
  have hgi : Integrable (fun ω ↦ Complex.exp (-(q ω / 2 : ℝ))) P := by
    refine Integrable.of_bound (hgm.mono (𝓕.le 0)).aestronglyMeasurable 1 ?_
    filter_upwards [ae_forall_le_of_tendsto_covariation h𝓕 hN hQ hlim, hQ.zero] with ω h1 h2
    have h3 := h1 0
    rw [h2] at h3
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re, Complex.ofReal_re]
    linarith
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le 0) hint (fun s _ _ ↦ hgi.integrableOn) (fun A hA _ ↦ ?_)
    hgm.aestronglyMeasurable).symm
  have key (θ : ℂ →L[ℝ] ℝ) (hθ : ∀ z, |θ z| ≤ ‖z‖) :
      θ (∫ ω in A, Complex.exp (-(q ω / 2 : ℝ)) ∂P) = θ (∫ ω in A, Complex.exp (Complex.I * ξ ω) ∂P) := by
    rw [← θ.integral_comp_comm hgi.integrableOn, ← θ.integral_comp_comm hint.integrableOn]
    exact (setIntegral_clm_exp_terminal h𝓕 hN hN0 hQ hq hlim hξ θ hθ hA).symm
  exact Complex.ext (key Complex.reCLM Complex.abs_re_le_norm) (key Complex.imCLM Complex.abs_im_le_norm)

/-- [kallenberg2021], Lemma 19.2; conditional identity with an integrable measurable factor: in the
situation of `condExp_exp_terminal`, `E (Z exp (i ξ) | 𝓕 0) = Z exp (-q / 2)` for every integrable
`𝓕 0`-measurable complex variable `Z`. -/
theorem condExp_mul_exp_terminal (h𝓕 : 𝓕.IsCompleteFor P) {N Q : ℝ≥0 → Ω → ℝ} {q ξ : Ω → ℝ}
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0) (hQ : IsCovariation 𝓕 P N N Q)
    (hq : Measurable[𝓕 0] q) (hlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ Q t ω) atTop (𝓝 (q ω)))
    (hξ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ξ ω))) {Z : Ω → ℂ} (hZ : StronglyMeasurable[𝓕 0] Z)
    (hZi : Integrable Z P) :
    P[fun ω ↦ Z ω * Complex.exp (Complex.I * ξ ω) | 𝓕 0] =ᵐ[P] fun ω ↦ Z ω * Complex.exp (-(q ω / 2 : ℝ)) := by
  have hξm : AEStronglyMeasurable ξ P :=
    aestronglyMeasurable_of_tendsto_ae atTop (f := fun (n : ℕ) ω ↦ N n ω)
      (fun n ↦ ((hN.stronglyAdapted n).mono (𝓕.le _)).aestronglyMeasurable)
      (hξ.mono fun ω h ↦ h.comp tendsto_natCast_atTop_atTop)
  have hem : AEStronglyMeasurable (fun ω ↦ Complex.exp (Complex.I * ξ ω)) P :=
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * x)).comp_aestronglyMeasurable hξm
  have hb : ∀ᵐ ω ∂P, ‖Complex.exp (Complex.I * ξ ω)‖ ≤ 1 := .of_forall fun ω ↦ by
    rw [Complex.norm_exp_I_mul_ofReal]
  have h1 := condExp_bilin_of_aestronglyMeasurable_left (m := 𝓕 0) (μ := P) (ContinuousLinearMap.mul ℝ ℂ)
    hZ.aestronglyMeasurable (g := fun ω ↦ Complex.exp (Complex.I * ξ ω))
    (by simpa using hZi.mul_bdd hem hb) (Integrable.of_bound hem 1 hb)
  filter_upwards [h1, condExp_exp_terminal h𝓕 hN hN0 hQ hq hlim hξ] with ω h2 h3
  simpa [h3] using h2

/-- [kallenberg2021], Lemma 19.2; normalized conditional exponential identity: in the situation of
`condExp_exp_terminal`, `E (exp (i ξ + q / 2) | 𝓕 0) = 1`, if `exp (q / 2)` is integrable. Without
this condition, use `condExp_exp_terminal` or `condExp_indicator_exp_terminal`. -/
theorem condExp_exp_terminal_eq_one (h𝓕 : 𝓕.IsCompleteFor P) {N Q : ℝ≥0 → Ω → ℝ} {q ξ : Ω → ℝ}
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0) (hQ : IsCovariation 𝓕 P N N Q)
    (hq : Measurable[𝓕 0] q) (hlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ Q t ω) atTop (𝓝 (q ω)))
    (hξ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ξ ω)))
    (hint : Integrable (fun ω ↦ Real.exp (q ω / 2)) P) :
    P[fun ω ↦ Complex.exp (Complex.I * ξ ω + q ω / 2) | 𝓕 0] =ᵐ[P] fun _ ↦ 1 := by
  have h := condExp_mul_exp_terminal h𝓕 hN hN0 hQ hq hlim hξ (Z := fun ω ↦ ((Real.exp (q ω / 2) : ℝ) : ℂ))
    ((by fun_prop : Continuous fun x : ℝ ↦ ((Real.exp (x / 2) : ℝ) : ℂ)).comp_stronglyMeasurable hq.stronglyMeasurable)
    hint.ofReal
  have e : (fun ω ↦ Complex.exp (Complex.I * ξ ω + q ω / 2)) =
      fun ω ↦ ((Real.exp (q ω / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ξ ω) := by
    funext ω
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e]
  filter_upwards [h] with ω hω
  rw [hω, Complex.ofReal_exp, ← Complex.exp_add]
  simp

/-- [kallenberg2021], Lemma 19.2; normalized conditional exponential identity on an event: in the
situation of `condExp_exp_terminal`, let `G` be in `𝓕 0`, with `q ≤ L` on `G`. Then
`E (1_G exp (i ξ + q / 2) | 𝓕 0) = 1_G`. -/
theorem condExp_indicator_exp_terminal (h𝓕 : 𝓕.IsCompleteFor P) {N Q : ℝ≥0 → Ω → ℝ} {q ξ : Ω → ℝ}
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0) (hQ : IsCovariation 𝓕 P N N Q)
    (hq : Measurable[𝓕 0] q) (hlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ Q t ω) atTop (𝓝 (q ω)))
    (hξ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ξ ω))) {G : Set Ω} (hG : MeasurableSet[𝓕 0] G) {L : ℝ}
    (hL : ∀ ω ∈ G, q ω ≤ L) :
    P[G.indicator fun ω ↦ Complex.exp (Complex.I * ξ ω + q ω / 2) | 𝓕 0] =ᵐ[P] G.indicator fun _ ↦ 1 := by
  have hZ : StronglyMeasurable[𝓕 0] (G.indicator fun ω ↦ ((Real.exp (q ω / 2) : ℝ) : ℂ)) :=
    ((by fun_prop : Continuous fun x : ℝ ↦ ((Real.exp (x / 2) : ℝ) : ℂ)).comp_stronglyMeasurable
      hq.stronglyMeasurable).indicator hG
  have hZi : Integrable (G.indicator fun ω ↦ ((Real.exp (q ω / 2) : ℝ) : ℂ)) P := by
    refine Integrable.of_bound (hZ.mono (𝓕.le 0)).aestronglyMeasurable (Real.exp (L / 2)) (.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ G
    · rw [Set.indicator_of_mem hω, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_exp.2 (by linarith [hL ω hω])
    · rw [Set.indicator_of_notMem hω, norm_zero]
      positivity
  have h := condExp_mul_exp_terminal h𝓕 hN hN0 hQ hq hlim hξ hZ hZi
  have e : (G.indicator fun ω ↦ Complex.exp (Complex.I * ξ ω + q ω / 2)) =
      fun ω ↦ (G.indicator fun ω ↦ ((Real.exp (q ω / 2) : ℝ) : ℂ)) ω * Complex.exp (Complex.I * ξ ω) := by
    funext ω
    by_cases hω : ω ∈ G
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul]
  rw [e]
  filter_upwards [h] with ω hω
  rw [hω]
  by_cases hG' : ω ∈ G
  · rw [Set.indicator_of_mem hG', Set.indicator_of_mem hG', Complex.ofReal_exp, ← Complex.exp_add]
    simp
  · rw [Set.indicator_of_notMem hG', Set.indicator_of_notMem hG', zero_mul]

/-- A finite linear combination of continuous local martingales is one, and its covariation with `N`
is the combination of the covariations. -/
theorem isCovariation_finsetSum_left (h𝓕 : 𝓕.IsCompleteFor P) {T : Type*} {M : T → ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℝ}
    {V : T → ℝ≥0 → Ω → ℝ} (hM : ∀ t, IsContinuousLocalMartingale 𝓕 P (M t)) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hV : ∀ t, IsCovariation 𝓕 P (M t) N (V t)) (J : Finset T) (c : T → ℝ) :
    IsContinuousLocalMartingale 𝓕 P (fun u ω ↦ ∑ t ∈ J, c t * M t u ω) ∧
      IsCovariation 𝓕 P (fun u ω ↦ ∑ t ∈ J, c t * M t u ω) N fun u ω ↦ ∑ t ∈ J, c t * V t u ω := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    have h := isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const
    simpa using And.intro h.1 (h.2.2 N hN)
  | insert a J ha ih =>
    have h1 := isCovariation_linear h𝓕 (hM a) ih.1 hN (hV a) ih.2 (c a) 1
    have h2 := Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.add h𝓕
      (Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.const_mul (hM a) (c a)) ih.1
    simp only [Finset.sum_insert ha]
    simp only [one_mul] at h1
    exact ⟨h2, h1⟩

/-- A finite linear combination of continuous local martingales is one. -/
theorem isContinuousLocalMartingale_finsetSum (h𝓕 : 𝓕.IsCompleteFor P) {T : Type*} {M : T → ℝ≥0 → Ω → ℝ}
    (hM : ∀ t, IsContinuousLocalMartingale 𝓕 P (M t)) (J : Finset T) (c : T → ℝ) :
    IsContinuousLocalMartingale 𝓕 P (fun u ω ↦ ∑ t ∈ J, c t * M t u ω) := by
  have h := isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const
  exact (isCovariation_finsetSum_left h𝓕 hM h.1 (fun t ↦ isCovariation_comm.1 (h.2.2 (M t) (hM t))) J c).1

/-- The bracket of a finite linear combination of continuous local martingales is the double sum of
the covariations. -/
theorem isCovariation_finsetSum_self (h𝓕 : 𝓕.IsCompleteFor P) {T : Type*} {M : T → ℝ≥0 → Ω → ℝ}
    {C : T → T → ℝ≥0 → Ω → ℝ} (hM : ∀ t, IsContinuousLocalMartingale 𝓕 P (M t))
    (hC : ∀ s t, IsCovariation 𝓕 P (M s) (M t) (C s t)) (J : Finset T) (c : T → ℝ) :
    IsCovariation 𝓕 P (fun u ω ↦ ∑ t ∈ J, c t * M t u ω) (fun u ω ↦ ∑ t ∈ J, c t * M t u ω)
      fun u ω ↦ ∑ s ∈ J, ∑ t ∈ J, c s * c t * C s t u ω := by
  have h1 (s : T) := (isCovariation_finsetSum_left h𝓕 hM (hM s) (fun t ↦ isCovariation_comm.1 (hC s t)) J c).2
  have hS := isContinuousLocalMartingale_finsetSum h𝓕 hM J c
  have h2 := (isCovariation_finsetSum_left h𝓕 hM hS (fun s ↦ isCovariation_comm.1 (h1 s)) J c).2
  simpa only [Finset.mul_sum, mul_assoc] using h2

/-- [kallenberg2021], Lemma 19.2; conditional Gaussian conclusion for given terminal variables: let
`M t`, `t ∈ T`, be continuous local martingales, `0` at time `0`, whose covariations tend to
`𝓕 0`-measurable variables `ρ s t`. If `M t` tends to `X t` almost surely for each `t`, then `X` is
conditionally centered Gaussian given `𝓕 0`, with covariance `ρ`. -/
theorem isConditionallyCenteredGaussian_of_tendsto (h𝓕 : 𝓕.IsCompleteFor P) {T : Type*} {M : T → ℝ≥0 → Ω → ℝ}
    {C : T → T → ℝ≥0 → Ω → ℝ} {ρ : T → T → Ω → ℝ} {X : T → Ω → ℝ} (hM : ∀ t, IsContinuousLocalMartingale 𝓕 P (M t))
    (hM0 : ∀ t, ∀ᵐ ω ∂P, M t 0 ω = 0) (hC : ∀ s t, IsCovariation 𝓕 P (M s) (M t) (C s t))
    (hρ : ∀ s t, Measurable[𝓕 0] (ρ s t))
    (hlim : ∀ s t, ∀ᵐ ω ∂P, Tendsto (fun u ↦ C s t u ω) atTop (𝓝 (ρ s t ω)))
    (hX : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun u ↦ M t u ω) atTop (𝓝 (X t ω))) :
    IsConditionallyCenteredGaussian (𝓕 0) X ρ P where
  aemeasurable t := aemeasurable_of_tendsto_metrizable_ae atTop (f := fun (n : ℕ) ω ↦ M t n ω)
    (fun n ↦ (((hM t).stronglyAdapted n).mono (𝓕.le _)).measurable.aemeasurable)
    ((hX t).mono fun ω h ↦ h.comp tendsto_natCast_atTop_atTop)
  condExp_exp J c := by
    have hS := isContinuousLocalMartingale_finsetSum h𝓕 hM J c
    have h0 : ∀ᵐ ω ∂P, ∀ t ∈ J, M t 0 ω = 0 := (Finset.eventually_all J).2 fun t _ ↦ hM0 t
    have hl : ∀ᵐ ω ∂P, ∀ s ∈ J, ∀ t ∈ J, Tendsto (fun u ↦ C s t u ω) atTop (𝓝 (ρ s t ω)) :=
      (Finset.eventually_all J).2 fun s _ ↦ (Finset.eventually_all J).2 fun t _ ↦ hlim s t
    have hx : ∀ᵐ ω ∂P, ∀ t ∈ J, Tendsto (fun u ↦ M t u ω) atTop (𝓝 (X t ω)) :=
      (Finset.eventually_all J).2 fun t _ ↦ hX t
    have h := condExp_exp_terminal h𝓕 hS (q := fun ω ↦ ∑ s ∈ J, ∑ t ∈ J, c s * c t * ρ s t ω)
      (ξ := fun ω ↦ ∑ t ∈ J, c t * X t ω)
      (h0.mono fun ω h ↦ Finset.sum_eq_zero fun t ht ↦ by rw [h t ht, mul_zero])
      (isCovariation_finsetSum_self h𝓕 hM hC J c)
      (Finset.measurable_fun_sum _ fun s _ ↦ Finset.measurable_fun_sum _ fun t _ ↦ (hρ s t).const_mul _)
      (hl.mono fun ω h ↦ tendsto_finsetSum _ fun s hs ↦ tendsto_finsetSum _ fun t ht ↦ (h s hs t ht).const_mul _)
      (hx.mono fun ω h ↦ tendsto_finsetSum _ fun t ht ↦ (h t ht).const_mul _)
    have e : (fun ω ↦ Complex.exp (Complex.I * ∑ t ∈ J, (c t * X t ω : ℝ))) =
        fun ω ↦ Complex.exp (Complex.I * (∑ t ∈ J, c t * X t ω : ℝ)) := by
      funext ω
      push_cast
      rfl
    rw [e]
    filter_upwards [h] with ω hω
    rw [hω]
    congr 1
    push_cast
    ring

/-- [kallenberg2021], Lemma 19.2; existence of the conditional Gaussian terminal variables: let
`M t`, `t ∈ T`, be continuous local martingales, `0` at time `0`, whose covariations tend to
`𝓕 0`-measurable variables `ρ s t`. Then the terminal variables `X t` exist, and `X` is
conditionally centered Gaussian given `𝓕 0`, with covariance `ρ`. -/
theorem isConditionallyCenteredGaussian_of_tendsto_covariation (h𝓕 : 𝓕.IsCompleteFor P) {T : Type*}
    {M : T → ℝ≥0 → Ω → ℝ} {C : T → T → ℝ≥0 → Ω → ℝ} {ρ : T → T → Ω → ℝ}
    (hM : ∀ t, IsContinuousLocalMartingale 𝓕 P (M t)) (hM0 : ∀ t, ∀ᵐ ω ∂P, M t 0 ω = 0)
    (hC : ∀ s t, IsCovariation 𝓕 P (M s) (M t) (C s t)) (hρ : ∀ s t, Measurable[𝓕 0] (ρ s t))
    (hlim : ∀ s t, ∀ᵐ ω ∂P, Tendsto (fun u ↦ C s t u ω) atTop (𝓝 (ρ s t ω))) :
    ∃ X : T → Ω → ℝ, (∀ t, Measurable (X t)) ∧ (∀ t, ∀ᵐ ω ∂P, Tendsto (fun u ↦ M t u ω) atTop (𝓝 (X t ω))) ∧
      IsConditionallyCenteredGaussian (𝓕 0) X ρ P := by
  choose X hXm hX using fun t ↦ exists_measurable_tendsto_of_tendsto_covariation h𝓕 (hM t) (hC t t) (hlim t t)
  exact ⟨X, hXm, hX, isConditionallyCenteredGaussian_of_tendsto h𝓕 hM hM0 hC hρ hlim hX⟩

end Terminal

section ConstantCovariance

variable {Ω T : Type*} {𝓖 : MeasurableSpace Ω} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : T → Ω → ℝ} {ρ : T → T → ℝ}

/-- The variable `exp (i Y)` is integrable. -/
private lemma integrable_exp_I_mul {Y : Ω → ℝ} (hY : AEMeasurable Y P) :
    Integrable (fun ω ↦ Complex.exp (Complex.I * Y ω)) P := by
  refine Integrable.of_bound ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * x)).comp_aestronglyMeasurable
    hY.aestronglyMeasurable) 1 (.of_forall fun ω ↦ ?_)
  rw [Complex.norm_exp_I_mul_ofReal]

/-- For a covariance that is not random, the characteristic functions on an event of the
conditioning σ-field. -/
theorem setIntegral_exp_of_isConditionallyCenteredGaussian (h𝓖 : 𝓖 ≤ m)
    (h : IsConditionallyCenteredGaussian 𝓖 X (fun s t _ ↦ ρ s t) P) (J : Finset T) (c : T → ℝ) {A : Set Ω}
    (hA : MeasurableSet[𝓖] A) :
    ∫ ω in A, Complex.exp (Complex.I * (∑ t ∈ J, c t * X t ω : ℝ)) ∂P =
      P.real A * Complex.exp (-(1 / 2) * (∑ s ∈ J, ∑ t ∈ J, c s * c t * ρ s t : ℝ)) := by
  have hm : AEMeasurable (fun ω ↦ ∑ t ∈ J, c t * X t ω) P :=
    Finset.aemeasurable_fun_sum _ fun t _ ↦ (h.aemeasurable t).const_mul _
  have h1 := h.condExp_exp J c
  have e : (fun ω ↦ Complex.exp (Complex.I * ∑ t ∈ J, (c t * X t ω : ℝ))) =
      fun ω ↦ Complex.exp (Complex.I * (∑ t ∈ J, c t * X t ω : ℝ)) := by
    funext ω
    push_cast
    rfl
  rw [e] at h1
  rw [← setIntegral_condExp h𝓖 (integrable_exp_I_mul hm) hA, integral_congr_ae (ae_restrict_of_ae h1),
    integral_const, Complex.real_smul]
  simp [Measure.real]

/-- The same characteristic functions, on the whole space. -/
private lemma integral_exp_of_isConditionallyCenteredGaussian (h𝓖 : 𝓖 ≤ m)
    (h : IsConditionallyCenteredGaussian 𝓖 X (fun s t _ ↦ ρ s t) P) (J : Finset T) (c : T → ℝ) :
    ∫ ω, Complex.exp (Complex.I * (∑ t ∈ J, c t * X t ω : ℝ)) ∂P =
      Complex.exp (-(1 / 2) * (∑ s ∈ J, ∑ t ∈ J, c s * c t * ρ s t : ℝ)) := by
  have h1 := setIntegral_exp_of_isConditionallyCenteredGaussian h𝓖 h J c (A := Set.univ) MeasurableSet.univ
  rwa [setIntegral_univ, probReal_univ, Complex.ofReal_one, one_mul] at h1

/-- The law of a finite linear combination. -/
private lemma map_finsetSum_eq_gaussianReal (h𝓖 : 𝓖 ≤ m)
    (h : IsConditionallyCenteredGaussian 𝓖 X (fun s t _ ↦ ρ s t) P) (J : Finset T) (c : T → ℝ) :
    0 ≤ ∑ s ∈ J, ∑ t ∈ J, c s * c t * ρ s t ∧
      P.map (fun ω ↦ ∑ t ∈ J, c t * X t ω) = gaussianReal 0 (∑ s ∈ J, ∑ t ∈ J, c s * c t * ρ s t).toNNReal := by
  have hm : AEMeasurable (fun ω ↦ ∑ t ∈ J, c t * X t ω) P :=
    Finset.aemeasurable_fun_sum _ fun t _ ↦ (h.aemeasurable t).const_mul _
  have h0 : 0 ≤ ∑ s ∈ J, ∑ t ∈ J, c s * c t * ρ s t := by
    have h1 := norm_integral_le_of_norm_le_const (μ := P) (C := 1)
      (f := fun ω ↦ Complex.exp (Complex.I * (∑ t ∈ J, c t * X t ω : ℝ)))
      (.of_forall fun ω ↦ by rw [Complex.norm_exp_I_mul_ofReal])
    rw [integral_exp_of_isConditionallyCenteredGaussian h𝓖 h J c, probReal_univ, mul_one, Complex.norm_exp,
      Real.exp_le_one_iff] at h1
    have e : (-(1 / 2) * ((∑ s ∈ J, ∑ t ∈ J, c s * c t * ρ s t : ℝ) : ℂ)).re =
        -(1 / 2) * ∑ s ∈ J, ∑ t ∈ J, c s * c t * ρ s t := by
      rw [← Complex.ofReal_re (-(1 / 2) * ∑ s ∈ J, ∑ t ∈ J, c s * c t * ρ s t)]
      push_cast
      rfl
    rw [e] at h1
    linarith
  refine ⟨h0, Measure.ext_of_charFun (funext fun u ↦ ?_)⟩
  rw [charFun_gaussianReal, charFun_apply_real, integral_map hm (by fun_prop)]
  have h1 := integral_exp_of_isConditionallyCenteredGaussian h𝓖 h J fun t ↦ u * c t
  have e1 (ω : Ω) : ∑ t ∈ J, u * c t * X t ω = u * ∑ t ∈ J, c t * X t ω := by
    simp only [Finset.mul_sum, mul_assoc]
  have e2 : ∑ s ∈ J, ∑ t ∈ J, u * c s * (u * c t) * ρ s t = u ^ 2 * ∑ s ∈ J, ∑ t ∈ J, c s * c t * ρ s t := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  simp only [e1, e2] at h1
  have e3 : ((∑ s ∈ J, ∑ t ∈ J, c s * c t * ρ s t).toNNReal : ℂ) =
      ((∑ s ∈ J, ∑ t ∈ J, c s * c t * ρ s t : ℝ) : ℂ) := by
    exact_mod_cast congrArg (fun x : ℝ ↦ (x : ℂ)) (Real.coe_toNNReal _ h0)
  rw [e3]
  refine Eq.trans (integral_congr_ae (.of_forall fun ω ↦ ?_)) (h1.trans ?_)
  · simp only [Complex.ofReal_mul]
    congr 1
    ring
  · congr 1
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_zero]
    ring

/-- For a symmetric covariance that is not random, a conditionally centered Gaussian process is a
centered Gaussian process with this covariance. -/
theorem isGaussianProcess_of_isConditionallyCenteredGaussian (h𝓖 : 𝓖 ≤ m) (hρ : ∀ s t, ρ s t = ρ t s)
    (h : IsConditionallyCenteredGaussian 𝓖 X (fun s t _ ↦ ρ s t) P) :
    IsGaussianProcess X P ∧ (∀ t, ∫ ω, X t ω ∂P = 0) ∧ ∀ s t, cov[X s, X t; P] = ρ s t := by
  classical
  have hG : IsGaussianProcess X P := by
    refine ⟨fun I ↦ ⟨AEMeasurable.of_eval fun i ↦ h.aemeasurable i, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩⟩
    obtain ⟨c, hc⟩ := exists_coeff_restrict I L
    refine ⟨0, _, Eq.trans ?_ (map_finsetSum_eq_gaussianReal h𝓖 h I c).2⟩
    have hV : AEMeasurable (fun ω ↦ I.restrict (X · ω)) P := AEMeasurable.of_eval fun i ↦ h.aemeasurable i
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hV]
    exact congrArg (fun f ↦ P.map f) (funext fun ω ↦ hc fun t ↦ X t ω)
  have hL2 (t : T) : MemLp (X t) 2 P := (hG.hasGaussianLaw_eval t).memLp_two
  have h1 (t : T) : P.map (X t) = gaussianReal 0 (ρ t t).toNNReal := by
    simpa using (map_finsetSum_eq_gaussianReal h𝓖 h {t} fun _ ↦ 1).2
  have h1' (t : T) : 0 ≤ ρ t t := by
    simpa using (map_finsetSum_eq_gaussianReal h𝓖 h {t} fun _ ↦ 1).1
  have hvar (t : T) : Var[X t; P] = ρ t t := by
    rw [← variance_id_map (h.aemeasurable t), h1, variance_id_gaussianReal, Real.coe_toNNReal _ (h1' t)]
  refine ⟨hG, fun t ↦ ?_, fun s t ↦ ?_⟩
  · have h2 := integral_map (h.aemeasurable t) (f := fun x : ℝ ↦ x) (by fun_prop)
    rw [← h2, h1, integral_id_gaussianReal]
  · by_cases hst : s = t
    · subst hst
      rw [covariance_self (h.aemeasurable s), hvar]
    · obtain ⟨h2, h3⟩ := map_finsetSum_eq_gaussianReal h𝓖 h {s, t} fun _ ↦ 1
      simp only [Finset.sum_pair hst, one_mul] at h2 h3
      have h4 : Var[X s + X t; P] = ρ s s + ρ s t + (ρ t s + ρ t t) := by
        rw [← variance_id_map ((h.aemeasurable s).add (h.aemeasurable t))]
        refine Eq.trans (congrArg (fun μ ↦ Var[id; μ]) h3) ?_
        rw [variance_id_gaussianReal, Real.coe_toNNReal _ h2]
      rw [variance_add (hL2 s) (hL2 t), hvar, hvar, hρ t s] at h4
      linarith

/-- Independence of a process from a variable is tested on finite subfamilies; form with a σ-field
given by a variable. -/
private lemma indep_comap_process {β : Type*} {mβ : MeasurableSpace β} {Y : Ω → β}
    (hX : ∀ t, Measurable (X t)) (hY : Measurable Y)
    (h : ∀ I : Finset T, Indep (MeasurableSpace.comap (fun ω (i : I) ↦ X i ω) inferInstance) (MeasurableSpace.comap Y mβ) P) :
    Indep (MeasurableSpace.comap (fun ω t ↦ X t ω) inferInstance) (MeasurableSpace.comap Y mβ) P :=
  IndepFun.process_indepFun hX hY h

/-- For a covariance that is not random, a conditionally centered Gaussian process with measurable
values is independent of the conditioning σ-field. -/
theorem indep_of_isConditionallyCenteredGaussian (h𝓖 : 𝓖 ≤ m) (hX : ∀ t, Measurable (X t))
    (h : IsConditionallyCenteredGaussian 𝓖 X (fun s t _ ↦ ρ s t) P) :
    Indep (MeasurableSpace.comap (fun ω t ↦ X t ω) inferInstance) 𝓖 P := by
  have key (I : Finset T) : Indep (MeasurableSpace.comap (fun ω (i : I) ↦ X i ω) inferInstance) 𝓖 P := by
    have hV : Measurable fun ω (i : I) ↦ X i ω := Measurable.of_eval fun i ↦ hX i
    rw [Indep_iff]
    rintro _ A ⟨B, hB, rfl⟩ hA
    have hmap : (P.restrict A).map (fun ω (i : I) ↦ X i ω) = P A • P.map fun ω (i : I) ↦ X i ω := by
      have : IsFiniteMeasure (P A • P.map fun ω (i : I) ↦ X i ω) := Measure.smul_finite _ (measure_ne_top _ _)
      refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
      obtain ⟨c, hc⟩ := exists_coeff_restrict I L
      have e (ω : Ω) : Complex.exp ((L fun i : I ↦ X i ω : ℝ) * Complex.I) =
          Complex.exp (Complex.I * (∑ t ∈ I, c t * X t ω : ℝ)) := by
        rw [hc fun t ↦ X t ω, mul_comm]
      rw [charFunDual_apply, charFunDual_apply, integral_smul_measure, integral_map hV.aemeasurable (by fun_prop),
        integral_map hV.aemeasurable (by fun_prop)]
      simp only [e]
      rw [setIntegral_exp_of_isConditionallyCenteredGaussian h𝓖 h I c hA,
        integral_exp_of_isConditionallyCenteredGaussian h𝓖 h I c, Complex.real_smul]
      rfl
    have h1 := congrArg (fun μ : Measure (I → ℝ) ↦ μ B) hmap
    simp only [Measure.smul_apply, smul_eq_mul] at h1
    rw [Measure.map_apply hV hB, Measure.map_apply hV hB, Measure.restrict_apply (hV hB)] at h1
    rw [h1, mul_comm]
  have h2 := indep_comap_process (mβ := 𝓖) (Y := id) hX (measurable_id'' h𝓖)
    fun I ↦ by rw [MeasurableSpace.comap_id]; exact key I
  rwa [MeasurableSpace.comap_id] at h2

end ConstantCovariance

section Isonormal

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The map `y ↦ E (exp (i y); A)` is continuous on `L²`. -/
private lemma continuous_setIntegral_exp (A : Set Ω) :
    Continuous fun y : Lp ℝ 2 P ↦ ∫ ω in A, Complex.exp (Complex.I * (y ω : ℝ)) ∂P := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun y z ↦ ?_).continuous
  have hi (y : Lp ℝ 2 P) : Integrable (fun ω ↦ Complex.exp (Complex.I * (y ω : ℝ))) P :=
    integrable_exp_I_mul (Lp.stronglyMeasurable y).measurable.aemeasurable
  have hd : Integrable (⇑(y - z)) P := (Lp.memLp (y - z)).integrable one_le_two
  have hb (a b : ℝ) : ‖Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b)‖ ≤ ‖a - b‖ := by
    have e : Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b) =
        Complex.exp (Complex.I * b) * (Complex.exp (Complex.I * (a - b : ℝ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      congr 2
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (hi y).integrableOn (hi z).integrableOn, NNReal.coe_one, one_mul]
  calc ‖∫ ω in A, (Complex.exp (Complex.I * (y ω : ℝ)) - Complex.exp (Complex.I * (z ω : ℝ))) ∂P‖
      ≤ ∫ ω in A, ‖(y - z) ω‖ ∂P := by
        refine norm_integral_le_of_norm_le hd.norm.integrableOn (ae_restrict_of_ae ?_)
        filter_upwards [Lp.coeFn_sub y z] with ω hω
        rw [hω, Pi.sub_apply]
        exact hb _ _
    _ ≤ ∫ ω, ‖(y - z) ω‖ ∂P := setIntegral_le_integral hd.norm (.of_forall fun ω ↦ norm_nonneg _)
    _ ≤ ‖y - z‖ := by
        rw [integral_norm_eq_lintegral_enorm hd.aestronglyMeasurable, ← eLpNorm_one_eq_lintegral_enorm hd.aestronglyMeasurable,
          Lp.norm_def]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
          (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

variable {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Lemma 19.2: let `K` be a subset of a real inner product space `H` that
generates `H` as a closed linear space, and let `M h`, `h ∈ K`, be continuous local martingales, `0`
at time `0`, with `[M h, M k]_∞ = ⟪h, k⟫` almost surely. Then there is an isonormal Gaussian process
`ζ` on `H`, independent of `𝓕 0`, such that `M h` tends to `ζ h` almost surely, for each `h ∈ K`. -/
theorem exists_isIsonormal_terminal (h𝓕 : 𝓕.IsCompleteFor P) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set H} (hK : (Submodule.span ℝ K).topologicalClosure = ⊤) {M : K → ℝ≥0 → Ω → ℝ}
    {C : K → K → ℝ≥0 → Ω → ℝ} (hM : ∀ h, IsContinuousLocalMartingale 𝓕 P (M h)) (hM0 : ∀ h, ∀ᵐ ω ∂P, M h 0 ω = 0)
    (hC : ∀ h k, IsCovariation 𝓕 P (M h) (M k) (C h k))
    (hlim : ∀ h k, ∀ᵐ ω ∂P, Tendsto (fun t ↦ C h k t ω) atTop (𝓝 (inner ℝ (h : H) (k : H)))) :
    ∃ ζ : H → Ω → ℝ, IsIsonormal ζ P ∧ Indep (MeasurableSpace.comap (fun ω h ↦ ζ h ω) inferInstance) (𝓕 0) P ∧
      ∀ h : K, ∀ᵐ ω ∂P, Tendsto (fun t ↦ M h t ω) atTop (𝓝 (ζ h ω)) := by
  obtain ⟨X, -, hXl, hX⟩ := isConditionallyCenteredGaussian_of_tendsto_covariation h𝓕 hM hM0 hC
    (ρ := fun (h k : K) _ ↦ inner ℝ (h : H) (k : H)) (fun _ _ ↦ measurable_const) hlim
  obtain ⟨hXG, hXe, hXc⟩ := isGaussianProcess_of_isConditionallyCenteredGaussian (𝓕.le 0)
    (ρ := fun h k : K ↦ inner ℝ (h : H) (k : H)) (fun h k ↦ real_inner_comm _ _) hX
  have hL2 (k : K) : MemLp (X k) 2 P := (hXG.hasGaussianLaw_eval k).memLp_two
  let x : K → Lp ℝ 2 P := fun k ↦ (hL2 k).toLp (X k)
  have hx (k : K) : x k =ᵐ[P] X k := (hL2 k).coeFn_toLp
  have hxx (h k : K) : inner ℝ (x h) (x k) = inner ℝ (h : H) (k : H) := by
    rw [L2.inner_def, ← hXc h k, covariance_eq_sub (hL2 h) (hL2 k), hXe h, zero_mul, sub_zero]
    refine integral_congr_ae ?_
    filter_upwards [hx h, hx k] with ω h1 h2
    rw [h1, h2, Pi.mul_apply]
    simp [mul_comm]
  let e : (K →₀ ℝ) →ₗ[ℝ] H := Finsupp.linearCombination ℝ (Subtype.val : K → H)
  let f : (K →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 P := Finsupp.linearCombination ℝ x
  have he : DenseRange e := by
    have h1 : Dense ((Submodule.span ℝ K : Submodule ℝ H) : Set H) :=
      Submodule.dense_iff_topologicalClosure_eq_top.2 hK
    rw [Finsupp.span_eq_range_linearCombination] at h1
    exact h1
  have hef (l : K →₀ ℝ) : ‖f l‖ = ‖e l‖ := by
    have h1 : inner ℝ (f l) (f l) = inner ℝ (e l) (e l) := by
      simp only [e, f, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left,
        inner_smul_right, hxx]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  let Φ : H →ₗᵢ[ℝ] Lp ℝ 2 P := f.extendOfIsometry he hef
  have hΦ (l : K →₀ ℝ) : Φ (e l) = f l := LinearMap.extendOfIsometry_eq f he hef l
  -- the characteristic functions on the events of `𝓕 0`
  have key (A : Set Ω) (hA : MeasurableSet[𝓕 0] A) (h : H) :
      ∫ ω in A, Complex.exp (Complex.I * (Φ h ω : ℝ)) ∂P = P.real A * Complex.exp (-(1 / 2) * (inner ℝ h h : ℝ)) := by
    refine he.induction_on (p := fun h ↦ ∫ ω in A, Complex.exp (Complex.I * (Φ h ω : ℝ)) ∂P =
      P.real A * Complex.exp (-(1 / 2) * (inner ℝ h h : ℝ))) h ?_ fun l ↦ ?_
    · exact isClosed_eq ((continuous_setIntegral_exp A).comp Φ.continuous) (by fun_prop)
    · have h1 := setIntegral_exp_of_isConditionallyCenteredGaussian (𝓕.le 0)
        (ρ := fun h k : K ↦ inner ℝ (h : H) (k : H)) hX l.support l hA
      have h2 : (inner ℝ (e l) (e l) : ℝ) = ∑ s ∈ l.support, ∑ t ∈ l.support, l s * l t * inner ℝ (s : H) (t : H) := by
        simp only [e, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, real_inner_smul_left,
          real_inner_smul_right, mul_assoc]
        exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by rw [real_inner_comm]
      rw [h2, ← h1]
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      have h3 : f l =ᵐ[P] fun ω ↦ ∑ t ∈ l.support, (l t • x t : Lp ℝ 2 P) ω := by
        simp only [f, Finsupp.linearCombination_apply, Finsupp.sum]
        exact Lp.coeFn_fun_finsetSum _ _
      have h4 : ∀ᵐ ω ∂P, ∀ t ∈ l.support, (l t • x t : Lp ℝ 2 P) ω = l t * X t ω :=
        (Finset.eventually_all l.support).2 fun t _ ↦ by
          filter_upwards [Lp.coeFn_smul (l t) (x t), hx t] with ω h5 h6
          rw [h5, Pi.smul_apply, h6, smul_eq_mul]
      filter_upwards [h3, h4] with ω h5 h6
      rw [hΦ, h5, Finset.sum_congr rfl h6]
  have hζm (h : H) : Measurable (Φ h : Ω → ℝ) := (Lp.stronglyMeasurable (Φ h)).measurable
  have hζ : IsConditionallyCenteredGaussian (𝓕 0) (fun h ↦ (Φ h : Ω → ℝ)) (fun h k _ ↦ inner ℝ h k) P := by
    refine ⟨fun h ↦ (hζm h).aemeasurable, fun J c ↦ ?_⟩
    have h1 : (Φ (∑ h ∈ J, c h • h) : Ω → ℝ) =ᵐ[P] fun ω ↦ ∑ h ∈ J, c h * Φ h ω := by
      have h3 : (Φ (∑ h ∈ J, c h • h) : Ω → ℝ) =ᵐ[P] fun ω ↦ ∑ h ∈ J, (c h • Φ h : Lp ℝ 2 P) ω := by
        simp only [map_sum, map_smul]
        exact Lp.coeFn_fun_finsetSum _ _
      have h4 : ∀ᵐ ω ∂P, ∀ h ∈ J, (c h • Φ h : Lp ℝ 2 P) ω = c h * Φ h ω :=
        (Finset.eventually_all J).2 fun h _ ↦ by
          filter_upwards [Lp.coeFn_smul (c h) (Φ h)] with ω h5
          rw [h5, Pi.smul_apply, smul_eq_mul]
      filter_upwards [h3, h4] with ω h5 h6
      rw [h5, Finset.sum_congr rfl h6]
    have h2 : (inner ℝ (∑ h ∈ J, c h • h) (∑ h ∈ J, c h • h) : ℝ) = ∑ s ∈ J, ∑ t ∈ J, c s * c t * inner ℝ s t := by
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by rw [real_inner_comm]
    have h3 : (fun ω ↦ Complex.exp (Complex.I * ∑ h ∈ J, (c h * Φ h ω : ℝ))) =ᵐ[P]
        fun ω ↦ Complex.exp (Complex.I * (Φ (∑ h ∈ J, c h • h) ω : ℝ)) := by
      filter_upwards [h1] with ω hω
      rw [hω]
    have h4 : (fun _ : Ω ↦ Complex.exp (-(1 / 2) * ∑ s ∈ J, ∑ t ∈ J, (c s * c t * inner ℝ s t : ℝ))) =
        fun _ ↦ Complex.exp (-(1 / 2) * (inner ℝ (∑ h ∈ J, c h • h) (∑ h ∈ J, c h • h) : ℝ)) := by
      rw [h2]
    rw [h4]
    refine (condExp_congr_ae h3).trans (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le 0)
      (integrable_exp_I_mul (hζm _).aemeasurable) (fun _ _ _ ↦ (integrable_const _).integrableOn) (fun A hA _ ↦ ?_)
      stronglyMeasurable_const.aestronglyMeasurable).symm
    rw [key A hA, setIntegral_const, Complex.real_smul]
  obtain ⟨hG, h0, hcov⟩ := isGaussianProcess_of_isConditionallyCenteredGaussian (𝓕.le 0)
    (ρ := fun h k : H ↦ inner ℝ h k) (fun h k ↦ real_inner_comm _ _) hζ
  refine ⟨fun h ↦ Φ h, ⟨hG, h0, hcov⟩,
    indep_of_isConditionallyCenteredGaussian (𝓕.le 0) (ρ := fun h k : H ↦ inner ℝ h k) hζm hζ, fun h ↦ ?_⟩
  have h1 : Φ h = x h := by
    have h2 := hΦ (Finsupp.single h 1)
    simpa [e, f] using h2
  filter_upwards [hXl h, hx h] with ω h2 h3
  rwa [h1, h3]

end Isonormal

end Kallenberg.Internal.BrownianCalculus
