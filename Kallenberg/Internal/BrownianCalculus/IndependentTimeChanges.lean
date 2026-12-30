/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.InfiniteClockTimeChange
public import Kallenberg.Brownian.GaussianProcesses
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! # Auxiliary results

Strongly orthogonal local martingales become independent after their own time changes.

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Invariance`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

universe u

section ClockCov

variable {ι : Type*}

open Classical in
/-- The covariance of independent Brownian motions `B k`, `k ∈ ι`, stopped at the times `r k`, at
the indices `(k, s)` and `(l, t)`. -/
private noncomputable def clockCov (r : ι → ℝ≥0∞) (p q : (_ : ι) × ℝ≥0) : ℝ :=
  if p.1 = q.1 then (min ((min p.2 q.2 : ℝ≥0) : ℝ≥0∞) (r p.1)).toReal else 0

private lemma clockCov_comm (r : ι → ℝ≥0∞) (p q : (_ : ι) × ℝ≥0) : clockCov r p q = clockCov r q p := by
  obtain ⟨k, s⟩ := p
  obtain ⟨l, t⟩ := q
  by_cases h : k = l
  · subst h
    simp [clockCov, min_comm s t]
  · simp [clockCov, h, Ne.symm h]

private lemma clockCov_top (k : ι) (s t : ℝ≥0) : clockCov (fun _ ↦ ∞) ⟨k, s⟩ ⟨k, t⟩ = min (s : ℝ) t := by
  rw [clockCov, ite_eq_left rfl, min_top_right, ENNReal.coe_toReal, NNReal.coe_min]

private lemma abs_clockCov_le (r : ι → ℝ≥0∞) (p q : (_ : ι) × ℝ≥0) : |clockCov r p q| ≤ p.2 := by
  unfold clockCov
  split_ifs
  · rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_coe_of_le_coe ((min_le_left _ _).trans (ENNReal.coe_le_coe.2 (min_le_left _ _)))
  · simp

/-- The covariances of the increments of independent Brownian motions after the times `r k`. -/
private lemma clockCov_increment (r : ι → ℝ≥0∞) (p q : (_ : ι) × ℝ≥0) :
    clockCov (fun _ ↦ ∞) p q - clockCov (fun _ ↦ ∞) p ⟨q.1, (min (q.2 : ℝ≥0∞) (r q.1)).toNNReal⟩ -
      (clockCov (fun _ ↦ ∞) ⟨p.1, (min (p.2 : ℝ≥0∞) (r p.1)).toNNReal⟩ q -
        clockCov (fun _ ↦ ∞) ⟨p.1, (min (p.2 : ℝ≥0∞) (r p.1)).toNNReal⟩ ⟨q.1, (min (q.2 : ℝ≥0∞) (r q.1)).toNNReal⟩) =
      clockCov (fun _ ↦ ∞) p q - clockCov r p q := by
  obtain ⟨k, s⟩ := p
  obtain ⟨l, t⟩ := q
  by_cases h : k = l
  · subst h
    cases hr : r k with
    | top => simp [clockCov, hr]
    | coe a =>
      simp only [clockCov, hr, ite_true, ← ENNReal.coe_min, ENNReal.toNNReal_coe, min_top_right, ENNReal.coe_toReal]
      have e1 : min s (min t a) = min (min s t) a := (min_assoc _ _ _).symm
      have e2 : min (min s a) t = min (min s t) a := min_right_comm _ _ _
      have e3 : min (min s a) (min t a) = min (min s t) a := (inf_inf_distrib_right _ _ _).symm
      rw [e1, e2, e3]
      ring
  · simp [clockCov, h]

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- A centered Gaussian family with the covariance of independent Brownian motions consists of
independent Brownian motions, up to continuity. -/
private lemma brownianFamily_of_isConditionallyCenteredGaussian {𝓖 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m) {B : ι → ℝ≥0 → Ω → ℝ}
    (h : IsConditionallyCenteredGaussian 𝓖 (fun p : (_ : ι) × ℝ≥0 ↦ B p.1 p.2) (fun p q _ ↦ clockCov (fun _ ↦ ∞) p q) P) :
    (∀ k, IsPreBrownianReal (B k) P) ∧ iIndepFun (fun k ω t ↦ B k t ω) P := by
  obtain ⟨hG, h0, hc⟩ := isGaussianProcess_of_isConditionallyCenteredGaussian h𝓖 (clockCov_comm _) h
  refine ⟨fun k ↦ (hG.comp_right fun t : ℝ≥0 ↦ (⟨k, t⟩ : (_ : ι) × ℝ≥0)).isPreBrownianReal_of_covariance
    (fun t ↦ h0 ⟨k, t⟩) fun s t hst ↦ (hc ⟨k, s⟩ ⟨k, t⟩).trans (by simp [clockCov, hst]), ?_⟩
  exact (Kallenberg.iIndepFun_iff_covariance_eq_zero (T := fun _ ↦ ℝ≥0) (X := B) hG).2 fun j k hjk s t ↦
    (hc ⟨j, s⟩ ⟨k, t⟩).trans (by simp [clockCov, hjk])

end ClockCov

section TimeChange

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The real form of the time change by the inverse of the bracket `Q`: the process `W` with
`M_t = W_{Q_t}`, whose value `W_s` is the limit of `M` stopped at the inverse clock at `s`; the
bracket stopped there tends to `min (s, Q_∞)`. -/
private theorem exists_real_timeChange (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (hQ : IsCovariation 𝓕 P M M Q) :
    (∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate Q s)) ∧
      (∀ᵐ ω ∂P, ∀ s : ℝ≥0, Tendsto (fun t ↦ stoppedProcess Q (inverseRate Q s) t ω) atTop
        (𝓝 (min (s : ℝ≥0∞) (terminalValue Q ω)).toReal)) ∧
      ∃ W : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (W t)) ∧ (∀ᵐ ω ∂P, Continuous fun s ↦ W s ω) ∧
        (∀ᵐ ω ∂P, ∀ t, M t ω = W (Q t ω).toNNReal ω) ∧
          ∀ᵐ ω ∂P, ∀ s : ℝ≥0, Tendsto (fun t ↦ stoppedProcess M (inverseRate Q s) t ω) atTop (𝓝 (W s ω)) := by
  have hiso : IsIsotropicWithRate 𝓕 P (fun t ω ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ M t ω) Q :=
    ⟨(isContinuousLocalMartingale_euclidean_iff h𝓕).2 fun _ ↦ hM, fun _ ↦ hQ, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  obtain ⟨hQad, hQc, hQm, hQ0⟩ := IsIsotropicWithRate.rate_regular h𝓕 hiso
  obtain ⟨hτ, hspec⟩ := isStoppingTime_inverseRate h𝓕 hQad hQc hQm hQ0
  obtain ⟨V, hV, -, hVs⟩ := isIsotropicWithRate_timeChange h𝓕 hiso
    (hM0.mono fun ω h ↦ by ext i; simp [h]) hτ
  have hp : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  refine ⟨hτ, ?_, fun s ω ↦ V s ω 0, fun t ↦ hp.measurable.comp
    ((hV.isContinuousLocalMartingale.stronglyAdapted t).mono ((inverseRateFiltration 𝓕 Q hτ).le t)).measurable,
    hV.isContinuousLocalMartingale.continuous.mono fun ω h ↦ hp.comp h,
    hVs.mono fun ω h t ↦ congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) (h.2.2 t), ?_⟩
  · filter_upwards [hspec, hQm, hQ0] with ω h1 h2 h3 s
    have h4 (t : ℝ≥0) : 0 ≤ Q t ω := h3 ▸ h2 (zero_le (a := t))
    have e (t : ℝ≥0) : stoppedProcess Q (inverseRate Q s) t ω = (min (s : ℝ≥0∞) (ENNReal.ofReal (Q t ω))).toReal := by
      rw [ENNReal.toReal_min ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (h4 t), ENNReal.coe_toReal]
      cases h : inverseRate Q s ω with
      | top =>
        rw [stoppedProcess_eq_of_le (h ▸ le_top), min_eq_right]
        have h5 : terminalValue Q ω ≤ s := not_lt.1 fun h6 ↦ ((h1 s).1.2 h6).ne h
        have h7 := ENNReal.toReal_mono ENNReal.coe_ne_top ((le_iSup (fun t ↦ ENNReal.ofReal (Q t ω)) t).trans h5)
        rwa [ENNReal.toReal_ofReal (h4 t), ENNReal.coe_toReal] at h7
      | coe a =>
        have h5 := (h1 s).2 a h
        rcases le_total t a with hta | hta
        · rw [stoppedProcess_eq_of_le (h ▸ WithTop.coe_le_coe.2 hta), min_eq_right (h5 ▸ h2 hta)]
        · rw [stoppedProcess_eq_of_ge (h ▸ WithTop.coe_le_coe.2 hta), h, WithTop.untopA_coe_nnreal, h5,
            min_eq_left (h5 ▸ h2 hta)]
    simp only [e]
    refine (ENNReal.tendsto_toReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))).comp
      (tendsto_const_nhds.min ?_)
    exact tendsto_atTop_iSup fun a b hab ↦ ENNReal.ofReal_le_ofReal (h2 hab)
  · filter_upwards [hVs] with ω h1 s
    cases h : inverseRate Q s ω with
    | top =>
      refine ((hp.tendsto _).comp (h1.2.1 s h)).congr fun t ↦ ?_
      exact (stoppedProcess_eq_of_le (h ▸ le_top)).symm
    | coe a =>
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop a).mono fun t ht ↦ ?_)
      beta_reduce
      rw [stoppedProcess_eq_of_ge (h ▸ WithTop.coe_le_coe.2 ht), h, WithTop.untopA_coe_nnreal, h1.1 s a h]

/-- The covariation of two stopped continuous local martingales. -/
private lemma isCovariation_stoppedProcess_inf (h𝓕 : 𝓕.IsCompleteFor P) {M N V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N) (hV : IsCovariation 𝓕 P M N V)
    {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) :
    IsCovariation 𝓕 P (stoppedProcess M σ) (stoppedProcess N τ) (stoppedProcess V (τ ⊓ σ)) := by
  rw [← stoppedProcess_stoppedProcess]
  exact isCovariation_comm.1 (isCovariation_stoppedProcess h𝓕 hN (isContinuousLocalMartingale_stoppedProcess h𝓕 hM hσ)
    (isCovariation_comm.1 (isCovariation_stoppedProcess h𝓕 hM hN hV hσ).1) hτ).1

/-- The local martingales `M k` stopped at the inverse clocks at `s`, for all pairs `(k, s)`: their
covariations have the limits `clockCov`, for the terminal values of the brackets. -/
private theorem exists_covariation_stopped (h𝓕 : 𝓕.IsCompleteFor P) {ι : Type*} {M Q : ι → ℝ≥0 → Ω → ℝ}
    (hM : ∀ k, IsContinuousLocalMartingale 𝓕 P (M k)) (hQ : ∀ k, IsCovariation 𝓕 P (M k) (M k) (Q k))
    (horth : IsStronglyOrthogonal 𝓕 P M) (hτ : ∀ k, ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate (Q k) s))
    (hlim : ∀ k, ∀ᵐ ω ∂P, ∀ s : ℝ≥0, Tendsto (fun t ↦ stoppedProcess (Q k) (inverseRate (Q k) s) t ω) atTop
      (𝓝 (min (s : ℝ≥0∞) (terminalValue (Q k) ω)).toReal)) (p q : (_ : ι) × ℝ≥0) :
    ∃ C : ℝ≥0 → Ω → ℝ, IsCovariation 𝓕 P (stoppedProcess (M p.1) (inverseRate (Q p.1) p.2))
      (stoppedProcess (M q.1) (inverseRate (Q q.1) q.2)) C ∧
        ∀ᵐ ω ∂P, Tendsto (fun t ↦ C t ω) atTop (𝓝 (clockCov (fun k ↦ terminalValue (Q k) ω) p q)) := by
  obtain ⟨k, s⟩ := p
  obtain ⟨l, t⟩ := q
  by_cases h : k = l
  · subst h
    refine ⟨_, isCovariation_stoppedProcess_inf h𝓕 (hM k) (hM k) (hQ k) (hτ k s) (hτ k t), ?_⟩
    have e : inverseRate (Q k) t ⊓ inverseRate (Q k) s = inverseRate (Q k) ((min s t : ℝ≥0) : ℝ) := by
      funext ω
      rw [NNReal.coe_min, (monotone_inverseRate (Q k) ω).map_min, inf_comm]
      rfl
    rw [e]
    filter_upwards [hlim k] with ω hω
    simpa [clockCov] using hω (min s t)
  · refine ⟨_, isCovariation_stoppedProcess_inf h𝓕 (hM k) (hM l) (horth h) (hτ k s) (hτ l t), .of_forall fun ω ↦ ?_⟩
    simp [clockCov, h, stoppedProcess]

/-- If the bracket of a continuous local martingale `N` tends to a bounded variable `q`, then
`E exp (i N_∞ + q / 2) = 1`. This is the bounded case of [kallenberg2021], Lemma 19.2, for a random
terminal bracket. -/
private lemma integral_exp_terminal_eq_one_of_bounded (h𝓕 : 𝓕.IsCompleteFor P) {N Q : ℝ≥0 → Ω → ℝ} {ξ q : Ω → ℝ} {C : ℝ}
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0) (hQ : IsCovariation 𝓕 P N N Q)
    (hξ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ξ ω))) (hq : ∀ᵐ ω ∂P, Tendsto (fun t ↦ Q t ω) atTop (𝓝 (q ω)))
    (hC : ∀ ω, q ω ≤ C) : ∫ ω, Complex.exp (Complex.I * ξ ω + q ω / 2) ∂P = 1 := by
  have hZ := (isContinuousLocalMartingale_complexExponential h𝓕 hN hN0 hQ).1
  have hb : ∀ᵐ ω ∂P, ∀ t, ‖complexExponential N Q t ω‖ ≤ Real.exp (C / 2) := by
    filter_upwards [ae_forall_le_of_tendsto_covariation h𝓕 hN hQ hq] with ω h t
    have h1 := (h t).trans (hC ω)
    rw [complexExponential, Complex.norm_exp, Real.exp_le_exp]
    simpa using by linarith
  have hi (t : ℝ≥0) : Integrable (complexExponential N Q t) P :=
    Integrable.of_bound ((hZ.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable _ (hb.mono fun ω h ↦ h t)
  have key (θ : ℂ →L[ℝ] ℝ) (hθ : ∀ z, |θ z| ≤ ‖z‖) (t : ℝ≥0) : θ (∫ ω, complexExponential N Q t ω ∂P) = θ 1 := by
    have hm := martingale_of_isLocalMartingale_of_bounded (isLocalMartingale_clm hZ.toIsLocalMartingale θ)
      (hb.mono fun ω h t ↦ (hθ _).trans (h t))
    have h1 := hm.setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h1
    rw [← θ.integral_comp_comm (hi t), ← h1]
    refine (integral_congr_ae (g := fun _ ↦ θ 1) ?_).trans (by simp)
    filter_upwards [hN0, hQ.zero] with ω h2 h3
    simp [complexExponential, h2, h3]
  have h1 (n : ℕ) : ∫ ω, complexExponential N Q n ω ∂P = 1 :=
    Complex.ext (key Complex.reCLM Complex.abs_re_le_norm n) (key Complex.imCLM Complex.abs_im_le_norm n)
  have h2 : Tendsto (fun n : ℕ ↦ ∫ ω, complexExponential N Q n ω ∂P) atTop
      (𝓝 (∫ ω, Complex.exp (Complex.I * ξ ω + q ω / 2) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (C / 2)) (fun n ↦ (hi n).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ hb.mono fun ω h ↦ h n) ?_
    filter_upwards [hξ, hq] with ω h3 h4
    exact ((Complex.continuous_exp.tendsto _).comp ((((Complex.continuous_ofReal.tendsto _).comp h3).const_mul _).add
      (((Complex.continuous_ofReal.tendsto _).comp h4).div_const 2))).comp tendsto_natCast_atTop_atTop
  simp only [h1] at h2
  exact tendsto_nhds_unique h2 tendsto_const_nhds

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- For an increasing process, the terminal value has a measurable version. -/
private lemma exists_measurable_ae_eq_terminalValue {C : ℝ≥0 → Ω → ℝ} (hC : Adapted 𝓕 C)
    (hm : ∀ᵐ ω ∂P, Monotone fun t ↦ C t ω) : ∃ ζ : Ω → ℝ≥0∞, Measurable ζ ∧ ζ =ᵐ[P] terminalValue C := by
  refine ⟨fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (C n ω),
    Measurable.iSup fun n ↦ ((hC n).mono (𝓕.le n) le_rfl).ennreal_ofReal, ?_⟩
  filter_upwards [hm] with ω h
  refine le_antisymm (iSup_le fun n ↦ le_iSup (fun t ↦ ENNReal.ofReal (C t ω)) _) (iSup_le fun t ↦ ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact (ENNReal.ofReal_le_ofReal (h hn)).trans (le_iSup (fun n : ℕ ↦ ENNReal.ofReal (C n ω)) n)

end TimeChange

section Extension

/-- A probability space with countably many independent real Brownian motions, all paths continuous.
They form one centered Gaussian family. -/
private theorem exists_indep_brownian_countable (ι : Type*) [Countable ι] :
    ∃ (E : Type) (_ : MeasurableSpace E) (ν : Measure E) (X : ι → ℝ≥0 → E → ℝ), IsProbabilityMeasure ν ∧
      (∀ k t, Measurable (X k t)) ∧ (∀ k e, Continuous fun t ↦ X k t e) ∧
        IsGaussianProcess (fun p : (_ : ι) × ℝ≥0 ↦ X p.1 p.2) ν ∧ (∀ k t, ∫ e, X k t e ∂ν = 0) ∧
          ∀ p q : (_ : ι) × ℝ≥0, cov[X p.1 p.2, X q.1 q.2; ν] = clockCov (fun _ ↦ ∞) p q := by
  classical
  obtain ⟨Ω₀, m₀, P₀, B, hP₀, hBm, -, hBc, hB⟩ := Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous 1
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  have hp : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  have hm (t : ℝ≥0) : Measurable fun ω ↦ B t ω 0 := hp.measurable.comp (hBm t)
  let ν : Measure (ℕ → Ω₀) := Measure.infinitePi fun _ ↦ P₀
  have hpre (k : ι) : IsPreBrownianReal (fun t (e : ℕ → Ω₀) ↦ B t (e (f k)) 0) ν :=
    ⟨fun I ↦ ((hB.isBrownianReal 0).toIsPreBrownianReal.hasLaw I).comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P₀) (f k)).hasLaw⟩
  have hind : iIndepFun (fun (k : ι) (e : ℕ → Ω₀) (t : ℝ≥0) ↦ B t (e (f k)) 0) ν :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ P₀) (X := fun _ x (t : ℝ≥0) ↦ B t x 0)
      fun _ ↦ measurable_pi_iff.2 hm).precomp hf
  refine ⟨ℕ → Ω₀, inferInstance, ν, fun k t e ↦ B t (e (f k)) 0, inferInstance,
    fun k t ↦ (hm t).comp (measurable_pi_apply _), fun k e ↦ hp.comp (hBc _), ⟨fun I ↦ ?_⟩,
    fun k t ↦ (hpre k).integral_eval t, ?_⟩
  · let J : Finset ℝ≥0 := I.image Sigma.snd
    let K : Finset ι := I.image Sigma.fst
    have h1 : HasGaussianLaw (fun e (k : K) ↦ J.restrict fun t ↦ B t (e (f k)) 0) ν :=
      iIndepFun.hasGaussianLaw (fun k ↦ (hpre k).isGaussianProcess.hasGaussianLaw J)
        ((hind.precomp Subtype.val_injective).comp (fun _ ↦ J.restrict) fun _ ↦ Finset.measurable_restrict J)
    let L : (K → J → ℝ) →L[ℝ] (I → ℝ) :=
      { toFun x p := x ⟨p.1.1, Finset.mem_image_of_mem _ p.2⟩ ⟨p.1.2, Finset.mem_image_of_mem _ p.2⟩
        map_add' x y := by ext; simp
        map_smul' c x := by ext; simp }
    exact h1.map L
  · rintro ⟨k, s⟩ ⟨l, t⟩
    by_cases h : k = l
    · subst h
      exact ((hpre k).covariance_eval s t).trans (clockCov_top k s t).symm
    · have h1 := ((hind.indepFun h).comp (measurable_pi_apply s) (measurable_pi_apply t)).covariance_eq_zero
        ((hpre k).isGaussianProcess.hasGaussianLaw_eval s).memLp_two ((hpre l).isGaussianProcess.hasGaussianLaw_eval t).memLp_two
      exact Eq.trans h1 (by simp [clockCov, h])

/-- The characteristic function of the part of the independent Brownian motions `X k` after the
times `r k`. -/
private lemma integral_exp_increment {ι E : Type*} {mE : MeasurableSpace E} {ν : Measure E} [IsProbabilityMeasure ν]
    {X : ι → ℝ≥0 → E → ℝ} (hX : IsGaussianProcess (fun p : (_ : ι) × ℝ≥0 ↦ X p.1 p.2) ν) (hX0 : ∀ k t, ∫ e, X k t e ∂ν = 0)
    (hXc : ∀ p q : (_ : ι) × ℝ≥0, cov[X p.1 p.2, X q.1 q.2; ν] = clockCov (fun _ ↦ ∞) p q)
    (r : ι → ℝ≥0∞) (J : Finset ((_ : ι) × ℝ≥0)) (c : (_ : ι) × ℝ≥0 → ℝ) :
    ∫ e, Complex.exp (Complex.I * (∑ p ∈ J, c p * (X p.1 p.2 e - X p.1 (min (p.2 : ℝ≥0∞) (r p.1)).toNNReal e) : ℝ)) ∂ν =
      Complex.exp (-(1 / 2) * (∑ p ∈ J, ∑ q ∈ J, c p * c q * (clockCov (fun _ ↦ ∞) p q - clockCov r p q) : ℝ)) := by
  classical
  let T (p : (_ : ι) × ℝ≥0) : (_ : ι) × ℝ≥0 := ⟨p.1, (min (p.2 : ℝ≥0∞) (r p.1)).toNNReal⟩
  let Y (p : (_ : ι) × ℝ≥0) (e : E) : ℝ := X p.1 p.2 e - X (T p).1 (T p).2 e
  have hL (p : (_ : ι) × ℝ≥0) : MemLp (X p.1 p.2) 2 ν := (hX.hasGaussianLaw_eval p).memLp_two
  have hY (p : (_ : ι) × ℝ≥0) : MemLp (Y p) 2 ν := (hL p).sub (hL (T p))
  have hYG : IsGaussianProcess Y ν := hX.of_isGaussianProcess fun p ↦ ⟨{p, T p},
    { toFun x := x ⟨p, by simp⟩ - x ⟨T p, by simp⟩
      map_add' x y := by simp; ring
      map_smul' c x := by simp; ring }, fun ω ↦ by simp [Y]⟩
  have hYc (p q : (_ : ι) × ℝ≥0) : cov[Y p, Y q; ν] = clockCov (fun _ ↦ ∞) p q - clockCov r p q := by
    rw [covariance_fun_sub_fun_sub (hL p) (hL (T p)) (hL q) (hL (T q))]
    have h1 := clockCov_increment r p q
    have h2 := hXc p q
    have h3 := hXc p (T q)
    have h4 := hXc (T p) q
    have h5 := hXc (T p) (T q)
    simp only [T] at *
    linarith
  let Z (e : E) : ℝ := ∑ p ∈ J, c p * Y p e
  let L : (J → ℝ) →L[ℝ] ℝ := ∑ p : J, c p • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) p
  have hZG : HasGaussianLaw Z ν := by
    have h1 := (hYG.hasGaussianLaw J).map_fun L
    have h2 : (fun e ↦ L (J.restrict (Y · e))) = Z := by
      funext e
      simp only [L, Z, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Finset.restrict, smul_eq_mul]
      exact Finset.sum_coe_sort J fun p ↦ c p * Y p e
    rwa [h2] at h1
  have hZ0 : ∫ e, Z e ∂ν = 0 := by
    rw [integral_finsetSum _ fun p _ ↦ ((hY p).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [integral_const_mul, integral_sub ((hL p).integrable one_le_two) ((hL (T p)).integrable one_le_two), hX0, hX0]
    simp
  have hZv : Var[Z; ν] = ∑ p ∈ J, ∑ q ∈ J, c p * c q * (clockCov (fun _ ↦ ∞) p q - clockCov r p q) := by
    rw [variance_fun_sum' fun p _ ↦ (hY p).const_mul _]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, hYc, mul_assoc]
  have h1 : charFun (ν.map Z) 1 = charFun (gaussianReal 0 Var[Z; ν].toNNReal) 1 := by rw [hZG.map_eq_gaussianReal, hZ0]
  rw [charFun_gaussianReal, charFun_apply_real, integral_map hZG.aemeasurable (by fun_prop)] at h1
  rw [← hZv]
  refine Eq.trans (integral_congr_ae (.of_forall fun e ↦ ?_)) (h1.trans ?_)
  · simp only [Complex.ofReal_one, one_mul]
    rw [mul_comm]
  · congr 1
    have h2 : ((Var[Z; ν].toNNReal : ℝ≥0) : ℂ) = ((Var[Z; ν] : ℝ) : ℂ) :=
      congrArg (fun x : ℝ ↦ (x : ℂ)) (Real.coe_toNNReal _ (variance_nonneg _ _))
    rw [h2]
    push_cast
    ring

end Extension

section Knight

/-- [kallenberg2021], Proposition 19.8 (Knight): let `M k` be countably many strongly orthogonal
continuous local martingales, `0` at time `0`, with `Q k = [M k]`. On an extension of the
probability space there are independent real Brownian motions `B k` with `M k = B k ∘ [M k]` almost
surely, for every `k`. -/
theorem exists_iIndepFun_brownian_timeChange {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {ι : Type*} [Countable ι] {M Q : ι → ℝ≥0 → Ω → ℝ}
    (hM : ∀ k, IsContinuousLocalMartingale 𝓕 P (M k)) (hM0 : ∀ k, ∀ᵐ ω ∂P, M k 0 ω = 0)
    (hQ : ∀ k, IsCovariation 𝓕 P (M k) (M k) (Q k)) (horth : IsStronglyOrthogonal 𝓕 P M) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (B : ι → ℝ≥0 → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ k, IsBrownianReal (B k) P') ∧
        iIndepFun (fun k ω t ↦ B k t ω) P' ∧ ∀ k, ∀ᵐ ω ∂P', ∀ t, M k t (π ω) = B k (Q k t (π ω)).toNNReal ω := by
  choose hτ hQs W hWm hWc hWM hWs using fun k ↦ exists_real_timeChange h𝓕 (hM k) (hM0 k) (hQ k)
  choose C hC hCs using exists_covariation_stopped h𝓕 hM hQ horth hτ hQs
  choose ζ hζm hζ using fun k ↦ exists_measurable_ae_eq_terminalValue (𝓕 := 𝓕) (P := P)
    (stronglyAdapted_of_isCovariation (hM k).stronglyAdapted (hM k).stronglyAdapted (hQ k)).adapted
    ((isCovariation_self_monotone h𝓕 (hM k)).1 _ (hQ k))
  obtain ⟨E, mE, ν, X, hν, hXm, hXc, hXG, hX0, hXcov⟩ := exists_indep_brownian_countable ι
  have hfst : QuasiMeasurePreserving (Prod.fst : Ω × E → Ω) (P.prod ν) P := measurePreserving_fst.quasiMeasurePreserving
  let B (k : ι) (t : ℝ≥0) (p : Ω × E) : ℝ := W k t p.1 + (X k t p.2 - X k (min (t : ℝ≥0∞) (ζ k p.1)).toNNReal p.2)
  have hBm (k : ι) (t : ℝ≥0) : Measurable (B k t) := by
    have h1 : Measurable (Function.uncurry (X k)) :=
      (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (hXc k) fun t ↦ (hXm k t).stronglyMeasurable).measurable
    exact ((hWm k t).comp measurable_fst).add (((hXm k t).comp measurable_snd).sub (h1.comp
      ((measurable_const.min ((hζm k).comp measurable_fst)).ennreal_toNNReal.prodMk measurable_snd)))
  have hG : IsConditionallyCenteredGaussian ⊥ (fun p : (_ : ι) × ℝ≥0 ↦ B p.1 p.2) (fun p q _ ↦ clockCov (fun _ ↦ ∞) p q)
      (P.prod ν) := by
    refine ⟨fun p ↦ (hBm p.1 p.2).aemeasurable, fun J c ↦ ?_⟩
    rw [condExp_bot]
    refine .of_forall fun _ ↦ ?_
    -- the martingale part, on `Ω`
    let ξ (ω : Ω) : ℝ := ∑ p ∈ J, c p * W p.1 p.2 ω
    let q (ω : Ω) : ℝ := ∑ p ∈ J, ∑ p' ∈ J, c p * c p' * clockCov (fun k ↦ ζ k ω) p p'
    let S : ℝ := ∑ p ∈ J, ∑ p' ∈ J, c p * c p' * clockCov (fun _ ↦ ∞) p p'
    have hN (p : (_ : ι) × ℝ≥0) := isContinuousLocalMartingale_stoppedProcess h𝓕 (hM p.1) (hτ p.1 p.2)
    have h1 : ∫ ω, Complex.exp (Complex.I * ξ ω + q ω / 2) ∂P = 1 := by
      refine integral_exp_terminal_eq_one_of_bounded (C := ∑ p ∈ J, ∑ p' ∈ J, |c p * c p'| * p.2) h𝓕
        (isContinuousLocalMartingale_finsetSum h𝓕 hN J c) ?_ (isCovariation_finsetSum_self h𝓕 hN hC J c) ?_ ?_ fun ω ↦ ?_
      · filter_upwards [(Finset.eventually_all J).2 fun p _ ↦ hM0 p.1] with ω h
        exact Finset.sum_eq_zero fun p hp ↦ by rw [stoppedProcess_zero_time, h p hp, mul_zero]
      · filter_upwards [(Finset.eventually_all J).2 fun p _ ↦ hWs p.1] with ω h
        exact tendsto_finsetSum _ fun p hp ↦ (h p hp p.2).const_mul _
      · filter_upwards [(Finset.eventually_all J).2 fun p _ ↦ (Finset.eventually_all J).2 fun p' _ ↦ hCs p p',
          (Finset.eventually_all J).2 fun p _ ↦ hζ p.1] with ω h h'
        refine tendsto_finsetSum _ fun p hp ↦ tendsto_finsetSum _ fun p' hp' ↦ ?_
        have e : clockCov (fun k ↦ ζ k ω) p p' = clockCov (fun k ↦ terminalValue (Q k) ω) p p' := by
          simp only [clockCov, h' p hp]
        rw [e]
        exact (h p hp p' hp').const_mul _
      · refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun p' _ ↦ (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_clockCov_le _ _ _) (abs_nonneg _)
    -- integration in the second variable
    have hm : Measurable fun x : Ω × E ↦ ∑ p ∈ J, c p * B p.1 p.2 x :=
      Finset.measurable_fun_sum _ fun p _ ↦ (hBm p.1 p.2).const_mul _
    have hi : Integrable (fun x : Ω × E ↦ Complex.exp (Complex.I * (∑ p ∈ J, c p * B p.1 p.2 x : ℝ))) (P.prod ν) :=
      Integrable.of_bound ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * x)).measurable.comp
        hm).aestronglyMeasurable 1 (.of_forall fun x ↦ by rw [Complex.norm_exp_I_mul_ofReal])
    have h2 (ω : Ω) : ∫ e, Complex.exp (Complex.I * (∑ p ∈ J, c p * B p.1 p.2 (ω, e) : ℝ)) ∂ν =
        Complex.exp (-(1 / 2) * S) * Complex.exp (Complex.I * ξ ω + q ω / 2) := by
      have e1 (e : E) : Complex.exp (Complex.I * (∑ p ∈ J, c p * B p.1 p.2 (ω, e) : ℝ)) = Complex.exp (Complex.I * ξ ω) *
          Complex.exp (Complex.I *
            (∑ p ∈ J, c p * (X p.1 p.2 e - X p.1 (min (p.2 : ℝ≥0∞) (ζ p.1 ω)).toNNReal e) : ℝ)) := by
        rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, ← Finset.sum_add_distrib]
        simp only [B, mul_add]
      simp only [e1]
      rw [integral_const_mul, integral_exp_increment hXG hX0 hXcov (fun k ↦ ζ k ω), ← Complex.exp_add, ← Complex.exp_add]
      have e2 : ∑ p ∈ J, ∑ p' ∈ J, c p * c p' * (clockCov (fun _ ↦ ∞) p p' - clockCov (fun k ↦ ζ k ω) p p') = S - q ω := by
        simp only [S, q, mul_sub, Finset.sum_sub_distrib]
      rw [e2]
      congr 1
      push_cast
      ring
    beta_reduce
    rw [integral_prod _ hi]
    simp only [h2]
    rw [integral_const_mul, h1, mul_one]
  obtain ⟨hpre, hind⟩ := brownianFamily_of_isConditionallyCenteredGaussian bot_le hG
  refine ⟨Ω × E, inferInstance, P.prod ν, Prod.fst, B, inferInstance, measurePreserving_fst, ?_, fun k ↦ ⟨hpre k, ?_⟩, hind,
    fun k ↦ ?_⟩
  · have : Nonempty E := nonempty_of_isProbabilityMeasure ν
    exact Prod.fst_surjective
  · filter_upwards [hfst.ae (hWc k)] with p hp
    refine hp.add ((hXc k p.2).sub ((hXc k p.2).comp ?_))
    exact ENNReal.continuousOn_toNNReal.comp_continuous (ENNReal.continuous_coe.min continuous_const) fun t ↦
      ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
  · filter_upwards [hfst.ae (hWM k), hfst.ae (hζ k)] with p h1 h2 t
    have hle : ((Q k t p.1).toNNReal : ℝ≥0∞) ≤ ζ k p.1 := by
      rw [h2]
      exact le_iSup (fun u ↦ ENNReal.ofReal (Q k u p.1)) t
    simp only [B, min_eq_left hle, ENNReal.toNNReal_coe, sub_self, add_zero]
    exact h1 t

/-- [kallenberg2021], Proposition 19.8 when `[M k]_∞ = ∞` almost surely for every `k`: the Brownian
motions exist on the given space. The index set is arbitrary. -/
theorem exists_iIndepFun_brownian_timeChange_of_terminalValue_eq_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {ι : Type*}
    {M Q : ι → ℝ≥0 → Ω → ℝ} (hM : ∀ k, IsContinuousLocalMartingale 𝓕 P (M k)) (hM0 : ∀ k, ∀ᵐ ω ∂P, M k 0 ω = 0)
    (hQ : ∀ k, IsCovariation 𝓕 P (M k) (M k) (Q k)) (horth : IsStronglyOrthogonal 𝓕 P M)
    (htop : ∀ k, ∀ᵐ ω ∂P, terminalValue (Q k) ω = ∞) :
    ∃ B : ι → ℝ≥0 → Ω → ℝ, (∀ k, IsBrownianReal (B k) P) ∧ iIndepFun (fun k ω t ↦ B k t ω) P ∧
      ∀ k, ∀ᵐ ω ∂P, ∀ t, M k t ω = B k (Q k t ω).toNNReal ω := by
  choose hτ hQs W hWm hWc hWM hWs using fun k ↦ exists_real_timeChange h𝓕 (hM k) (hM0 k) (hQ k)
  choose C hC hCs using exists_covariation_stopped h𝓕 hM hQ horth hτ hQs
  obtain ⟨hpre, hind⟩ := brownianFamily_of_isConditionallyCenteredGaussian (𝓕.le 0)
    (isConditionallyCenteredGaussian_of_tendsto (X := fun p : (_ : ι) × ℝ≥0 ↦ W p.1 p.2) h𝓕
      (fun p ↦ isContinuousLocalMartingale_stoppedProcess h𝓕 (hM p.1) (hτ p.1 p.2))
      (fun p ↦ (hM0 p.1).mono fun ω h ↦ by rw [stoppedProcess_zero_time, h]) hC (fun _ _ ↦ measurable_const)
      (fun p q ↦ by
        filter_upwards [hCs p q, htop p.1] with ω h1 h2
        simpa only [clockCov, h2] using h1)
      fun p ↦ (hWs p.1).mono fun ω h ↦ h p.2)
  exact ⟨W, fun k ↦ ⟨hpre k, hWc k⟩, hind, hWM⟩

end Knight

end Kallenberg.Internal.BrownianCalculus
