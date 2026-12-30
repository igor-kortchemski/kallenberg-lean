/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.BrownianCalculus.Covariation
public import Kallenberg.Internal.BrownianCalculus.ComplexMartingales
public import Kallenberg.Internal.BrownianCalculus.IntegralCovariation
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.StochasticCalculus.Ito
public import Kallenberg.StochasticCalculus.SemimartingaleIntegral
public import Kallenberg.Internal.StochasticCalculus.CovariationStopping

/-! # Auxiliary results

The complex exponential of a local martingale; convergence where the bracket is finite.

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.TimeChange`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- If a path never reaches `c`, its first entry time in `{c ≤ Y}` is `⊤`. -/
private lemma debut_eq_top_of_forall_lt {Y : ℝ≥0 → Ω → ℝ} {c : ℝ} {ω : Ω}
    (h : ∀ t : ℝ≥0, Y t ω < c) :
    debut {p : ℝ≥0 × Ω | c ≤ Y p.1 p.2} ω = ⊤ := by
  have hempty : ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) ''
      {t | (t, ω) ∈ {p : ℝ≥0 × Ω | c ≤ Y p.1 p.2}}) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro _ ⟨t, ht, _⟩
    exact not_le.2 (h t) ht
  unfold debut
  rw [hempty, WithTop.sInf_empty]

/-- [kallenberg2021], Lemma 19.1: if `M` is a real continuous local martingale and `Q = [M]`, then
almost surely on `{terminalValue Q < ∞}` the path `M` has a finite limit as `t → ∞`. -/
theorem ae_tendsto_of_terminalValue_lt_top (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hQ : IsCovariation 𝓕 P M M Q) :
    ∀ᵐ ω ∂P, terminalValue Q ω < ⊤ → ∃ l : ℝ, Tendsto (fun t : ℝ≥0 ↦ M t ω) atTop (𝓝 l) := by
  let Q₀ : ℝ≥0 → Ω → ℝ := covariation 𝓕 P M M
  have hQ₀_cov : IsCovariation 𝓕 P M M Q₀ := (isCovariation_covariation h𝓕 hM hM).1
  have hQ_ind : Indistinguishable P Q Q₀ := (isCovariation_covariation h𝓕 hM hM).2 Q hQ
  have hQ₀_cont : ∀ ω, Continuous fun t ↦ Q₀ t ω := fun ω ↦ (covariation_regular M M ω).1
  have hQ₀_zero : ∀ ω, Q₀ 0 ω = 0 := fun ω ↦ (covariation_regular M M ω).2.1
  have hQ₀_ad : StronglyAdapted 𝓕 Q₀ :=
    stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hQ₀_cov
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ debut {p : ℝ≥0 × Ω | (n : ℝ) ≤ Q₀ p.1 p.2}
  have hτ : ∀ n, IsStoppingTime 𝓕 (τ n) := fun n ↦
    isStoppingTime_firstLevel h𝓕 hQ₀_ad hQ₀_cont (n : ℝ)
  have hconv_n : ∀ n : ℕ, ∀ᵐ ω ∂P,
      terminalValue Q₀ ω < (n : ℝ≥0∞) → ∃ l : ℝ, Tendsto (fun t : ℝ≥0 ↦ M t ω) atTop (𝓝 l) := by
    intro n
    let N : ℝ≥0 → Ω → ℝ :=
      fun t ω ↦ stoppedProcess M (τ n) t ω - stoppedProcess M (τ n) 0 ω
    have hMτ : IsContinuousLocalMartingale 𝓕 P (stoppedProcess M (τ n)) :=
      isContinuousLocalMartingale_stoppedProcess h𝓕 hM (hτ n)
    have hN_lm : IsContinuousLocalMartingale 𝓕 P N :=
      Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.sub_initial hMτ
    have hN_zero : ∀ᵐ ω ∂P, N 0 ω = 0 := .of_forall fun ω => by simp [N]
    have hN_cov : IsCovariation 𝓕 P N N (stoppedProcess Q₀ (τ n)) := by
      have hst := (isCovariation_stoppedProcess h𝓕 hM hM hQ₀_cov (hτ n)).2
      exact (isCovariation_sub_initial_iff h𝓕 hMτ hMτ).2.mp hst
    have hbound : ∀ ω t, stoppedProcess Q₀ (τ n) t ω ≤ (n : ℝ) := fun ω t ↦
      stoppedProcess_firstLevel_le (hQ₀_cont ω) (by rw [hQ₀_zero ω]; exact Nat.cast_nonneg n) t
    have hterm_le : ∀ ω, terminalValue (stoppedProcess Q₀ (τ n)) ω ≤ (n : ℝ≥0∞) := by
      intro ω
      refine iSup_le fun t ↦ ?_
      calc ENNReal.ofReal (stoppedProcess Q₀ (τ n) t ω)
          ≤ ENNReal.ofReal (n : ℝ) := ENNReal.ofReal_le_ofReal (hbound ω t)
        _ = (n : ℝ≥0∞) := by simp
    have hint : ∫⁻ ω, terminalValue (stoppedProcess Q₀ (τ n)) ω ∂P < ⊤ := by
      calc ∫⁻ ω, terminalValue (stoppedProcess Q₀ (τ n)) ω ∂P
          ≤ ∫⁻ _ : Ω, (n : ℝ≥0∞) ∂P := lintegral_mono hterm_le
        _ = (n : ℝ≥0∞) := by simp
        _ < ⊤ := ENNReal.coe_lt_top
    have hN_L2 : IsL2BoundedContinuousMartingale 𝓕 P N :=
      isL2BoundedContinuousMartingale_of_lintegral_covariation h𝓕 hN_lm hN_zero hN_cov hint
    obtain ⟨ξ, -, hξ_ae, -, -, -, -⟩ := exists_terminal_of_isL2BoundedContinuousMartingale hN_L2
    filter_upwards [hξ_ae] with ω hω hfin
    have hQlt : ∀ t : ℝ≥0, Q₀ t ω < (n : ℝ) := by
      intro t
      by_contra hnot
      have hge : (n : ℝ) ≤ Q₀ t ω := le_of_not_gt hnot
      have h1 : (n : ℝ≥0∞) ≤ ENNReal.ofReal (Q₀ t ω) := by
        rw [← ENNReal.ofReal_natCast n]
        exact ENNReal.ofReal_le_ofReal hge
      have h2 : ENNReal.ofReal (Q₀ t ω) ≤ terminalValue Q₀ ω :=
        le_iSup (fun s => ENNReal.ofReal (Q₀ s ω)) t
      exact not_lt_of_ge (h1.trans h2) hfin
    have hτtop : τ n ω = ⊤ := debut_eq_top_of_forall_lt (Y := Q₀) (c := (n : ℝ)) hQlt
    have hMeq : ∀ t : ℝ≥0, stoppedProcess M (τ n) t ω = M t ω := by
      intro t
      show M (min (t : WithTop ℝ≥0) (τ n ω)).untopA ω = M t ω
      rw [hτtop, untopA_min_top]
    have hNlim : Tendsto (fun t : ℝ≥0 ↦ M t ω - M 0 ω) atTop (𝓝 (ξ ω)) := by
      simpa [N, hMeq] using hω
    refine ⟨ξ ω + M 0 ω, ?_⟩
    have hsum := hNlim.add (tendsto_const_nhds (x := M 0 ω))
    simpa [sub_add_cancel] using hsum
  have hconv_all : ∀ᵐ ω ∂P, ∀ n : ℕ,
      terminalValue Q₀ ω < (n : ℝ≥0∞) → ∃ l : ℝ, Tendsto (fun t : ℝ≥0 ↦ M t ω) atTop (𝓝 l) :=
    ae_all_iff.mpr hconv_n
  filter_upwards [hconv_all, hQ_ind] with ω hconv hQeq hfin
  have hterm_eq : terminalValue Q ω = terminalValue Q₀ ω := by
    simp only [terminalValue]
    exact iSup_congr fun t => by rw [hQeq t]
  rw [hterm_eq] at hfin
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hfin.ne
  exact hconv n hn

/-- The difference of two real continuous local martingales converges on `{terminalValue Q < ∞}`
when `Q = [M - N]`. -/
theorem ae_tendsto_of_terminalValue_lt_top_sub (h𝓕 : 𝓕.IsCompleteFor P) {M N Q : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hQ : IsCovariation 𝓕 P (fun t ω ↦ M t ω - N t ω) (fun t ω ↦ M t ω - N t ω) Q) :
    ∀ᵐ ω ∂P, terminalValue Q ω < ⊤ →
      ∃ l : ℝ, Tendsto (fun t : ℝ≥0 ↦ M t ω - N t ω) atTop (𝓝 l) := by
  have hMN : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ M t ω - N t ω) := by
    refine ⟨IsLocalMartingale.sub h𝓕 hM.toIsLocalMartingale hN.toIsLocalMartingale
      (hM.continuous.mono fun ω h ↦ h.isRightContinuous)
      (hN.continuous.mono fun ω h ↦ h.isRightContinuous), ?_⟩
    filter_upwards [hM.continuous, hN.continuous] with ω h1 h2
    exact h1.sub h2
  exact ae_tendsto_of_terminalValue_lt_top h𝓕 hMN hQ

/-- A complex-valued process whose real and imaginary parts are continuous local martingales is a
continuous local martingale. -/
private lemma isContinuousLocalMartingale_complex_of_re_im (h𝓕 : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → ℂ}
    (hre : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ (Z t ω).re)
    (him : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ (Z t ω).im) :
    IsContinuousLocalMartingale 𝓕 P Z :=
  isContinuousLocalMartingale_of_re_im h𝓕
    (stronglyAdapted_complex_of_re_im hre.stronglyAdapted him.stronglyAdapted) hre him

/-- [kallenberg2021], Lemma 19.1: for a real continuous local martingale `M` with `M 0 = 0` and
`Q = [M]`, the process `Z = exp (i M + [M] / 2)` is a complex continuous local martingale, and
`Z = 1 + i (Z · M)` almost surely, at all times together. -/
theorem isContinuousLocalMartingale_complexExponential (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (hQ : IsCovariation 𝓕 P M M Q) :
    IsContinuousLocalMartingale 𝓕 P (complexExponential M Q) ∧
      ∃ J : ℝ≥0 → Ω → ℂ, IsComplexIntegral 𝓕 P (fun t ω ↦ (M t ω : ℂ)) (complexExponential M Q) J ∧
        Indistinguishable P (complexExponential M Q) fun t ω ↦ 1 + Complex.I * J t ω := by
  classical
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ Q t ω / 2
  let Y : ℝ≥0 → Ω → ℂ := fun t ω ↦ (X t ω : ℂ) + (M t ω : ℂ) * Complex.I
  let E : ℝ≥0 → Ω → ℂ := complexExponential M Q
  let EY : ℝ≥0 → Ω → ℂ := fun t ω ↦ Complex.exp (Y t ω)
  let U : ℝ≥0 → Ω → ℝ := fun t ω ↦ (EY t ω).re
  let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ (EY t ω).im
  have hEY : E = EY := by
    funext t ω
    simp only [E, EY, complexExponential, Y, X]
    push_cast
    ring_nf
  have hQstrong : StronglyAdapted 𝓕 Q :=
    stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hQ
  have hXstrong : StronglyAdapted 𝓕 X := by
    intro t
    have h := (hQstrong t).const_mul (1 / 2 : ℝ)
    simpa [X, div_eq_mul_inv, mul_comm] using h
  have hEstrong : StronglyAdapted 𝓕 E := by
    intro t
    have hfun : E t = fun ω ↦ Complex.exp (Complex.I * (M t ω : ℂ) + (Q t ω : ℂ) / 2) := by
      funext ω
      rfl
    rw [hfun]
    have hcM : Continuous fun x : ℝ ↦ Complex.I * (x : ℂ) :=
      continuous_const.mul Complex.continuous_ofReal
    have hcQ : Continuous fun x : ℝ ↦ (x : ℂ) / 2 :=
      Complex.continuous_ofReal.div_const (2 : ℂ)
    have hlin : StronglyMeasurable[𝓕 t]
        (fun ω ↦ Complex.I * (M t ω : ℂ) + (Q t ω : ℂ) / 2) :=
      (hcM.comp_stronglyMeasurable (hM.stronglyAdapted t)).add
        (hcQ.comp_stronglyMeasurable (hQstrong t))
    exact Complex.continuous_exp.comp_stronglyMeasurable hlin
  have hEcont : ∀ᵐ ω ∂P, Continuous fun t ↦ E t ω := by
    filter_upwards [hM.continuous, hQ.continuous] with ω hMω hQω
    show Continuous fun t : ℝ≥0 ↦
      Complex.exp (Complex.I * (M t ω : ℂ) + (Q t ω : ℂ) / 2)
    have hlin : Continuous fun t : ℝ≥0 ↦
        Complex.I * (M t ω : ℂ) + (Q t ω : ℂ) / 2 :=
      (continuous_const.mul (Complex.continuous_ofReal.comp hMω)).add
        ((Complex.continuous_ofReal.comp hQω).div_const (2 : ℂ))
    exact Complex.continuous_exp.comp hlin
  have hEYstrong : StronglyAdapted 𝓕 EY := by
    rw [← hEY]
    exact hEstrong
  have hEYcont : ∀ᵐ ω ∂P, Continuous fun t ↦ EY t ω := by
    filter_upwards [hEcont] with ω hω
    simpa [hEY] using hω
  have hEYad : Adapted 𝓕 EY := hEYstrong.adapted
  have hUad : Adapted 𝓕 U := fun t ↦ Complex.continuous_re.measurable.comp (hEYad t)
  have hVad : Adapted 𝓕 V := fun t ↦ Complex.continuous_im.measurable.comp (hEYad t)
  have hUc : ∀ᵐ ω ∂P, Continuous fun t ↦ U t ω :=
    hEYcont.mono fun ω h ↦ Complex.continuous_re.comp h
  have hVc : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω :=
    hEYcont.mono fun ω h ↦ Complex.continuous_im.comp h
  have hzero_lm : IsContinuousLocalMartingale 𝓕 P (fun _ _ ↦ (0 : ℝ)) :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const).1
  have hzero_dec : IsContinuousSemimartingaleDecomposition 𝓕 P (fun _ _ ↦ (0 : ℝ)) 0 0 :=
    isContinuousSemimartingaleDecomposition_self hzero_lm
  have hMdec : IsContinuousSemimartingaleDecomposition 𝓕 P M M 0 :=
    isContinuousSemimartingaleDecomposition_self hM
  have hXdec : IsContinuousSemimartingaleDecomposition 𝓕 P X 0 X :=
    { adapted := hXstrong.adapted
      isContinuousLocalMartingale := hzero_lm
      adapted_variation := hXstrong.adapted
      continuous_variation := hQ.continuous.mono fun ω h ↦ by
        simpa [X] using h.div_const (2 : ℝ)
      zero_variation := hQ.zero.mono fun ω h ↦ by simp [X, h]
      hasLocallyFiniteVariation := by
        simpa [X, div_eq_mul_inv, mul_comm] using
          hasLocallyFiniteVariation_const_mul (P := P) hQ.hasLocallyFiniteVariation (1 / 2 : ℝ)
      indistinguishable := .of_forall fun ω t ↦ by simp [X] }
  have hMsm : IsContinuousSemimartingale 𝓕 P M := ⟨M, 0, hMdec⟩
  have hXsm : IsContinuousSemimartingale 𝓕 P X := ⟨0, X, hXdec⟩
  have hzero_sm : IsContinuousSemimartingale 𝓕 P (fun _ _ ↦ (0 : ℝ)) :=
    ⟨0, 0, hzero_dec⟩
  have hYsm : IsComplexContinuousSemimartingale 𝓕 P Y := by
    refine ⟨?_, ?_⟩
    · simpa [Y] using hXsm
    · simpa [Y] using hMsm
  have hMcs : IsComplexContinuousSemimartingale 𝓕 P (fun t ω ↦ (M t ω : ℂ)) := by
    refine ⟨?_, ?_⟩
    · simpa using hMsm
    · simpa using hzero_sm
  have hitoh := complex_ito_formula h𝓕 (isOpen_univ : IsOpen (Set.univ : Set ℂ))
    analyticOnNhd_cexp hYsm (by filter_upwards with ω t; exact Set.mem_univ _)
  obtain ⟨I, C, JC, hI0, hC, hJC0⟩ := hitoh.1
  have hI : IsComplexIntegral 𝓕 P Y (fun t ω ↦ Complex.exp (Y t ω)) I := by
    simpa only [Complex.deriv_exp] using hI0
  have hJC : IsComplexIntegral 𝓕 P C (fun t ω ↦ Complex.exp (Y t ω)) JC := by
    simpa only [Complex.deriv_exp] using hJC0
  have hIto : Indistinguishable P (fun t ω ↦ Complex.exp (Y t ω))
      (fun t ω ↦ Complex.exp (Y 0 ω) + I t ω + 1 / 2 * JC t ω) := by
    have h := hitoh.2 I C JC hI0 hC hJC0
    simpa only [Complex.deriv_exp] using h
  obtain ⟨J, hJ⟩ := isComplexIntegral_of_continuous h𝓕 hMcs hUad hVad hEYcont
  have hJ_E : IsComplexIntegral 𝓕 P (fun t ω ↦ (M t ω : ℂ)) (complexExponential M Q) J := by
    rw [← hEY] at hJ
    exact hJ
  obtain ⟨I₁, I₂, I₃, I₄, hI₁, hI₂, hI₃, hI₄, hIind⟩ := hI
  obtain ⟨J₁, J₂, J₃, J₄, hJ₁, hJ₂, hJ₃, hJ₄, hJind⟩ := hJ
  obtain ⟨K₁, K₂, K₃, K₄, hK₁, hK₂, hK₃, hK₄, hKind⟩ := hJC
  have hI₁' : IsSemimartingaleIntegral 𝓕 P X U I₁ := by simpa [Y, U, EY] using hI₁
  have hI₂' : IsSemimartingaleIntegral 𝓕 P M V I₂ := by simpa [Y, V, EY] using hI₂
  have hI₃' : IsSemimartingaleIntegral 𝓕 P M U I₃ := by simpa [Y, U, EY] using hI₃
  have hI₄' : IsSemimartingaleIntegral 𝓕 P X V I₄ := by simpa [Y, V, EY] using hI₄
  have hJ₁' : IsSemimartingaleIntegral 𝓕 P M U J₁ := by simpa [U, EY] using hJ₁
  have hJ₂' : IsSemimartingaleIntegral 𝓕 P (fun _ _ ↦ (0 : ℝ)) V J₂ := by simpa [V, EY] using hJ₂
  have hJ₃' : IsSemimartingaleIntegral 𝓕 P (fun _ _ ↦ (0 : ℝ)) U J₃ := by simpa [U, EY] using hJ₃
  have hJ₄' : IsSemimartingaleIntegral 𝓕 P M V J₄ := by simpa [V, EY] using hJ₄
  have hI₂J₄ : Indistinguishable P I₂ J₄ := isSemimartingaleIntegral_unique h𝓕 hI₂' hJ₄'
  have hI₃J₁ : Indistinguishable P I₃ J₁ := isSemimartingaleIntegral_unique h𝓕 hI₃' hJ₁'
  have hzeroIntU : IsSemimartingaleIntegral 𝓕 P (fun _ _ ↦ (0 : ℝ)) U (fun _ _ ↦ (0 : ℝ)) := by
    have hlin := IsSemimartingaleIntegral.linear_integrator h𝓕 hUad hUc hJ₁' hJ₁' 0 0
    exact IsSemimartingaleIntegral.congr h𝓕 hlin
      (.of_forall fun ω t ↦ by ring) (.of_forall fun ω t ↦ by ring)
  have hzeroIntV : IsSemimartingaleIntegral 𝓕 P (fun _ _ ↦ (0 : ℝ)) V (fun _ _ ↦ (0 : ℝ)) := by
    have hlin := IsSemimartingaleIntegral.linear_integrator h𝓕 hVad hVc hJ₄' hJ₄' 0 0
    exact IsSemimartingaleIntegral.congr h𝓕 hlin
      (.of_forall fun ω t ↦ by ring) (.of_forall fun ω t ↦ by ring)
  have h000 : IsCovariation 𝓕 P (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const).2.1
  have h00M : IsCovariation 𝓕 P (fun _ _ ↦ (0 : ℝ)) M (fun _ _ ↦ (0 : ℝ)) :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const).2.2 M hM
  have hXX : IsSemimartingaleCovariation 𝓕 P X X (fun _ _ ↦ 0) :=
    (isSemimartingaleCovariation_iff h𝓕 hXdec hXdec _).mpr h000
  have hMM : IsSemimartingaleCovariation 𝓕 P M M Q :=
    (isSemimartingaleCovariation_iff h𝓕 hMdec hMdec Q).mpr hQ
  have hXM : IsSemimartingaleCovariation 𝓕 P X M (fun _ _ ↦ 0) :=
    (isSemimartingaleCovariation_iff h𝓕 hXdec hMdec _).mpr h00M
  have hCind0 := (isComplexCovariation_self_iff h𝓕 hXX hMM hXM C).1.mp hC
  have hCind : Indistinguishable P C (fun t ω ↦ (-(Q t ω) : ℂ)) := by
    filter_upwards [hCind0] with ω hω t
    rw [hω t]
    simp
  have hCre0 : Indistinguishable P (fun t ω ↦ (C t ω).re) (fun t ω ↦ -Q t ω) := by
    filter_upwards [hCind] with ω hω t
    rw [hω t]
    simp
  have hCim0 : Indistinguishable P (fun t ω ↦ (C t ω).im) (fun _ _ ↦ (0 : ℝ)) := by
    filter_upwards [hCind] with ω hω t
    rw [hω t]
    simp
  have h0_CimV : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ (C t ω).im) V (fun _ _ ↦ (0 : ℝ)) :=
    IsSemimartingaleIntegral.congr h𝓕 hzeroIntV hCim0.symm (Indistinguishable.refl P _)
  have h0_CimU : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ (C t ω).im) U (fun _ _ ↦ (0 : ℝ)) :=
    IsSemimartingaleIntegral.congr h𝓕 hzeroIntU hCim0.symm (Indistinguishable.refl P _)
  have hJ₂_zero : Indistinguishable P J₂ (fun _ _ ↦ (0 : ℝ)) := by
    have hJ₂_0 : IsSemimartingaleIntegral 𝓕 P (fun _ _ ↦ (0 : ℝ)) V J₂ := by
      simpa [V, EY] using hJ₂
    have hJ₂_Cim : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ (C t ω).im) V J₂ :=
      IsSemimartingaleIntegral.congr h𝓕 hJ₂_0 hCim0.symm (Indistinguishable.refl P J₂)
    exact isSemimartingaleIntegral_unique h𝓕 hJ₂_Cim h0_CimV
  have hJ₃_zero : Indistinguishable P J₃ (fun _ _ ↦ (0 : ℝ)) := by
    have hJ₃_0 : IsSemimartingaleIntegral 𝓕 P (fun _ _ ↦ (0 : ℝ)) U J₃ := by
      simpa [U, EY] using hJ₃
    have hJ₃_Cim : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ (C t ω).im) U J₃ :=
      IsSemimartingaleIntegral.congr h𝓕 hJ₃_0 hCim0.symm (Indistinguishable.refl P J₃)
    exact isSemimartingaleIntegral_unique h𝓕 hJ₃_Cim h0_CimU
  have hK₂_zero : Indistinguishable P K₂ (fun _ _ ↦ (0 : ℝ)) :=
    isSemimartingaleIntegral_unique h𝓕 hK₂ h0_CimV
  have hK₃_zero : Indistinguishable P K₃ (fun _ _ ↦ (0 : ℝ)) :=
    isSemimartingaleIntegral_unique h𝓕 hK₃ h0_CimU
  have hK₁_eq : Indistinguishable P K₁ (fun t ω ↦ -2 * I₁ t ω) := by
    have hlin := IsSemimartingaleIntegral.linear_integrator h𝓕 hUad hUc hI₁' hI₁' (-2) 0
    have hlinQ : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ -Q t ω) U
        (fun t ω ↦ -2 * I₁ t ω) := by
      refine IsSemimartingaleIntegral.congr h𝓕 hlin ?_ ?_
      · refine .of_forall fun ω t => ?_
        dsimp [X]
        ring
      · exact .of_forall fun ω t => by ring
    have hK₁t : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ (C t ω).re) U
        (fun t ω ↦ -2 * I₁ t ω) :=
      IsSemimartingaleIntegral.congr h𝓕 hlinQ hCre0.symm (Indistinguishable.refl P _)
    exact isSemimartingaleIntegral_unique h𝓕 hK₁ hK₁t
  have hK₄_eq : Indistinguishable P K₄ (fun t ω ↦ -2 * I₄ t ω) := by
    have hlin := IsSemimartingaleIntegral.linear_integrator h𝓕 hVad hVc hI₄' hI₄' (-2) 0
    have hlinQ : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ -Q t ω) V
        (fun t ω ↦ -2 * I₄ t ω) := by
      refine IsSemimartingaleIntegral.congr h𝓕 hlin ?_ ?_
      · refine .of_forall fun ω t => ?_
        dsimp [X]
        ring
      · exact .of_forall fun ω t => by ring
    have hK₄t : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ (C t ω).re) V
        (fun t ω ↦ -2 * I₄ t ω) :=
      IsSemimartingaleIntegral.congr h𝓕 hlinQ hCre0.symm (Indistinguishable.refl P _)
    exact isSemimartingaleIntegral_unique h𝓕 hK₄ hK₄t
  have hinit : ∀ᵐ ω ∂P, Complex.exp (Y 0 ω) = 1 := by
    filter_upwards [hM0, hQ.zero] with ω hM0ω hQ0ω
    have hY0 : Y 0 ω = 0 := by
      simp [Y, X, hM0ω, hQ0ω]
    rw [hY0, Complex.exp_zero]
  have hfinal : Indistinguishable P E (fun t ω ↦ 1 + Complex.I * J t ω) := by
    have hItoE : Indistinguishable P E
        (fun t ω ↦ Complex.exp (Y 0 ω) + I t ω + 1 / 2 * JC t ω) := by
      rw [hEY]
      exact hIto
    filter_upwards [hItoE, hIind, hKind, hJind, hI₂J₄, hI₃J₁, hJ₂_zero, hJ₃_zero,
      hK₁_eq, hK₂_zero, hK₃_zero, hK₄_eq, hinit] with
      ω hItoω hIω hKω hJω h24ω h31ω hJ2ω hJ3ω hK1ω hK2ω hK3ω hK4ω hinitω
    intro t
    have hIt := hIω t
    have hKt := hKω t
    have hJt := hJω t
    rw [hItoω t, hinitω, hIt, hKt, hJt, h24ω t, h31ω t, hJ2ω t, hJ3ω t,
      hK1ω t, hK2ω t, hK3ω t, hK4ω t]
    push_cast
    ring_nf
    simp
    ring
  have hJ₁_lm : IsContinuousLocalMartingale 𝓕 P J₁ :=
    (isContinuousLocalMartingale_of_isSemimartingaleIntegral h𝓕 hM hJ₁').1
  have hJ₄_lm : IsContinuousLocalMartingale 𝓕 P J₄ :=
    (isContinuousLocalMartingale_of_isSemimartingaleIntegral h𝓕 hM hJ₄').1
  let Jstd : ℝ≥0 → Ω → ℂ := fun t ω ↦
    ((J₁ t ω - J₂ t ω : ℝ) : ℂ) + ((J₃ t ω + J₄ t ω : ℝ) : ℂ) * Complex.I
  let Estd : ℝ≥0 → Ω → ℂ := fun t ω ↦ 1 + Complex.I * Jstd t ω
  have hEstd_re_eq : (fun t ω ↦ (Estd t ω).re) = fun t ω ↦ 1 - J₃ t ω - J₄ t ω := by
    funext t ω
    simp [Estd, Jstd]
    ring
  have hEstd_im_eq : (fun t ω ↦ (Estd t ω).im) = fun t ω ↦ J₁ t ω - J₂ t ω := by
    funext t ω
    simp [Estd, Jstd]
  have hEstd_re : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (Estd t ω).re) := by
    rw [hEstd_re_eq]
    have h1 : IsContinuousLocalMartingale 𝓕 P (fun _ _ ↦ (1 : ℝ)) :=
      (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (1 : ℝ)) measurable_const).1
    have hnegJ4 : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ -J₄ t ω) := by
      have h := IsContinuousLocalMartingale.const_mul hJ₄_lm (-1)
      refine IsContinuousLocalMartingale.congr h𝓕 h ?_
      exact .of_forall fun ω t => by ring
    have hbase : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ 1 - J₄ t ω) := by
      have hsum := IsContinuousLocalMartingale.add h𝓕 h1 hnegJ4
      refine IsContinuousLocalMartingale.congr h𝓕 hsum ?_
      exact .of_forall fun ω t => by ring
    have hEq : Indistinguishable P (fun t ω ↦ 1 - J₄ t ω) (fun t ω ↦ 1 - J₃ t ω - J₄ t ω) := by
      filter_upwards [hJ₃_zero] with ω hω t
      rw [hω t]
      ring
    exact IsContinuousLocalMartingale.congr h𝓕 hbase hEq
  have hEstd_im : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (Estd t ω).im) := by
    rw [hEstd_im_eq]
    have hEq : Indistinguishable P (fun t ω ↦ J₁ t ω) (fun t ω ↦ J₁ t ω - J₂ t ω) := by
      filter_upwards [hJ₂_zero] with ω hω t
      rw [hω t, sub_zero]
    exact IsContinuousLocalMartingale.congr h𝓕 hJ₁_lm hEq
  have hEstd_lm : IsContinuousLocalMartingale 𝓕 P Estd :=
    isContinuousLocalMartingale_complex_of_re_im h𝓕 hEstd_re hEstd_im
  have htilde_eq : Indistinguishable P (fun t ω ↦ 1 + Complex.I * J t ω) Estd := by
    filter_upwards [hJind] with ω hω t
    simp only [Estd, Jstd]
    rw [hω t]
  have htilde_lm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ 1 + Complex.I * J t ω) :=
    IsContinuousLocalMartingale.congr h𝓕 hEstd_lm htilde_eq.symm
  have hE_lm : IsContinuousLocalMartingale 𝓕 P E :=
    IsContinuousLocalMartingale.congr h𝓕 htilde_lm hfinal.symm
  exact ⟨hE_lm, J, hJ_E, hfinal⟩

end Kallenberg.Internal.BrownianCalculus
