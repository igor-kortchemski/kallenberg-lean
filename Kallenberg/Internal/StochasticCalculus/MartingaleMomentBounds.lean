/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.CovariationStopping
public import Kallenberg.Internal.StochasticCalculus.BasicCovariationChecks
public import Kallenberg.Internal.StochasticCalculus.BoundedLocalMartingales
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Real
public import Kallenberg.Internal.StochasticCalculus.MartingaleExitEstimates
public import Kallenberg.Internal.StochasticCalculus.MartingaleTailEstimates
public import Kallenberg.Internal.StochasticCalculus.BoundedPowerEstimates

/-! # Auxiliary results

[kallenberg2021], 18.7: the norm inequalities of Burkholder, Millar, Gundy, Novikov.

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.Inequalities`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] stoppedProcess_zero_time

private theorem bounded_case_power_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    {B : ℝ} (hB : 0 ≤ B)
    {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hMcont : ∀ᵐ ω ∂P, Continuous fun t => M t ω)
    (hMbdd : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ B)
    (hQ : IsCovariation 𝓕 P M M Q)
    (hQcont : ∀ᵐ ω ∂P, Continuous fun t => Q t ω)
    (hQmono : ∀ᵐ ω ∂P, Monotone fun t => Q t ω)
    (hQ0 : ∀ᵐ ω ∂P, Q 0 ω = 0)
    (hQbdd : ∀ᵐ ω ∂P, ∀ t, |Q t ω| ≤ B)
    {p : ℝ} (hp : 0 < p)
    {c C : ℝ≥0} (hc : 0 < c) (hc1 : c < 1) (hc4 : 4 * c < 1)
    (hsmallU : (c : ℝ) / (1 - (c : ℝ)) ≤ (4 : ℝ) ^ (-(p / 2)) / 2)
    (hsmallL : (4 * (c : ℝ)) / (1 - 4 * (c : ℝ)) ≤ (2 : ℝ) ^ (-(p / 2)) / 2)
    (hCU : 2 * (4 : ℝ) ^ (p / 2) * (c : ℝ) ^ (-(p / 2)) ≤ (C : ℝ))
    (hCL : 2 * (2 : ℝ) ^ (p / 2) * (c : ℝ) ^ (-(p / 2)) ≤ (C : ℝ)) :
    ∫⁻ ω, totalSup M ω ^ p ∂P ≤ ((C : ℝ≥0) : ℝ≥0∞) * ∫⁻ ω, terminalValue Q ω ^ (p / 2) ∂P ∧
      ∫⁻ ω, terminalValue Q ω ^ (p / 2) ∂P ≤ ((C : ℝ≥0) : ℝ≥0∞) * ∫⁻ ω, totalSup M ω ^ p ∂P := by
  classical
  obtain ⟨M', hM'ad, hM'good, hM'ind⟩ := exists_indistinguishable_of_ae h𝓕 hM.stronglyAdapted
    (p := fun x : ℝ≥0 → ℝ => Continuous x ∧ x 0 = 0 ∧ ∀ t, |x t| ≤ B)
    ⟨continuous_const, rfl, fun t => by simp [hB]⟩
    (by filter_upwards [hMcont, hM0, hMbdd] with ω h1 h2 h3 using ⟨h1, h2, h3⟩)
  have hM'cont : ∀ ω, Continuous fun t => M' t ω := fun ω => (hM'good ω).1
  have hM'0 : ∀ ω, M' 0 ω = 0 := fun ω => (hM'good ω).2.1
  have hM'bdd : ∀ ω t, |M' t ω| ≤ B := fun ω => (hM'good ω).2.2
  have hQad : StronglyAdapted 𝓕 Q :=
    stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hQ
  obtain ⟨Q', hQ'ad, hQ'good, hQ'ind⟩ := exists_indistinguishable_of_ae h𝓕 hQad
    (p := fun x : ℝ≥0 → ℝ => Continuous x ∧ x 0 = 0 ∧ Monotone x ∧ ∀ t, |x t| ≤ B)
    ⟨continuous_const, rfl, monotone_const, fun t => by simp [hB]⟩
    (by filter_upwards [hQcont, hQ0, hQmono, hQbdd] with ω h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩)
  have hQ'cont : ∀ ω, Continuous fun t => Q' t ω := fun ω => (hQ'good ω).1
  have hQ'0 : ∀ ω, Q' 0 ω = 0 := fun ω => (hQ'good ω).2.1
  have hQ'mono : ∀ ω, Monotone fun t => Q' t ω := fun ω => (hQ'good ω).2.2.1
  have hQ'bdd : ∀ ω t, |Q' t ω| ≤ B := fun ω => (hQ'good ω).2.2.2
  have hM'lc : IsContinuousLocalMartingale 𝓕 P M' :=
    IsContinuousLocalMartingale.congr h𝓕 hM hM'ind
  have hQ'cov : IsCovariation 𝓕 P M' M' Q' :=
    IsCovariation.congr h𝓕 hQ hM'ind hM'ind hQ'ind
  have hup := lintegral_totalSup_rpow_le_lintegral_terminalValue_rpow h𝓕 hB hM'lc hM'cont hM'0 hM'bdd hQ'cov hQ'cont hQ'mono hQ'0 hQ'bdd
    hp hc hc1 hsmallU hCU
  have hlo := lintegral_terminalValue_rpow_le_lintegral_totalSup_rpow h𝓕 hB hM'lc hM'cont hM'0 hM'bdd hQ'cov hQ'cont hQ'mono hQ'0 hQ'bdd
    hp hc hc4 hsmallL hCL
  have htot_eq : totalSup M' =ᵐ[P] totalSup M := by
    filter_upwards [hM'ind] with ω hω
    simp only [totalSup]
    congr 1 with t
    rw [hω t]
  have hterm_eq : terminalValue Q' =ᵐ[P] terminalValue Q := by
    filter_upwards [hQ'ind] with ω hω
    simp only [terminalValue]
    congr 1 with t
    rw [hω t]
  have hint_tot : ∫⁻ ω, totalSup M' ω ^ p ∂P = ∫⁻ ω, totalSup M ω ^ p ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [htot_eq] with ω hω
    rw [hω]
  have hint_term : ∫⁻ ω, terminalValue Q' ω ^ (p / 2) ∂P =
      ∫⁻ ω, terminalValue Q ω ^ (p / 2) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hterm_eq] with ω hω
    rw [hω]
  refine ⟨?_, ?_⟩
  · rw [← hint_tot, ← hint_term]
    exact hup
  · rw [← hint_tot, ← hint_term]
    exact hlo

universe u

/-- [kallenberg2021], Theorem 18.7 (Burkholder, Millar, Gundy, Novikov): for every `p > 0` there is
a constant `c`, depending on `p` only, such that for every continuous local martingale `M` starting
at `0`, with quadratic variation `Q`, `E M*^p ≤ c E [M]_∞^{p/2}` and `E [M]_∞^{p/2} ≤ c E M*^p`, the
expectations being in `[0, ∞]`. -/
theorem exists_lintegral_totalSup_rpow_le {p : ℝ} (hp : 0 < p) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P → ∀ M Q : ℝ≥0 → Ω → ℝ,
        IsContinuousLocalMartingale 𝓕 P M → (∀ᵐ ω ∂P, M 0 ω = 0) → IsCovariation 𝓕 P M M Q →
          ∫⁻ ω, totalSup M ω ^ p ∂P ≤ c * ∫⁻ ω, terminalValue Q ω ^ (p / 2) ∂P ∧
            ∫⁻ ω, terminalValue Q ω ^ (p / 2) ∂P ≤ c * ∫⁻ ω, totalSup M ω ^ p ∂P := by
  classical
  let q : ℝ := p / 2
  have hq : 0 < q := by dsimp [q]; linarith
  let k4 : ℝ := (4 : ℝ) ^ (-q)
  let k2 : ℝ := (2 : ℝ) ^ (-q)
  have hk4_pos : 0 < k4 := by dsimp [k4]; positivity
  have hk2_pos : 0 < k2 := by dsimp [k2]; positivity
  let cR : ℝ := min (1 / 16) (min (k4 / 4) (k2 / 16))
  have hcR_pos : 0 < cR := by
    dsimp [cR]
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hcR_le16 : cR ≤ 1 / 16 := min_le_left _ _
  have hcR_le_k4 : cR ≤ k4 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hcR_le_k2 : cR ≤ k2 / 16 := (min_le_right _ _).trans (min_le_right _ _)
  let c0 : ℝ≥0 := Real.toNNReal cR
  have hc0_cast : (c0 : ℝ) = cR := Real.coe_toNNReal _ hcR_pos.le
  have hc0_pos : 0 < c0 := by
    rw [← NNReal.coe_pos, hc0_cast]; exact hcR_pos
  have hc0_lt1 : c0 < 1 := by
    rw [← NNReal.coe_lt_coe, hc0_cast, show ((1 : ℝ≥0) : ℝ) = 1 by norm_num]
    linarith
  have h4c0_lt1 : 4 * c0 < 1 := by
    rw [← NNReal.coe_lt_coe]
    have h : ((4 * c0 : ℝ≥0) : ℝ) = 4 * cR := by
      push_cast; rw [hc0_cast]
    rw [h, show ((1 : ℝ≥0) : ℝ) = 1 by norm_num]
    nlinarith
  have hsmallU : (c0 : ℝ) / (1 - (c0 : ℝ)) ≤ (4 : ℝ) ^ (-(p / 2)) / 2 := by
    rw [hc0_cast]
    have h1c : 0 < 1 - cR := by linarith
    change cR / (1 - cR) ≤ k4 / 2
    rw [div_le_div_iff₀ h1c (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hcR_le16, hcR_le_k4, hk4_pos, h1c]
  have hsmallL : (4 * (c0 : ℝ)) / (1 - 4 * (c0 : ℝ)) ≤ (2 : ℝ) ^ (-(p / 2)) / 2 := by
    rw [hc0_cast]
    have h14c : 0 < 1 - 4 * cR := by nlinarith [hcR_le16]
    change 4 * cR / (1 - 4 * cR) ≤ k2 / 2
    rw [div_le_div_iff₀ h14c (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hcR_le16, hcR_le_k2, hk2_pos, h14c]
  let CR : ℝ := max (2 * (4 : ℝ) ^ q * cR ^ (-q)) (2 * (2 : ℝ) ^ q * cR ^ (-q))
  have hCR_pos : 0 < CR := by
    apply lt_of_lt_of_le ?_ (le_max_left _ _)
    positivity
  let C0 : ℝ≥0 := Real.toNNReal CR
  have hC0_cast : (C0 : ℝ) = CR := Real.coe_toNNReal _ hCR_pos.le
  have hC0_pos : 0 < C0 := by
    rw [← NNReal.coe_pos, hC0_cast]; exact hCR_pos
  have hCU : 2 * (4 : ℝ) ^ (p / 2) * (c0 : ℝ) ^ (-(p / 2)) ≤ (C0 : ℝ) := by
    rw [hC0_cast, hc0_cast]
    exact le_max_left _ _
  have hCL : 2 * (2 : ℝ) ^ (p / 2) * (c0 : ℝ) ^ (-(p / 2)) ≤ (C0 : ℝ) := by
    rw [hC0_cast, hc0_cast]
    exact le_max_right _ _
  refine ⟨C0, hC0_pos, ?_⟩
  intro Ω m P instP 𝓕 instR h𝓕 M Q hM hM0 hQ
  have nodePComplete : P.IsComplete := h𝓕.isComplete
  obtain ⟨τ, hτ, hτn, hMartτ, hbτ⟩ :=
    exists_isLocalizingSequence_martingale_bounded h𝓕 (ι := Unit) (M := fun _ => M) fun _ => hM
  obtain ⟨σ, hσ, hσn, hbσ⟩ := exists_isLocalizingSequence_bounded_pair h𝓕 (ι := Unit)
    (X := fun _ => Q)
    (fun _ => stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hQ)
    (fun _ => hQ.continuous)
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n => τ n ⊓ σ n
  have hρ : IsLocalizingSequence 𝓕 ρ P := hτ.min hσ
  have hineq_n : ∀ n : ℕ,
      ∫⁻ ω, totalSup (stoppedProcess M (ρ n)) ω ^ p ∂P ≤
          ((C0 : ℝ≥0) : ℝ≥0∞) * ∫⁻ ω, terminalValue (stoppedProcess Q (ρ n)) ω ^ (p / 2) ∂P ∧
        ∫⁻ ω, terminalValue (stoppedProcess Q (ρ n)) ω ^ (p / 2) ∂P ≤
          ((C0 : ℝ≥0) : ℝ≥0∞) * ∫⁻ ω, totalSup (stoppedProcess M (ρ n)) ω ^ p ∂P := by
    intro n
    let Mn : ℝ≥0 → Ω → ℝ := stoppedProcess M (ρ n)
    let Qn : ℝ≥0 → Ω → ℝ := stoppedProcess Q (ρ n)
    have hMn : IsContinuousLocalMartingale 𝓕 P Mn :=
      isContinuousLocalMartingale_stoppedProcess h𝓕 hM (hρ.isStoppingTime n)
    have hMn0 : ∀ᵐ ω ∂P, Mn 0 ω = 0 := by
      filter_upwards [hM0] with ω hω
      simpa only [Mn, stoppedProcess_zero_time] using hω
    have hMncont : ∀ᵐ ω ∂P, Continuous fun t => Mn t ω := by
      filter_upwards [hM.continuous] with ω hω
      exact continuous_stoppedProcess hω (ρ n)
    have hMnbdd : ∀ᵐ ω ∂P, ∀ t, |Mn t ω| ≤ (n : ℝ) + 1 := by
      filter_upwards [hM0, hbτ] with ω hω0 hbω t
      have h := abs_stoppedProcess_sub_initial_le_of_le (τ := τ n) (ρ := ρ n)
        (min_le_left _ _) (fun s => hbω n () s) t
      simpa only [Mn, hω0, sub_zero] using h
    have hQn : IsCovariation 𝓕 P Mn Mn Qn :=
      (isCovariation_stoppedProcess h𝓕 hM hM hQ (hρ.isStoppingTime n)).2
    have hQncont : ∀ᵐ ω ∂P, Continuous fun t => Qn t ω := by
      filter_upwards [hQ.continuous] with ω hω
      exact continuous_stoppedProcess hω (ρ n)
    have hQnmono : ∀ᵐ ω ∂P, Monotone fun t => Qn t ω := by
      filter_upwards [(isCovariation_self_monotone h𝓕 hM).1 Q hQ] with ω hω
      exact monotone_stoppedProcess hω
    have hQn0 : ∀ᵐ ω ∂P, Qn 0 ω = 0 := by
      filter_upwards [hQ.zero] with ω hω
      simpa only [Qn, stoppedProcess_zero_time] using hω
    have hQnbdd : ∀ᵐ ω ∂P, ∀ t, |Qn t ω| ≤ (n : ℝ) + 1 := by
      filter_upwards [hQ.zero, hbσ] with ω hω0 hbω t
      have h := abs_stoppedProcess_sub_initial_le_of_le (τ := σ n) (ρ := ρ n)
        (min_le_right _ _) (fun s => hbω n () s) t
      simpa only [Qn, hω0, sub_zero] using h
    have h := bounded_case_power_le h𝓕 (by positivity : 0 ≤ (n : ℝ) + 1) hMn hMn0 hMncont hMnbdd
      hQn hQncont hQnmono hQn0 hQnbdd hp hc0_pos hc0_lt1 h4c0_lt1 hsmallU hsmallL hCU hCL
    simpa only [Mn, Qn] using h
  have htot_iSup : (∫⁻ ω, totalSup M ω ^ p ∂P) =
      ⨆ n : ℕ, ∫⁻ ω, totalSup (stoppedProcess M (ρ n)) ω ^ p ∂P := by
    have hfun : (fun ω => totalSup M ω ^ p) =ᵐ[P]
        fun ω => ⨆ n : ℕ, totalSup (stoppedProcess M (ρ n)) ω ^ p := by
      filter_upwards [hρ.mono, hρ.tendsto_top] with ω hmono htop
      have hmono_tot : Monotone fun n => totalSup (stoppedProcess M (ρ n)) ω :=
        monotone_totalSup_stoppedProcess (M := M) (ρ := ρ) (ω := ω) hmono
      rw [← iSup_totalSup_stoppedProcess (M := M) (ρ := ρ) (ω := ω) htop]
      exact iSup_rpow_of_pos hp
    rw [lintegral_congr_ae hfun]
    refine lintegral_iSup' ?_ ?_
    · intro n
      have hMn : IsContinuousLocalMartingale 𝓕 P (stoppedProcess M (ρ n)) :=
        isContinuousLocalMartingale_stoppedProcess h𝓕 hM (hρ.isStoppingTime n)
      have hmeas_tot : AEMeasurable (fun ω => totalSup (stoppedProcess M (ρ n)) ω) P :=
        aemeasurable_totalSup (stoppedProcess M (ρ n))
          (fun t => ((hMn.stronglyAdapted t).mono (𝓕.le t)).aemeasurable)
          (hMn.continuous.mono fun ω h => h.isRightContinuous)
      exact ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hmeas_tot
    · filter_upwards [hρ.mono] with ω hmono n m hnm
      exact ENNReal.rpow_le_rpow
        (monotone_totalSup_stoppedProcess (M := M) (ρ := ρ) (ω := ω) hmono hnm) hp.le
  have hterm_iSup : (∫⁻ ω, terminalValue Q ω ^ (p / 2) ∂P) =
      ⨆ n : ℕ, ∫⁻ ω, terminalValue (stoppedProcess Q (ρ n)) ω ^ (p / 2) ∂P := by
    have hq' : 0 < p / 2 := by linarith
    have hfun : (fun ω => terminalValue Q ω ^ (p / 2)) =ᵐ[P]
        fun ω => ⨆ n : ℕ, terminalValue (stoppedProcess Q (ρ n)) ω ^ (p / 2) := by
      filter_upwards [hρ.mono, hρ.tendsto_top] with ω hmono htop
      have hmono_tv : Monotone fun n => terminalValue (stoppedProcess Q (ρ n)) ω :=
        monotone_terminalValue_stoppedProcess (Q := Q) (ρ := ρ) (ω := ω) hmono
      rw [← iSup_terminalValue_stoppedProcess (Q := Q) (ρ := ρ) (ω := ω) htop]
      exact iSup_rpow_of_pos hq'
    rw [lintegral_congr_ae hfun]
    refine lintegral_iSup' ?_ ?_
    · intro n
      have hMn : IsContinuousLocalMartingale 𝓕 P (stoppedProcess M (ρ n)) :=
        isContinuousLocalMartingale_stoppedProcess h𝓕 hM (hρ.isStoppingTime n)
      have hQn : IsCovariation 𝓕 P (stoppedProcess M (ρ n)) (stoppedProcess M (ρ n))
          (stoppedProcess Q (ρ n)) :=
        (isCovariation_stoppedProcess h𝓕 hM hM hQ (hρ.isStoppingTime n)).2
      have hQn_ad : StronglyAdapted 𝓕 (stoppedProcess Q (ρ n)) :=
        stronglyAdapted_of_isCovariation hMn.stronglyAdapted hMn.stronglyAdapted hQn
      have hQnmono : ∀ᵐ ω ∂P, Monotone fun t => stoppedProcess Q (ρ n) t ω := by
        filter_upwards [(isCovariation_self_monotone h𝓕 hM).1 Q hQ] with ω hω
        exact monotone_stoppedProcess hω
      have hmeas_tv : AEMeasurable (terminalValue (stoppedProcess Q (ρ n))) P :=
        aemeasurable_terminalValue_of_ae_mono
          (fun t => ((hQn_ad t).mono (𝓕.le t)).aemeasurable) hQnmono
      exact ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hmeas_tv
    · filter_upwards [hρ.mono] with ω hmono n m hnm
      exact ENNReal.rpow_le_rpow
        (monotone_terminalValue_stoppedProcess (Q := Q) (ρ := ρ) (ω := ω) hmono hnm) hq'.le
  have h_up : (⨆ n : ℕ, ∫⁻ ω, totalSup (stoppedProcess M (ρ n)) ω ^ p ∂P) ≤
      ((C0 : ℝ≥0) : ℝ≥0∞) *
        ⨆ n : ℕ, ∫⁻ ω, terminalValue (stoppedProcess Q (ρ n)) ω ^ (p / 2) ∂P := by
    calc (⨆ n : ℕ, ∫⁻ ω, totalSup (stoppedProcess M (ρ n)) ω ^ p ∂P)
        ≤ ⨆ n : ℕ, ((C0 : ℝ≥0) : ℝ≥0∞) *
            ∫⁻ ω, terminalValue (stoppedProcess Q (ρ n)) ω ^ (p / 2) ∂P :=
          iSup_le fun n => ((hineq_n n).1).trans
            (le_iSup (fun n => ((C0 : ℝ≥0) : ℝ≥0∞) *
              ∫⁻ ω, terminalValue (stoppedProcess Q (ρ n)) ω ^ (p / 2) ∂P) n)
      _ = ((C0 : ℝ≥0) : ℝ≥0∞) *
            ⨆ n : ℕ, ∫⁻ ω, terminalValue (stoppedProcess Q (ρ n)) ω ^ (p / 2) ∂P :=
          (ENNReal.mul_iSup _ _).symm
  have h_lo : (⨆ n : ℕ, ∫⁻ ω, terminalValue (stoppedProcess Q (ρ n)) ω ^ (p / 2) ∂P) ≤
      ((C0 : ℝ≥0) : ℝ≥0∞) *
        ⨆ n : ℕ, ∫⁻ ω, totalSup (stoppedProcess M (ρ n)) ω ^ p ∂P := by
    calc (⨆ n : ℕ, ∫⁻ ω, terminalValue (stoppedProcess Q (ρ n)) ω ^ (p / 2) ∂P)
        ≤ ⨆ n : ℕ, ((C0 : ℝ≥0) : ℝ≥0∞) *
            ∫⁻ ω, totalSup (stoppedProcess M (ρ n)) ω ^ p ∂P :=
          iSup_le fun n => ((hineq_n n).2).trans
            (le_iSup (fun n => ((C0 : ℝ≥0) : ℝ≥0∞) *
              ∫⁻ ω, totalSup (stoppedProcess M (ρ n)) ω ^ p ∂P) n)
      _ = ((C0 : ℝ≥0) : ℝ≥0∞) *
            ⨆ n : ℕ, ∫⁻ ω, totalSup (stoppedProcess M (ρ n)) ω ^ p ∂P :=
          (ENNReal.mul_iSup _ _).symm
  refine ⟨?_, ?_⟩
  · rw [htot_iSup, hterm_iSup]
    exact h_up
  · rw [htot_iSup, hterm_iSup]
    exact h_lo

end Kallenberg.Internal.StochasticCalculus
