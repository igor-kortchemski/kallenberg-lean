/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.BoundedLocalMartingales
public import Kallenberg.Internal.StochasticCalculus.CovariationStopping
public import Kallenberg.Internal.StochasticCalculus.MartingaleTerminalValues
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationConstruction
public import Kallenberg.Internal.Compensator.Doleans
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Continuity

/-! # Auxiliary results ([kallenberg2021], 18.6: continuity of the quadratic variation)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.Inequalities`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] stoppedProcess_zero_time

/-! ### Elementary helpers on limits, null sets and `debut` -/

/-- If a sequence of upper bounds tends to `b`, any lower bound of the sequence is at most `b`. -/
private lemma le_of_le_add_tendsto_zero {a b : ℝ≥0∞} {c : ℕ → ℝ≥0∞}
    (h : ∀ n, a ≤ b + c n) (hc : Tendsto c atTop (𝓝 0)) : a ≤ b := by
  have hlim : Tendsto (fun n => b + c n) atTop (𝓝 (b + 0)) :=
    tendsto_const_nhds.add hc
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall h)

/-- If a path never reaches `c`, its debut in `{c ≤ Y}` is `⊤`. -/
private lemma debut_eq_top_of_forall_lt {Ω : Type*} {Y : ℝ≥0 → Ω → ℝ} {c : ℝ} {ω : Ω}
    (h : ∀ t : ℝ≥0, Y t ω < c) :
    debut {p : ℝ≥0 × Ω | c ≤ Y p.1 p.2} ω = ⊤ := by
  have hempty : ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
      {t | (t, ω) ∈ {p : ℝ≥0 × Ω | c ≤ Y p.1 p.2}}) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨t, ht, _⟩
    exact not_le.2 (h t) ht
  unfold debut
  rw [hempty, WithTop.sInf_empty]

/-- The supremum over all times depends only on the path. -/
private lemma totalSup_congr_indistinguishable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {M M' : ℝ≥0 → Ω → ℝ} (h : Indistinguishable P M M') :
    totalSup M =ᵐ[P] totalSup M' := by
  filter_upwards [h] with ω hω
  simp only [totalSup]
  exact iSup_congr fun t => by rw [hω t]

/-- The terminal value depends only on the path. -/
private lemma terminalValue_congr_indistinguishable {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {Q V : ℝ≥0 → Ω → ℝ} (h : Indistinguishable P Q V) :
    terminalValue Q =ᵐ[P] terminalValue V := by
  filter_upwards [h] with ω hω
  simp only [terminalValue]
  exact iSup_congr fun t => by rw [hω t]

/-- The inverse of `n + 1` in `ℝ≥0∞` tends to `0`. -/
private lemma tendsto_inv_nat_succ_coe_zero :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
  ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)

/-- A finite constant divided by `n + 1` tends to `0` in `ℝ≥0∞`. -/
private lemma tendsto_const_div_nat_succ_zero {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Tendsto (fun n : ℕ => c / ((n + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => c * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 (c * 0)) :=
    ENNReal.Tendsto.const_mul tendsto_inv_nat_succ_coe_zero (Or.inr hc)
  simpa [div_eq_mul_inv] using h

/-- A finite constant divided by `(n + 1)²` tends to `0` in `ℝ≥0∞`. -/
private lemma tendsto_const_div_sq_nat_succ_zero {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Tendsto (fun n : ℕ => c / ((n + 1 : ℕ) : ℝ≥0∞) ^ 2) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_div_nat_succ_zero hc) (fun _ => zero_le) ?_
  intro n
  refine ENNReal.div_le_div_left ?_ c
  have h1 : (1 : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.succ_pos n
  calc ((n + 1 : ℕ) : ℝ≥0∞) = ((n + 1 : ℕ) : ℝ≥0∞) * 1 := by rw [mul_one]
    _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞) := by gcongr
    _ = ((n + 1 : ℕ) : ℝ≥0∞) ^ 2 := by rw [pow_two]

/-- For a finite measure and an almost surely measurable `[0, ∞]`-valued variable `W`,
`P {n + 1 ≤ W}` tends to `P {∞ ≤ W}`. -/
private lemma tendsto_measure_ge_nat_succ_of_aemeasurable {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {W : Ω → ℝ≥0∞} (hW : AEMeasurable W P) :
    Tendsto (fun n : ℕ => P {ω | ((n + 1 : ℕ) : ℝ≥0∞) ≤ W ω}) atTop
      (𝓝 (P {ω | (∞ : ℝ≥0∞) ≤ W ω})) := by
  let s : ℕ → Set Ω := fun n => {ω | ((n + 1 : ℕ) : ℝ≥0∞) ≤ W ω}
  have hs_meas : ∀ n, NullMeasurableSet (s n) P := fun n =>
    hW.nullMeasurableSet_preimage (measurableSet_le measurable_const measurable_id)
  have hs_anti : Antitone s := by
    intro i j hij ω hω
    have hcast : ((i + 1 : ℕ) : ℝ≥0∞) ≤ ((j + 1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast Nat.add_le_add_right hij 1
    exact hcast.trans hω
  have hs_fin : ∃ i, P (s i) ≠ ∞ := ⟨0, measure_ne_top P _⟩
  have h_inter : (⋂ n, s n) = {ω | (∞ : ℝ≥0∞) ≤ W ω} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, s]
    constructor
    · intro h
      by_contra hnot
      have hlt : W ω < ∞ := lt_of_not_ge hnot
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hlt.ne
      have hle : ((n + 1 : ℕ) : ℝ≥0∞) ≤ W ω := h n
      have hlt' : W ω < ((n + 1 : ℕ) : ℝ≥0∞) := by
        refine lt_of_lt_of_le hn ?_
        exact_mod_cast Nat.le_succ n
      exact not_le.2 hlt' hle
    · intro h n
      have htop : W ω = ∞ := le_antisymm le_top h
      rw [htop]
      exact le_top
  have hlim := tendsto_measure_iInter_atTop (s := s) (μ := P) hs_meas hs_anti hs_fin
  rwa [h_inter] at hlim

/-! ### Continuous versions -/

/-- Replace a continuous local martingale `M` starting at `0` and a version `Q` of `[M]` by versions
whose paths are continuous for every `ω`, with `Q` nondecreasing and zero at `0` for every `ω`. -/
private lemma exists_continuous_versions {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hQ : IsCovariation 𝓕 P M M Q) :
    ∃ M' V : ℝ≥0 → Ω → ℝ,
      IsContinuousLocalMartingale 𝓕 P M' ∧ IsCovariation 𝓕 P M' M' V ∧
      (∀ ω, Continuous fun t => M' t ω) ∧ (∀ ω, M' 0 ω = 0) ∧
      (∀ ω, Continuous fun t => V t ω) ∧ (∀ ω, Monotone fun t => V t ω) ∧
      (∀ ω, V 0 ω = 0) ∧ StronglyAdapted 𝓕 V ∧
      Indistinguishable P M M' ∧ Indistinguishable P Q V := by
  obtain ⟨M', hM'ad, hM'prop, hM'ind⟩ := exists_continuous_indistinguishable_of_ae h𝓕
    hM.stronglyAdapted hM.continuous (p := fun x => x 0 = 0) rfl hM0
  have hM' : IsContinuousLocalMartingale 𝓕 P M' :=
    IsContinuousLocalMartingale.congr h𝓕 hM hM'ind
  have hQad : StronglyAdapted 𝓕 Q :=
    stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hQ
  have hQmono : ∀ᵐ ω ∂P, Monotone fun t => Q t ω :=
    (isCovariation_self_monotone h𝓕 hM).1 Q hQ
  obtain ⟨V, hVad, hVprop, hQVind⟩ := exists_continuous_indistinguishable_of_ae h𝓕
    hQad hQ.continuous (p := fun x => x 0 = 0 ∧ Monotone x) ⟨rfl, monotone_const⟩
    (hQ.zero.and hQmono)
  have hQ' : IsCovariation 𝓕 P M' M' V :=
    IsCovariation.congr h𝓕 hQ hM'ind hM'ind hQVind
  exact ⟨M', V, hM', hQ', fun ω => (hM'prop ω).1, fun ω => (hM'prop ω).2,
    fun ω => (hVprop ω).1, fun ω => (hVprop ω).2.2, fun ω => (hVprop ω).2.1,
    hVad, hM'ind, hQVind⟩

/-! ### The two tail estimates, for paths continuous everywhere -/

/-- Finite-level core of the first estimate: if `Q` is a continuous nondecreasing version of `[M]`
and `M 0 = 0` everywhere, then `P {Q_∞ ≥ d} ≤ P {M* ≥ e} + e² / d` for positive finite `e, d`. -/
private lemma measure_terminalValue_ge_le_continuous {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hM0 : ∀ ω, M 0 ω = 0)
    (hMcont : ∀ ω, Continuous fun t => M t ω)
    (hQ : IsCovariation 𝓕 P M M Q) (hQcont : ∀ ω, Continuous fun t => Q t ω)
    (hQmono : ∀ ω, Monotone fun t => Q t ω)
    {e d : ℝ≥0} (he : 0 < e) (hd : 0 < d) :
    P {ω | (d : ℝ≥0∞) ≤ terminalValue Q ω} ≤
      P {ω | (e : ℝ≥0∞) ≤ totalSup M ω} + (e : ℝ≥0∞) ^ 2 / (d : ℝ≥0∞) := by
  have hYad : StronglyAdapted 𝓕 (fun t ω => |M t ω|) :=
    fun t => continuous_abs.comp_stronglyMeasurable (hM.stronglyAdapted t)
  have hYcont : ∀ ω, Continuous fun t => |M t ω| := fun ω => (hMcont ω).abs
  let τ : Ω → WithTop ℝ≥0 := debut {p : ℝ≥0 × Ω | (e : ℝ) ≤ |M p.1 p.2|}
  have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_firstLevel h𝓕 hYad hYcont (e : ℝ)
  have hMτ_bound : ∀ ω, ∀ t, |stoppedProcess M τ t ω| ≤ (e : ℝ) := by
    intro ω t
    have h := stoppedProcess_firstLevel_le (Y := fun t ω => |M t ω|) (c := (e : ℝ))
      (hYcont ω) (by simp [hM0 ω, e.coe_nonneg]) t
    have hcomp : stoppedProcess (fun t ω => |M t ω|) τ =
        fun t ω => |stoppedProcess M τ t ω| :=
      stoppedProcess_comp (f := fun x : ℝ => |x|)
    rw [hcomp] at h
    exact h
  have hMrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => M t ω :=
    ae_of_all P fun ω => (hMcont ω).isRightContinuous
  have hMτ_loc : IsLocalMartingale 𝓕 P (stoppedProcess M τ) :=
    isLocalMartingale_stoppedProcess h𝓕 hM.toIsLocalMartingale hMrc hτ
  have hMτ_mart : Martingale (stoppedProcess M τ) 𝓕 P :=
    martingale_of_isLocalMartingale_of_bounded hMτ_loc (ae_of_all P fun ω => hMτ_bound ω)
  have hMτ_cont_ae : ∀ᵐ ω ∂P, Continuous fun t => stoppedProcess M τ t ω :=
    ae_of_all P fun ω => continuous_stoppedProcess (hMcont ω) τ
  have hMτ_zero_ae : ∀ᵐ ω ∂P, stoppedProcess M τ 0 ω = 0 :=
    ae_of_all P fun ω => by rw [stoppedProcess_zero_time, hM0 ω]
  have hMτ_eLp (t : ℝ≥0) : eLpNorm (stoppedProcess M τ t) 2 P ≤ (e : ℝ≥0∞) := by
    calc eLpNorm (stoppedProcess M τ t) 2 P
        ≤ eLpNorm (fun _ : Ω => (e : ℝ)) 2 P := by
          refine eLpNorm_mono_ae_real
            (((hMτ_mart.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable) ?_
          filter_upwards [ae_of_all P fun ω => hMτ_bound ω] with ω hω
          rw [Real.norm_eq_abs]
          exact hω t
      _ = (e : ℝ≥0∞) := by
          rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero P)]
          simp [Real.enorm_eq_ofReal e.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hMτ_L2 : IsL2BoundedContinuousMartingale 𝓕 P (stoppedProcess M τ) :=
    ⟨hMτ_mart, hMτ_cont_ae, hMτ_zero_ae,
      lt_of_le_of_lt (iSup_le hMτ_eLp) ENNReal.coe_lt_top⟩
  let Qτ : ℝ≥0 → Ω → ℝ := stoppedProcess Q τ
  have hQτ : IsCovariation 𝓕 P (stoppedProcess M τ) (stoppedProcess M τ) Qτ :=
    (isCovariation_stoppedProcess h𝓕 hM hM hQ hτ).2
  obtain ⟨ξ, _, hξ_ae, -, -, -, -⟩ :=
    exists_terminal_of_isL2BoundedContinuousMartingale hMτ_L2
  have hlint_eq : ∫⁻ ω, terminalValue Qτ ω ∂P = ∫⁻ ω, ENNReal.ofReal (ξ ω ^ 2) ∂P :=
    lintegral_terminalValue_eq h𝓕 hMτ_L2 hQτ hξ_ae
  have hξ_bound : ∀ᵐ ω ∂P, |ξ ω| ≤ (e : ℝ) := by
    filter_upwards [hξ_ae] with ω hω
    have htend : Tendsto (fun t : ℝ≥0 => |stoppedProcess M τ t ω|) atTop (𝓝 |ξ ω|) := hω.abs
    exact le_of_tendsto htend (Eventually.of_forall fun t => hMτ_bound ω t)
  have hξ_sq : ∀ᵐ ω ∂P, ENNReal.ofReal (ξ ω ^ 2) ≤ (e : ℝ≥0∞) ^ 2 := by
    filter_upwards [hξ_bound] with ω hω
    have hsq : ξ ω ^ 2 ≤ (e : ℝ) ^ 2 := by
      have hb := abs_le.mp hω
      nlinarith
    calc ENNReal.ofReal (ξ ω ^ 2) ≤ ENNReal.ofReal ((e : ℝ) ^ 2) := ENNReal.ofReal_le_ofReal hsq
      _ = (e : ℝ≥0∞) ^ 2 := by
          rw [ENNReal.ofReal_pow e.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hint_le : ∫⁻ ω, terminalValue Qτ ω ∂P ≤ (e : ℝ≥0∞) ^ 2 := by
    rw [hlint_eq]
    calc ∫⁻ ω, ENNReal.ofReal (ξ ω ^ 2) ∂P
        ≤ ∫⁻ _ : Ω, (e : ℝ≥0∞) ^ 2 ∂P := lintegral_mono_ae hξ_sq
      _ = (e : ℝ≥0∞) ^ 2 := by simp
  have hsubset : {ω | (d : ℝ≥0∞) ≤ terminalValue Q ω} ⊆
      {ω | (e : ℝ≥0∞) ≤ totalSup M ω} ∪ {ω | (d : ℝ≥0∞) ≤ terminalValue Qτ ω} := by
    intro ω hω
    by_cases heW : (e : ℝ≥0∞) ≤ totalSup M ω
    · exact Or.inl heW
    · right
      have hWlt : totalSup M ω < (e : ℝ≥0∞) := lt_of_not_ge heW
      have hMlt : ∀ t : ℝ≥0, |M t ω| < (e : ℝ) := by
        intro t
        have h1 : ‖M t ω‖ₑ ≤ totalSup M ω := le_iSup (fun t => ‖M t ω‖ₑ) t
        have h2 : ‖M t ω‖ₑ < (e : ℝ≥0∞) := lt_of_le_of_lt h1 hWlt
        have h3 : ENNReal.ofReal |M t ω| < ENNReal.ofReal (e : ℝ) := by
          simpa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_coe_nnreal] using h2
        exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast he : (0 : ℝ) < (e : ℝ))).1 h3
      have hτtop : τ ω = ⊤ := by
        dsimp only [τ]
        exact debut_eq_top_of_forall_lt (Y := fun t ω => |M t ω|) (c := (e : ℝ)) hMlt
      have hQτeq : ∀ t, Qτ t ω = Q t ω := by
        intro t
        show Q (min (t : WithTop ℝ≥0) (τ ω)).untopA ω = Q t ω
        rw [hτtop, untopA_min_top]
      have hterm_eq : terminalValue Qτ ω = terminalValue Q ω := by
        simp only [terminalValue]
        exact iSup_congr fun t => by rw [hQτeq t]
      change (d : ℝ≥0∞) ≤ terminalValue Qτ ω
      rw [hterm_eq]
      exact hω
  have hQad : StronglyAdapted 𝓕 Q :=
    stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hQ
  have hQτ_ad : StronglyAdapted 𝓕 Qτ :=
    stronglyAdapted_stoppedProcess_of_rc h𝓕 hQad
      (ae_of_all P fun ω => (hQcont ω).isRightContinuous) hτ
  have hQτ_mono : ∀ ω, Monotone fun t => Qτ t ω := by
    intro ω s t hst
    show Q (min (s : WithTop ℝ≥0) (τ ω)).untopA ω ≤ Q (min (t : WithTop ℝ≥0) (τ ω)).untopA ω
    refine hQmono ω ?_
    rw [← WithTop.coe_le_coe, coe_untopA_min, coe_untopA_min]
    exact min_le_min (WithTop.coe_le_coe.2 hst) le_rfl
  have hQτ_meas : AEMeasurable (terminalValue Qτ) P := by
    have hEq : terminalValue Qτ = fun ω => ⨆ n : ℕ, ENNReal.ofReal (Qτ (n : ℝ≥0) ω) := by
      funext ω
      exact Kallenberg.Internal.Compensator.terminalValue_eq_iSup_natCast hQτ_mono ω
    rw [hEq]
    exact AEMeasurable.iSup fun n =>
      (((hQτ_ad (n : ℝ≥0)).mono (𝓕.le _)).aemeasurable).ennreal_ofReal
  have hmarkov : P {ω | (d : ℝ≥0∞) ≤ terminalValue Qτ ω} ≤
      (e : ℝ≥0∞) ^ 2 / (d : ℝ≥0∞) := by
    have h1 := mul_meas_ge_le_lintegral₀ hQτ_meas (d : ℝ≥0∞)
    have h2 : (d : ℝ≥0∞) * P {ω | (d : ℝ≥0∞) ≤ terminalValue Qτ ω} ≤
        (e : ℝ≥0∞) ^ 2 := h1.trans hint_le
    have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
    have hdtop : (d : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    calc P {ω | (d : ℝ≥0∞) ≤ terminalValue Qτ ω}
        = (d : ℝ≥0∞)⁻¹ * ((d : ℝ≥0∞) * P {ω | (d : ℝ≥0∞) ≤ terminalValue Qτ ω}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hd0 hdtop, one_mul]
      _ ≤ (d : ℝ≥0∞)⁻¹ * (e : ℝ≥0∞) ^ 2 := mul_le_mul_right h2 _
      _ = (e : ℝ≥0∞) ^ 2 / (d : ℝ≥0∞) := by rw [div_eq_mul_inv, mul_comm]
  calc P {ω | (d : ℝ≥0∞) ≤ terminalValue Q ω}
      ≤ P ({ω | (e : ℝ≥0∞) ≤ totalSup M ω} ∪
          {ω | (d : ℝ≥0∞) ≤ terminalValue Qτ ω}) := measure_mono hsubset
    _ ≤ P {ω | (e : ℝ≥0∞) ≤ totalSup M ω} +
        P {ω | (d : ℝ≥0∞) ≤ terminalValue Qτ ω} := measure_union_le _ _
    _ ≤ P {ω | (e : ℝ≥0∞) ≤ totalSup M ω} + (e : ℝ≥0∞) ^ 2 / (d : ℝ≥0∞) := by
        gcongr

/-- Finite-level core of the second estimate: if `Q` is a continuous nondecreasing version of `[M]`
with `Q 0 = 0` and `M 0 = 0` everywhere, then `P {M* ≥ d} ≤ P {Q_∞ ≥ e} + 4 e / d²` for positive
finite `e, d`. -/
private lemma measure_totalSup_ge_le_continuous {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hM0 : ∀ ω, M 0 ω = 0)
    (hMcont : ∀ ω, Continuous fun t => M t ω)
    (hQ : IsCovariation 𝓕 P M M Q) (hQcont : ∀ ω, Continuous fun t => Q t ω)
    (hQ0 : ∀ ω, Q 0 ω = 0)
    {e d : ℝ≥0} (hd : 0 < d) :
    P {ω | (d : ℝ≥0∞) ≤ totalSup M ω} ≤
      P {ω | (e : ℝ≥0∞) ≤ terminalValue Q ω} + 4 * (e : ℝ≥0∞) / (d : ℝ≥0∞) ^ 2 := by
  have hQad : StronglyAdapted 𝓕 Q :=
    stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hQ
  let σ : Ω → WithTop ℝ≥0 := debut {p : ℝ≥0 × Ω | (e : ℝ) ≤ Q p.1 p.2}
  have hσ : IsStoppingTime 𝓕 σ := isStoppingTime_firstLevel h𝓕 hQad hQcont (e : ℝ)
  have hQσ_bound : ∀ ω, ∀ t, stoppedProcess Q σ t ω ≤ (e : ℝ) := by
    intro ω t
    exact stoppedProcess_firstLevel_le (Y := Q) (c := (e : ℝ)) (hQcont ω)
      (by rw [hQ0 ω]; exact e.coe_nonneg) t
  have hMrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => M t ω :=
    ae_of_all P fun ω => (hMcont ω).isRightContinuous
  have hMσ_loc : IsLocalMartingale 𝓕 P (stoppedProcess M σ) :=
    isLocalMartingale_stoppedProcess h𝓕 hM.toIsLocalMartingale hMrc hσ
  have hMσ_cont : ∀ ω, Continuous fun t => stoppedProcess M σ t ω :=
    fun ω => continuous_stoppedProcess (hMcont ω) σ
  have hMσ : IsContinuousLocalMartingale 𝓕 P (stoppedProcess M σ) :=
    ⟨hMσ_loc, ae_of_all P hMσ_cont⟩
  have hMσ_zero : ∀ᵐ ω ∂P, stoppedProcess M σ 0 ω = 0 :=
    ae_of_all P fun ω => by rw [stoppedProcess_zero_time, hM0 ω]
  have hQσ : IsCovariation 𝓕 P (stoppedProcess M σ) (stoppedProcess M σ) (stoppedProcess Q σ) :=
    (isCovariation_stoppedProcess h𝓕 hM hM hQ hσ).2
  have hsq_le := (lintegral_sq_le_of_covariation h𝓕 hMσ hMσ_zero hQσ).2
  have hQσ_term_le : ∀ ω, terminalValue (stoppedProcess Q σ) ω ≤ (e : ℝ≥0∞) := by
    intro ω
    refine iSup_le fun t => ?_
    calc ENNReal.ofReal (stoppedProcess Q σ t ω) ≤ ENNReal.ofReal (e : ℝ) :=
          ENNReal.ofReal_le_ofReal (hQσ_bound ω t)
      _ = (e : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  have hQσ_int_le : ∫⁻ ω, terminalValue (stoppedProcess Q σ) ω ∂P ≤ (e : ℝ≥0∞) := by
    calc ∫⁻ ω, terminalValue (stoppedProcess Q σ) ω ∂P
        ≤ ∫⁻ _ : Ω, (e : ℝ≥0∞) ∂P := lintegral_mono hQσ_term_le
      _ = (e : ℝ≥0∞) := by simp
  have hsq_bound : ∫⁻ ω, (totalSup (stoppedProcess M σ) ω) ^ 2 ∂P ≤ 4 * (e : ℝ≥0∞) := by
    calc ∫⁻ ω, (totalSup (stoppedProcess M σ) ω) ^ 2 ∂P
        ≤ 4 * ∫⁻ ω, terminalValue (stoppedProcess Q σ) ω ∂P := hsq_le
      _ ≤ 4 * (e : ℝ≥0∞) := by gcongr
  have hsubset : {ω | (d : ℝ≥0∞) ≤ totalSup M ω} ⊆
      {ω | (e : ℝ≥0∞) ≤ terminalValue Q ω} ∪
        {ω | (d : ℝ≥0∞) ≤ totalSup (stoppedProcess M σ) ω} := by
    intro ω hω
    by_cases hZ : (e : ℝ≥0∞) ≤ terminalValue Q ω
    · exact Or.inl hZ
    · right
      have hZlt : terminalValue Q ω < (e : ℝ≥0∞) := lt_of_not_ge hZ
      have hQlt : ∀ t : ℝ≥0, Q t ω < (e : ℝ) := by
        intro t
        by_contra hnot
        have hge : (e : ℝ) ≤ Q t ω := le_of_not_gt hnot
        have h1 : (e : ℝ≥0∞) ≤ ENNReal.ofReal (Q t ω) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal hge
        have h2 : ENNReal.ofReal (Q t ω) ≤ terminalValue Q ω :=
          le_iSup (fun s => ENNReal.ofReal (Q s ω)) t
        exact not_lt_of_ge (h1.trans h2) hZlt
      have hσtop : σ ω = ⊤ := by
        dsimp only [σ]
        exact debut_eq_top_of_forall_lt (Y := Q) (c := (e : ℝ)) hQlt
      have hMeq : ∀ t, stoppedProcess M σ t ω = M t ω := by
        intro t
        show M (min (t : WithTop ℝ≥0) (σ ω)).untopA ω = M t ω
        rw [hσtop, untopA_min_top]
      have hsup_eq : totalSup (stoppedProcess M σ) ω = totalSup M ω := by
        simp only [totalSup]
        exact iSup_congr fun t => by rw [hMeq t]
      change (d : ℝ≥0∞) ≤ totalSup (stoppedProcess M σ) ω
      rw [hsup_eq]
      exact hω
  have hMσ_meas : AEMeasurable (totalSup (stoppedProcess M σ)) P :=
    aemeasurable_totalSup (stoppedProcess M σ)
      (fun t => ((hMσ.stronglyAdapted t).mono (𝓕.le t)).aemeasurable)
      (ae_of_all P fun ω => (hMσ_cont ω).isRightContinuous)
  have hSq_meas : AEMeasurable (fun ω => (totalSup (stoppedProcess M σ) ω) ^ 2) P :=
    hMσ_meas.pow_const (2 : ℕ)
  have hmarkov : P {ω | (d : ℝ≥0∞) ≤ totalSup (stoppedProcess M σ) ω} ≤
      4 * (e : ℝ≥0∞) / (d : ℝ≥0∞) ^ 2 := by
    have hset : {ω | (d : ℝ≥0∞) ≤ totalSup (stoppedProcess M σ) ω} =
        {ω | (d : ℝ≥0∞) ^ 2 ≤ (totalSup (stoppedProcess M σ) ω) ^ 2} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      exact (ENNReal.pow_le_pow_left_iff (by norm_num : (2 : ℕ) ≠ 0)).symm
    rw [hset]
    have h1 := mul_meas_ge_le_lintegral₀ hSq_meas ((d : ℝ≥0∞) ^ 2)
    have h2 : (d : ℝ≥0∞) ^ 2 *
        P {ω | (d : ℝ≥0∞) ^ 2 ≤ (totalSup (stoppedProcess M σ) ω) ^ 2} ≤
        4 * (e : ℝ≥0∞) := h1.trans hsq_bound
    have hd2_0 : (d : ℝ≥0∞) ^ 2 ≠ 0 := ENNReal.pow_ne_zero (by exact_mod_cast hd.ne') 2
    have hd2_top : (d : ℝ≥0∞) ^ 2 ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
    calc P {ω | (d : ℝ≥0∞) ^ 2 ≤ (totalSup (stoppedProcess M σ) ω) ^ 2}
        = ((d : ℝ≥0∞) ^ 2)⁻¹ *
            ((d : ℝ≥0∞) ^ 2 *
              P {ω | (d : ℝ≥0∞) ^ 2 ≤ (totalSup (stoppedProcess M σ) ω) ^ 2}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hd2_0 hd2_top, one_mul]
      _ ≤ ((d : ℝ≥0∞) ^ 2)⁻¹ * (4 * (e : ℝ≥0∞)) := mul_le_mul_right h2 _
      _ = 4 * (e : ℝ≥0∞) / (d : ℝ≥0∞) ^ 2 := by rw [div_eq_mul_inv, mul_comm]
  calc P {ω | (d : ℝ≥0∞) ≤ totalSup M ω}
      ≤ P ({ω | (e : ℝ≥0∞) ≤ terminalValue Q ω} ∪
          {ω | (d : ℝ≥0∞) ≤ totalSup (stoppedProcess M σ) ω}) := measure_mono hsubset
    _ ≤ P {ω | (e : ℝ≥0∞) ≤ terminalValue Q ω} +
        P {ω | (d : ℝ≥0∞) ≤ totalSup (stoppedProcess M σ) ω} := measure_union_le _ _
    _ ≤ P {ω | (e : ℝ≥0∞) ≤ terminalValue Q ω} +
        4 * (e : ℝ≥0∞) / (d : ℝ≥0∞) ^ 2 := by
        gcongr

/-! ### Finite-level estimates for arbitrary versions -/

/-- First tail estimate for positive finite levels `e, d`. -/
private lemma measure_terminalValue_ge_le_finite {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hQ : IsCovariation 𝓕 P M M Q) {e d : ℝ≥0} (he : 0 < e) (hd : 0 < d) :
    P {ω | (d : ℝ≥0∞) ≤ terminalValue Q ω} ≤
      P {ω | (e : ℝ≥0∞) ≤ totalSup M ω} + (e : ℝ≥0∞) ^ 2 / (d : ℝ≥0∞) := by
  obtain ⟨M', V, hM', hQ', hM'cont, hM'0, hVcont, hVmono, _, _, hMind, hQind⟩ :=
    exists_continuous_versions h𝓕 hM hM0 hQ
  have hcore := measure_terminalValue_ge_le_continuous h𝓕 hM' hM'0 hM'cont hQ' hVcont hVmono he hd
  have hZeq : P {ω | (d : ℝ≥0∞) ≤ terminalValue Q ω} =
      P {ω | (d : ℝ≥0∞) ≤ terminalValue V ω} := by
    refine measure_congr ?_
    filter_upwards [terminalValue_congr_indistinguishable hQind] with ω hω
    exact congrArg (fun y : ℝ≥0∞ => (d : ℝ≥0∞) ≤ y) hω
  have hWeq : P {ω | (e : ℝ≥0∞) ≤ totalSup M' ω} =
      P {ω | (e : ℝ≥0∞) ≤ totalSup M ω} := by
    refine measure_congr ?_
    filter_upwards [totalSup_congr_indistinguishable hMind] with ω hω
    exact congrArg (fun y : ℝ≥0∞ => (e : ℝ≥0∞) ≤ y) hω.symm
  rw [hZeq, ← hWeq]
  exact hcore

/-- Second tail estimate for positive finite levels `e, d`. -/
private lemma measure_totalSup_ge_le_finite {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hQ : IsCovariation 𝓕 P M M Q) {e d : ℝ≥0} (_he : 0 < e) (hd : 0 < d) :
    P {ω | (d : ℝ≥0∞) ≤ totalSup M ω} ≤
      P {ω | (e : ℝ≥0∞) ≤ terminalValue Q ω} + 4 * (e : ℝ≥0∞) / (d : ℝ≥0∞) ^ 2 := by
  obtain ⟨M', V, hM', hQ', hM'cont, hM'0, hVcont, hVmono, hV0, _, hMind, hQind⟩ :=
    exists_continuous_versions h𝓕 hM hM0 hQ
  have hcore := measure_totalSup_ge_le_continuous h𝓕 hM' hM'0 hM'cont hQ' hVcont hV0 (e := e) hd
  have hWeq : P {ω | (d : ℝ≥0∞) ≤ totalSup M ω} =
      P {ω | (d : ℝ≥0∞) ≤ totalSup M' ω} := by
    refine measure_congr ?_
    filter_upwards [totalSup_congr_indistinguishable hMind] with ω hω
    exact congrArg (fun y : ℝ≥0∞ => (d : ℝ≥0∞) ≤ y) hω
  have hZeq : P {ω | (e : ℝ≥0∞) ≤ terminalValue V ω} =
      P {ω | (e : ℝ≥0∞) ≤ terminalValue Q ω} := by
    refine measure_congr ?_
    filter_upwards [terminalValue_congr_indistinguishable hQind] with ω hω
    exact congrArg (fun y : ℝ≥0∞ => (e : ℝ≥0∞) ≤ y) hω.symm
  rw [hWeq, ← hZeq]
  exact hcore

/-- Aemeasurability of `totalSup M`. -/
private lemma aemeasurable_totalSup_of_isContinuousLocalMartingale {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) :
    AEMeasurable (totalSup M) P :=
  aemeasurable_totalSup M
    (fun t => ((hM.stronglyAdapted t).mono (𝓕.le t)).aemeasurable)
    (hM.continuous.mono fun _ h => h.isRightContinuous)

/-- Aemeasurability of `terminalValue Q`. -/
private lemma aemeasurable_terminalValue_of_isCovariation {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hQ : IsCovariation 𝓕 P M M Q) :
    AEMeasurable (terminalValue Q) P := by
  have hQad : StronglyAdapted 𝓕 Q :=
    stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hQ
  have hQmono : ∀ᵐ ω ∂P, Monotone fun t => Q t ω :=
    (isCovariation_self_monotone h𝓕 hM).1 Q hQ
  have hEq : (fun ω => ⨆ n : ℕ, ENNReal.ofReal (Q (n : ℝ≥0) ω)) =ᵐ[P] terminalValue Q := by
    filter_upwards [hQmono] with ω hω
    exact (Kallenberg.Internal.Compensator.terminalValue_eq_iSup_natCast (fun _ => hω) ω).symm
  exact (aemeasurable_congr hEq).1
    (AEMeasurable.iSup fun n =>
      (((hQad (n : ℝ≥0)).mono (𝓕.le _)).aemeasurable).ennreal_ofReal)

/-! ### Infinite-level reductions -/

/-- First tail estimate when the level of `terminalValue Q` is `∞` and `e` is positive finite. -/
private lemma measure_terminalValue_ge_infty_le {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hQ : IsCovariation 𝓕 P M M Q) {e : ℝ≥0} (he : 0 < e) :
    P {ω | (∞ : ℝ≥0∞) ≤ terminalValue Q ω} ≤
      P {ω | (e : ℝ≥0∞) ≤ totalSup M ω} := by
  have hle : ∀ n : ℕ, P {ω | (∞ : ℝ≥0∞) ≤ terminalValue Q ω} ≤
      P {ω | (e : ℝ≥0∞) ≤ totalSup M ω} + (e : ℝ≥0∞) ^ 2 / ((n + 1 : ℕ) : ℝ≥0∞) := by
    intro n
    have hsub : {ω | (∞ : ℝ≥0∞) ≤ terminalValue Q ω} ⊆
        {ω | (((n + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) ≤ terminalValue Q ω} := by
      intro ω hω
      change (∞ : ℝ≥0∞) ≤ terminalValue Q ω at hω
      change (((n + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) ≤ terminalValue Q ω
      have htop : terminalValue Q ω = ∞ := le_antisymm le_top hω
      rw [htop]
      exact le_top
    refine (measure_mono hsub).trans ?_
    exact measure_terminalValue_ge_le_finite h𝓕 hM hM0 hQ he (Nat.cast_pos.2 (Nat.succ_pos n))
  exact le_of_le_add_tendsto_zero hle
    (tendsto_const_div_nat_succ_zero (ENNReal.pow_ne_top ENNReal.coe_ne_top))

/-- Second tail estimate when the level of `totalSup M` is `∞` and `e` is positive finite. -/
private lemma measure_totalSup_ge_infty_le {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hQ : IsCovariation 𝓕 P M M Q) {e : ℝ≥0} (he : 0 < e) :
    P {ω | (∞ : ℝ≥0∞) ≤ totalSup M ω} ≤
      P {ω | (e : ℝ≥0∞) ≤ terminalValue Q ω} := by
  have hle : ∀ n : ℕ, P {ω | (∞ : ℝ≥0∞) ≤ totalSup M ω} ≤
      P {ω | (e : ℝ≥0∞) ≤ terminalValue Q ω} +
        4 * (e : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞) ^ 2 := by
    intro n
    have hsub : {ω | (∞ : ℝ≥0∞) ≤ totalSup M ω} ⊆
        {ω | (((n + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) ≤ totalSup M ω} := by
      intro ω hω
      change (∞ : ℝ≥0∞) ≤ totalSup M ω at hω
      change (((n + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) ≤ totalSup M ω
      have htop : totalSup M ω = ∞ := le_antisymm le_top hω
      rw [htop]
      exact le_top
    refine (measure_mono hsub).trans ?_
    exact measure_totalSup_ge_le_finite h𝓕 hM hM0 hQ he (Nat.cast_pos.2 (Nat.succ_pos n))
  exact le_of_le_add_tendsto_zero hle
    (tendsto_const_div_sq_nat_succ_zero (ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top))

/-! ### The two public tail estimates -/

/-- First tail estimate: for a continuous local martingale `M` starting at `0`, with
quadratic variation `Q`, and positive levels `ε, δ` in `[0, ∞]`,
`P {[M]_∞ ≥ δ} ≤ P {M* ≥ ε} + ε² / δ`. -/
theorem measure_terminalValue_ge_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (hQ : IsCovariation 𝓕 P M M Q)
    {ε δ : ℝ≥0∞} (hε : 0 < ε) (hδ : 0 < δ) :
    P {ω | δ ≤ terminalValue Q ω} ≤
      P {ω | ε ≤ totalSup M ω} + ε ^ 2 / δ := by
  by_cases hδ_top : δ = ∞
  · subst hδ_top
    simp only [ENNReal.div_top, add_zero]
    by_cases hε_top : ε = ∞
    · subst hε_top
      have hW : AEMeasurable (totalSup M) P :=
        aemeasurable_totalSup_of_isContinuousLocalMartingale (P := P) hM
      have hlim := tendsto_measure_ge_nat_succ_of_aemeasurable (P := P) hW
      refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
      simpa using measure_terminalValue_ge_infty_le h𝓕 hM hM0 hQ
        (e := ((n + 1 : ℕ) : ℝ≥0)) (Nat.cast_pos.2 (Nat.succ_pos n))
    · obtain ⟨e, he_eq⟩ : ∃ e : ℝ≥0, (e : ℝ≥0∞) = ε :=
        ⟨ε.toNNReal, ENNReal.coe_toNNReal hε_top⟩
      have he : 0 < e := by
        rw [← ENNReal.coe_lt_coe, he_eq]
        exact hε
      simpa [he_eq] using measure_terminalValue_ge_infty_le h𝓕 hM hM0 hQ he
  · by_cases hε_top : ε = ∞
    · subst hε_top
      have htop : (∞ : ℝ≥0∞) ^ 2 / δ = ∞ := by
        rw [ENNReal.top_pow (by norm_num : (2 : ℕ) ≠ 0), ENNReal.top_div_of_ne_top hδ_top]
      rw [htop, add_top]
      exact le_top
    · obtain ⟨e, he_eq⟩ : ∃ e : ℝ≥0, (e : ℝ≥0∞) = ε :=
        ⟨ε.toNNReal, ENNReal.coe_toNNReal hε_top⟩
      obtain ⟨d, hd_eq⟩ : ∃ d : ℝ≥0, (d : ℝ≥0∞) = δ :=
        ⟨δ.toNNReal, ENNReal.coe_toNNReal hδ_top⟩
      have he : 0 < e := by
        rw [← ENNReal.coe_lt_coe, he_eq]
        exact hε
      have hd : 0 < d := by
        rw [← ENNReal.coe_lt_coe, hd_eq]
        exact hδ
      simpa [he_eq, hd_eq] using measure_terminalValue_ge_le_finite h𝓕 hM hM0 hQ he hd

/-- Second tail estimate: for a continuous local martingale `M` starting at `0`, with
quadratic variation `Q`, and positive levels `ε, δ` in `[0, ∞]`,
`P {M* ≥ δ} ≤ P {[M]_∞ ≥ ε} + 4 ε / δ²`. -/
theorem measure_totalSup_ge_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (hQ : IsCovariation 𝓕 P M M Q)
    {ε δ : ℝ≥0∞} (hε : 0 < ε) (hδ : 0 < δ) :
    P {ω | δ ≤ totalSup M ω} ≤
      P {ω | ε ≤ terminalValue Q ω} + 4 * ε / δ ^ 2 := by
  by_cases hδ_top : δ = ∞
  · subst hδ_top
    have hδ2 : (∞ : ℝ≥0∞) ^ 2 = ∞ := ENNReal.top_pow (by norm_num)
    simp only [hδ2, ENNReal.div_top, add_zero]
    by_cases hε_top : ε = ∞
    · subst hε_top
      have hZ : AEMeasurable (terminalValue Q) P :=
        aemeasurable_terminalValue_of_isCovariation h𝓕 hM hQ
      have hlim := tendsto_measure_ge_nat_succ_of_aemeasurable (P := P) hZ
      refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
      simpa using measure_totalSup_ge_infty_le h𝓕 hM hM0 hQ
        (e := ((n + 1 : ℕ) : ℝ≥0)) (Nat.cast_pos.2 (Nat.succ_pos n))
    · obtain ⟨e, he_eq⟩ : ∃ e : ℝ≥0, (e : ℝ≥0∞) = ε :=
        ⟨ε.toNNReal, ENNReal.coe_toNNReal hε_top⟩
      have he : 0 < e := by
        rw [← ENNReal.coe_lt_coe, he_eq]
        exact hε
      simpa [he_eq] using measure_totalSup_ge_infty_le h𝓕 hM hM0 hQ he
  · by_cases hε_top : ε = ∞
    · subst hε_top
      have hδ2_top : δ ^ 2 ≠ ∞ := ENNReal.pow_ne_top hδ_top
      have htop : 4 * (∞ : ℝ≥0∞) / δ ^ 2 = ∞ := by
        have h4 : (4 : ℝ≥0∞) * ∞ = ∞ := ENNReal.mul_top (by norm_num)
        rw [h4]
        exact ENNReal.top_div_of_ne_top hδ2_top
      rw [htop, add_top]
      exact le_top
    · obtain ⟨e, he_eq⟩ : ∃ e : ℝ≥0, (e : ℝ≥0∞) = ε :=
        ⟨ε.toNNReal, ENNReal.coe_toNNReal hε_top⟩
      obtain ⟨d, hd_eq⟩ : ∃ d : ℝ≥0, (d : ℝ≥0∞) = δ :=
        ⟨δ.toNNReal, ENNReal.coe_toNNReal hδ_top⟩
      have he : 0 < e := by
        rw [← ENNReal.coe_lt_coe, he_eq]
        exact hε
      have hd : 0 < d := by
        rw [← ENNReal.coe_lt_coe, hd_eq]
        exact hδ
      simpa [he_eq, hd_eq] using measure_totalSup_ge_le_finite h𝓕 hM hM0 hQ he hd

/-! ### The equivalence of convergence in probability -/

/-- For positive `δ, η` in `[0, ∞]`, there is a positive `ε` with `ε² / δ ≤ η / 2`. -/
private lemma exists_pos_sq_div_le {δ η : ℝ≥0∞} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ε ^ 2 / δ ≤ η / 2 := by
  by_cases hδ_top : δ = ∞
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [hδ_top, ENNReal.div_top]
    exact zero_le
  · let ε : ℝ≥0∞ := min 1 (δ * η / 2)
    have hmul_pos : 0 < δ * η / 2 :=
      ENNReal.div_pos (ENNReal.mul_pos hδ.ne' hη.ne').ne' (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    have hε_pos : 0 < ε := lt_min zero_lt_one hmul_pos
    have hε_le_one : ε ≤ 1 := min_le_left _ _
    have hε_le : ε ≤ δ * η / 2 := min_le_right _ _
    have hεsq : ε ^ 2 ≤ ε := by
      calc ε ^ 2 = ε * ε := by rw [pow_two]
        _ ≤ ε * 1 := by gcongr
        _ = ε := by rw [mul_one]
    refine ⟨ε, hε_pos, ?_⟩
    calc ε ^ 2 / δ ≤ ε / δ := ENNReal.div_le_div_right hεsq δ
      _ ≤ (δ * η / 2) / δ := ENNReal.div_le_div_right hε_le δ
      _ = η / 2 := by
          rw [mul_div_assoc, mul_comm δ (η / 2), ENNReal.mul_div_cancel_right hδ.ne' hδ_top]

/-- For positive `δ, η` in `[0, ∞]`, there is a positive `ε` with `4 * ε / δ² ≤ η / 2`. -/
private lemma exists_pos_four_mul_div_sq_le {δ η : ℝ≥0∞} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ 4 * ε / δ ^ 2 ≤ η / 2 := by
  by_cases hδ_top : δ = ∞
  · refine ⟨1, zero_lt_one, ?_⟩
    have hδ2 : (∞ : ℝ≥0∞) ^ 2 = ∞ := ENNReal.top_pow (by norm_num)
    rw [hδ_top, hδ2, ENNReal.div_top]
    exact zero_le
  · let ε : ℝ≥0∞ := δ ^ 2 * (η / 2) / 4
    have hδ2_0 : δ ^ 2 ≠ 0 := ENNReal.pow_ne_zero hδ.ne' 2
    have hδ2_top : δ ^ 2 ≠ ∞ := ENNReal.pow_ne_top hδ_top
    have hη2_pos : 0 < η / 2 := ENNReal.div_pos hη.ne' (by norm_num)
    have hε_pos : 0 < ε :=
      ENNReal.div_pos (ENNReal.mul_pos hδ2_0 hη2_pos.ne').ne' (by norm_num : (4 : ℝ≥0∞) ≠ ∞)
    refine ⟨ε, hε_pos, ?_⟩
    have hcalc : 4 * ε / δ ^ 2 = η / 2 := by
      dsimp only [ε]
      rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      rw [mul_comm (δ ^ 2) (η / 2), ENNReal.mul_div_cancel_right hδ2_0 hδ2_top]
    rw [hcalc]

/-- [kallenberg2021], Proposition 18.6: for continuous local martingales `M n` starting at `0`, with
quadratic variations `Q n`, `sup_t |M n t| → 0` in probability iff `[M n]_∞ → 0` in probability.
Both variables have values in `[0, ∞]`. -/
theorem tendstoInMeasure_totalSup_iff_terminalValue {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q : ℕ → ℝ≥0 → Ω → ℝ} (hM : ∀ n, IsContinuousLocalMartingale 𝓕 P (M n)) (hM0 : ∀ n, ∀ᵐ ω ∂P, M n 0 ω = 0)
    (hQ : ∀ n, IsCovariation 𝓕 P (M n) (M n) (Q n)) :
    TendstoInMeasure P (fun n ↦ totalSup (M n)) atTop (fun _ ↦ 0) ↔
      TendstoInMeasure P (fun n ↦ terminalValue (Q n)) atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_zero_iff, tendstoInMeasure_zero_iff]
  constructor
  · intro hW δ hδ
    rw [ENNReal.tendsto_atTop_zero]
    intro η hη
    obtain ⟨ε, hε, hε_le⟩ := exists_pos_sq_div_le hδ hη
    have hη2 : 0 < η / 2 := ENNReal.div_pos hη.ne' (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp (hW ε hε)) (η / 2) hη2
    refine ⟨N, fun n hn => ?_⟩
    calc P {ω | δ ≤ terminalValue (Q n) ω}
        ≤ P {ω | ε ≤ totalSup (M n) ω} + ε ^ 2 / δ :=
          measure_terminalValue_ge_le h𝓕 (hM n) (hM0 n) (hQ n) hε hδ
      _ ≤ η / 2 + η / 2 := add_le_add (hN n hn) hε_le
      _ = η := ENNReal.add_halves η
  · intro hZ δ hδ
    rw [ENNReal.tendsto_atTop_zero]
    intro η hη
    obtain ⟨ε, hε, hε_le⟩ := exists_pos_four_mul_div_sq_le hδ hη
    have hη2 : 0 < η / 2 := ENNReal.div_pos hη.ne' (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp (hZ ε hε)) (η / 2) hη2
    refine ⟨N, fun n hn => ?_⟩
    calc P {ω | δ ≤ totalSup (M n) ω}
        ≤ P {ω | ε ≤ terminalValue (Q n) ω} + 4 * ε / δ ^ 2 :=
          measure_totalSup_ge_le h𝓕 (hM n) (hM0 n) (hQ n) hε hδ
      _ ≤ η / 2 + η / 2 := add_le_add (hN n hn) hε_le
      _ = η := ENNReal.add_halves η

end Kallenberg.Internal.StochasticCalculus
