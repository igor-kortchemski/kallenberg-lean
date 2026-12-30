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

/-! # Exit estimates and stopping-time helpers for martingales

Exit estimates for bounded continuous martingales and auxiliary measurability and
stopping-time lemmas for running suprema and terminal values.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] stoppedProcess_zero_time

private lemma le_of_continuous_of_debut_lt_top {Ω : Type*} {Y : ℝ≥0 → Ω → ℝ} {ω : Ω} {c : ℝ}
    (hY : Continuous fun t => Y t ω)
    (hρ : debut {p : ℝ≥0 × Ω | c ≤ Y p.1 p.2} ω < ⊤) :
    c ≤ Y (debut {p : ℝ≥0 × Ω | c ≤ Y p.1 p.2} ω).untopA ω := by
  classical
  set S : Set ℝ≥0 := {t | c ≤ Y t ω} with hSdef
  have hSne : S.Nonempty := by
    by_contra h
    have hSempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have himg : {t : ℝ≥0 | (t, ω) ∈ {p : ℝ≥0 × Ω | c ≤ Y p.1 p.2}} = S := by
      ext t; simp [hSdef]
    have htop : debut {p : ℝ≥0 × Ω | c ≤ Y p.1 p.2} ω = ⊤ := by
      simp only [debut, himg, hSempty, Set.image_empty]
      exact WithTop.sInf_empty
    rw [htop] at hρ
    exact lt_irrefl ⊤ hρ
  have hbdd : BddBelow S := OrderBot.bddBelow S
  have hdebut : debut {p : ℝ≥0 × Ω | c ≤ Y p.1 p.2} ω = (((sInf S : ℝ≥0) : WithTop ℝ≥0)) := by
    simp only [debut]
    have heq : {t : ℝ≥0 | (t, ω) ∈ {p : ℝ≥0 × Ω | c ≤ Y p.1 p.2}} = S := by
      ext t; simp [hSdef]
    rw [heq]
    exact (WithTop.coe_sInf' hSne hbdd).symm
  have huntop : (debut {p : ℝ≥0 × Ω | c ≤ Y p.1 p.2} ω).untopA = sInf S := by
    rw [hdebut]
    exact WithTop.untopD_coe 0 _
  rw [huntop]
  by_contra hlt
  push Not at hlt
  have hmem : {u : ℝ≥0 | Y u ω < c} ∈ 𝓝 (sInf S) :=
    hY.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt)
  rw [Metric.mem_nhds_iff] at hmem
  obtain ⟨δ, hδpos, hball⟩ := hmem
  set ε : ℝ≥0 := Real.toNNReal (δ / 2) with hεdef
  have hεcast : (ε : ℝ) = δ / 2 := Real.coe_toNNReal _ (by linarith)
  have hεpos : 0 < ε := by
    rw [← NNReal.coe_pos]
    rw [hεcast]
    linarith
  have hlow : ∀ u ∈ S, sInf S + ε ≤ u := by
    intro u hu
    by_contra hnot
    push Not at hnot
    have hsle : sInf S ≤ u := csInf_le hbdd hu
    have hdist : dist u (sInf S) < δ := by
      rw [NNReal.dist_eq]
      have h1 : ((sInf S : ℝ≥0) : ℝ) ≤ (u : ℝ) := by exact_mod_cast hsle
      have h2 : (u : ℝ) < ((sInf S : ℝ≥0) : ℝ) + (ε : ℝ) := by exact_mod_cast hnot
      rw [abs_of_nonneg (by linarith)]
      linarith
    exact not_lt_of_ge (show c ≤ Y u ω from hu) (hball (Metric.mem_ball.mpr hdist))
  have hle : sInf S + ε ≤ sInf S := le_csInf hSne hlow
  have hlt2 : (sInf S : ℝ≥0) < sInf S + ε := lt_add_of_pos_right _ hεpos
  exact not_lt_of_ge hle hlt2

private lemma le_runningSup_max_iff {Ω : Type*} {N : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hN : Continuous fun t => N t ω) {k : ℝ≥0} {b : ℝ} (hb : 0 < b) :
    ENNReal.ofReal b ≤ runningSup (fun t ω => max (N t ω) 0) k ω ↔
      ∃ t : ℝ≥0, t ≤ k ∧ b ≤ N t ω := by
  classical
  set f : ℝ≥0 → ℝ := fun t => max (N t ω) 0 with hf
  have hfcont : Continuous f := hN.max continuous_const
  have hcomp : IsCompact (Set.Icc (0 : ℝ≥0) k) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ≥0) k).Nonempty := ⟨0, le_rfl, bot_le⟩
  obtain ⟨t0, ht0, hmax⟩ := hcomp.exists_isMaxOn hne hfcont.continuousOn
  rw [isMaxOn_iff] at hmax
  have hrun : runningSup (fun t ω => max (N t ω) 0) k ω = ENNReal.ofReal (f t0) := by
    rw [runningSup]
    apply le_antisymm
    · refine iSup₂_le fun t ht => ?_
      have hle : max (N t ω) 0 ≤ f t0 := by
        rw [hf]
        exact hmax t ⟨bot_le, ht⟩
      have h1 : 0 ≤ max (N t ω) 0 := le_max_right _ _
      calc ‖max (N t ω) 0‖ₑ = ENNReal.ofReal (max (N t ω) 0) := by
            rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg h1]
        _ ≤ ENNReal.ofReal (f t0) := ENNReal.ofReal_le_ofReal hle
    · have hterm : ‖max (N t0 ω) 0‖ₑ = ENNReal.ofReal (f t0) := by
        rw [hf, Real.enorm_eq_ofReal_abs, abs_of_nonneg (le_max_right _ _)]
      rw [← hterm]
      exact le_iSup₂_of_le (f := fun (t : ℝ≥0) (_ : t ≤ k) => ‖max (N t ω) 0‖ₑ) t0 ht0.2 le_rfl
  rw [hrun]
  have hfnn : 0 ≤ f t0 := le_max_right _ _
  rw [ENNReal.ofReal_le_ofReal_iff hfnn]
  rw [hf]
  constructor
  · intro hbft0
    refine ⟨t0, ht0.2, ?_⟩
    have h := hbft0
    rw [le_max_iff] at h
    rcases h with h | h
    · exact h
    · linarith
  · rintro ⟨t, htk, hbt⟩
    have : b ≤ f t := le_trans hbt (le_max_left _ _)
    exact le_trans this (hmax t ⟨bot_le, htk⟩)

/-- Unconditional exit estimate: for a bounded continuous martingale `N` starting from `0`, an
optional time `τ` with `N = 0` on `[0, τ]`, and `a, b > 0`, if on an event `G` one has `N > -a` at
all times and `N` reaches `b` at some time, then `b P G ≤ a P {τ < ∞}`. -/
theorem measure_exit_above_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N 𝓕 P)
    (hNcont : ∀ ω, Continuous fun t => N t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hNzero : ∀ ω, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → N t ω = 0)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    {G : Set Ω} (hGmeas : MeasurableSet G)
    (hGlower : ∀ ω ∈ G, ∀ t : ℝ≥0, -(a : ℝ) < N t ω)
    (hGupper : ∀ ω ∈ G, ∃ t : ℝ≥0, (b : ℝ) ≤ N t ω) :
    ((b : ℝ≥0) : ℝ≥0∞) * P G ≤ ((a : ℝ≥0) : ℝ≥0∞) * P {ω | τ ω < ⊤} := by
  classical
  have nodePComplete : P.IsComplete := h𝓕.isComplete
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hN0 : ∀ ω, N 0 ω = 0 := fun ω => hNzero ω 0 (by simp)
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => max (N t ω / (b : ℝ)) (-(N t ω) / (a : ℝ))
  have hYcont : ∀ ω, Continuous fun t => Y t ω := by
    intro ω
    exact (hNcont ω).div_const (b : ℝ) |>.max ((hNcont ω).neg.div_const (a : ℝ))
  have hYad : StronglyAdapted 𝓕 Y := by
    intro t
    let φ : ℝ → ℝ := fun x => max (x / (b : ℝ)) (-x / (a : ℝ))
    have hφ : Continuous φ := (continuous_id.div_const _).max (continuous_id.neg.div_const _)
    exact hφ.comp_stronglyMeasurable (hN.1 t)
  have hY0 : ∀ ω, Y 0 ω = 0 := by
    intro ω; simp [Y, hN0 ω]
  let ρ : Ω → WithTop ℝ≥0 := debut {p : ℝ≥0 × Ω | (1 : ℝ) ≤ Y p.1 p.2}
  have hρ : IsStoppingTime 𝓕 ρ :=
    isStoppingTime_firstLevel h𝓕 hYad hYcont 1
  have hNrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => N t ω :=
    .of_forall fun ω => (hNcont ω).isRightContinuous
  have hNρmart : Martingale (stoppedProcess N ρ) 𝓕 P :=
    martingale_stoppedProcess_of_rc h𝓕 hN hNrc hρ
  have hτρ : ∀ ω, τ ω ≤ ρ ω := by
    intro ω
    rw [show ρ ω = sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | (1 : ℝ) ≤ Y t ω}) from rfl]
    refine le_sInf ?_
    rintro _ ⟨t, ht, rfl⟩
    by_contra h
    have hlt : (t : WithTop ℝ≥0) < τ ω := lt_of_not_ge h
    have hNt : N t ω = 0 := hNzero ω t hlt.le
    have hYt : Y t ω = 0 := by simp [Y, hNt]
    have ht' : (1 : ℝ) ≤ Y t ω := ht
    linarith
  have h_stopped_ge : ∀ (ω : Ω) (k : ℝ≥0), -(a : ℝ) ≤ stoppedProcess N ρ k ω := by
    intro ω k
    have hYle : stoppedProcess Y ρ k ω ≤ 1 :=
      stoppedProcess_firstLevel_le (Y := Y) (c := 1) (hYcont ω) (by rw [hY0]; norm_num) k
    have hNge : -(a : ℝ) ≤ N ((min k (ρ ω) : WithTop ℝ≥0)).untopA ω := by
      have h1 : -(N ((min k (ρ ω) : WithTop ℝ≥0)).untopA ω) / (a : ℝ) ≤ 1 :=
        (le_max_right _ _).trans hYle
      rw [div_le_one ha'] at h1
      linarith
    simpa only [stoppedProcess] using hNge
  let Npos : ℝ≥0 → Ω → ℝ := fun t ω => max (N t ω) 0
  have hNpos_ae : ∀ t : ℝ≥0, AEMeasurable (Npos t) P := by
    intro t
    have hmeas : Measurable (N t) :=
      ((hN.1 t).mono (𝓕.le t)).measurable
    exact (hmeas.max measurable_const).aemeasurable
  have hNpos_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t => Npos t ω :=
    .of_forall fun ω => ((hNcont ω).max continuous_const).isRightContinuous
  have hrun_meas : ∀ k : ℝ≥0, Measurable fun ω => runningSup Npos k ω := by
    intro k
    exact aemeasurable_iff_measurable.mp (aemeasurable_runningSup Npos hNpos_ae hNpos_rc k)
  let Gk : ℕ → Set Ω := fun k => G ∩ {ω | ENNReal.ofReal (b : ℝ) ≤ runningSup Npos (k : ℝ≥0) ω}
  have hGk_meas : ∀ k : ℕ, MeasurableSet (Gk k) := by
    intro k
    exact hGmeas.inter (measurableSet_le (measurable_const (a := ENNReal.ofReal (b : ℝ))) (hrun_meas (k : ℝ≥0)))
  have hτk_meas : ∀ k : ℕ, MeasurableSet {ω : Ω | τ ω ≤ (k : ℝ≥0)} := by
    intro k
    exact (𝓕.le (k : ℝ≥0)) _ (hτ.measurableSet_le (k : ℝ≥0))
  have hpoint : ∀ (k : ℕ) (ω : Ω),
      (b : ℝ) * (Gk k).indicator (1 : Ω → ℝ) ω -
          (a : ℝ) * ({ω : Ω | τ ω ≤ (k : ℝ≥0)}.indicator (1 : Ω → ℝ) ω) ≤
        stoppedProcess N ρ (k : ℝ≥0) ω := by
    intro k ω
    by_cases hGk : ω ∈ Gk k
    · have hG : ω ∈ G := hGk.1
      have hrunle : ENNReal.ofReal (b : ℝ) ≤ runningSup Npos (k : ℝ≥0) ω := hGk.2
      obtain ⟨t, htk, hbt⟩ := (le_runningSup_max_iff (N := N) (hNcont ω) (k := (k : ℝ≥0)) hb').mp hrunle
      have hYt : (1 : ℝ) ≤ Y t ω := by
        have h1 : (1 : ℝ) ≤ N t ω / (b : ℝ) := by
          rw [le_div_iff₀ hb']
          linarith
        exact h1.trans (le_max_left _ _)
      have hρt : ρ ω ≤ (t : WithTop ℝ≥0) := by
        rw [show ρ ω = sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | (1 : ℝ) ≤ Y t ω}) from rfl]
        exact sInf_le (Set.mem_image_of_mem (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) hYt)
      have hτt : τ ω ≤ (t : WithTop ℝ≥0) := by
        by_contra h
        have hlt : (t : WithTop ℝ≥0) < τ ω := lt_of_not_ge h
        have hNt : N t ω = 0 := hNzero ω t hlt.le
        linarith
      have hτk : τ ω ≤ (k : ℝ≥0) := hτt.trans (WithTop.coe_le_coe.mpr htk)
      have hρk : ρ ω ≤ (k : ℝ≥0) := hρt.trans (WithTop.coe_le_coe.mpr htk)
      have hρfin : ρ ω < ⊤ := lt_of_le_of_lt hρt (WithTop.coe_lt_top t)
      have hρcoe : ((ρ ω).untopA : WithTop ℝ≥0) = ρ ω := by
        cases h : ρ ω with
        | top => exact absurd h hρfin.ne
        | coe r =>
          rw [show (↑r : WithTop ℝ≥0).untopA = r from rfl]
      have hYge1 : (1 : ℝ) ≤ Y (ρ ω).untopA ω :=
        le_of_continuous_of_debut_lt_top (Y := Y) (hYcont ω) (by simpa only [ρ] using hρfin)
      have hYle1 : Y (ρ ω).untopA ω ≤ 1 :=
        le_of_le_firstLevel (Y := Y) (c := 1) (hYcont ω) (by rw [hY0]; norm_num)
          (by simpa only [ρ] using le_of_eq hρcoe)
      have hYeq : Y (ρ ω).untopA ω = 1 := le_antisymm hYle1 hYge1
      have hNs : N (ρ ω).untopA ω = (b : ℝ) := by
        have hNs_le : N (ρ ω).untopA ω ≤ (b : ℝ) := by
          have h1 : N (ρ ω).untopA ω / (b : ℝ) ≤ 1 :=
            (le_max_left _ _).trans (le_of_eq hYeq)
          rwa [div_le_one hb'] at h1
        have hNs_ge : (b : ℝ) ≤ N (ρ ω).untopA ω := by
          by_contra hlt
          have h1 : N (ρ ω).untopA ω / (b : ℝ) < 1 := by
            rw [div_lt_one hb']; linarith
          have h2 : -(N (ρ ω).untopA ω) / (a : ℝ) < 1 := by
            rw [div_lt_one ha']
            linarith [hGlower ω hG ((ρ ω).untopA)]
          have hmaxlt : max (N (ρ ω).untopA ω / (b : ℝ)) (-(N (ρ ω).untopA ω) / (a : ℝ)) < 1 :=
            max_lt h1 h2
          have hmaxeq : max (N (ρ ω).untopA ω / (b : ℝ)) (-(N (ρ ω).untopA ω) / (a : ℝ)) = 1 := by
            simpa only [Y] using hYeq
          linarith
        exact le_antisymm hNs_le hNs_ge
      have hstop : stoppedProcess N ρ (k : ℝ≥0) ω = (b : ℝ) := by
        rw [stoppedProcess_eq_of_ge hρk]
        exact hNs
      rw [Set.indicator_of_mem hGk, Set.indicator_of_mem (show ω ∈ {ω : Ω | τ ω ≤ (k : ℝ≥0)} from hτk), hstop]
      simp only [Pi.one_apply, mul_one]
      linarith [show (0 : ℝ) ≤ (a : ℝ) from le_of_lt ha']
    · by_cases hτk : τ ω ≤ (k : ℝ≥0)
      · have hL : (b : ℝ) * (Gk k).indicator (1 : Ω → ℝ) ω -
            (a : ℝ) * ({ω : Ω | τ ω ≤ (k : ℝ≥0)}.indicator (1 : Ω → ℝ) ω) = -(a : ℝ) := by
          rw [Set.indicator_of_notMem (show ω ∉ Gk k from hGk),
            Set.indicator_of_mem (show ω ∈ {ω : Ω | τ ω ≤ (k : ℝ≥0)} from hτk)]
          simp
        rw [hL]
        exact h_stopped_ge ω (k : ℝ≥0)
      · have hkτ : (k : ℝ≥0) < τ ω := lt_of_not_ge hτk
        have hkρ : (k : ℝ≥0) < ρ ω := lt_of_lt_of_le hkτ (hτρ ω)
        have hL : (b : ℝ) * (Gk k).indicator (1 : Ω → ℝ) ω -
            (a : ℝ) * ({ω : Ω | τ ω ≤ (k : ℝ≥0)}.indicator (1 : Ω → ℝ) ω) = 0 := by
          rw [Set.indicator_of_notMem (show ω ∉ Gk k from hGk),
            Set.indicator_of_notMem (show ω ∉ {ω : Ω | τ ω ≤ (k : ℝ≥0)} from hτk)]
          simp
        rw [hL]
        have hstop0 : stoppedProcess N ρ (k : ℝ≥0) ω = 0 := by
          rw [stoppedProcess_eq_of_le (le_of_lt hkρ)]
          exact hNzero ω (k : ℝ≥0) (le_of_lt hkτ)
        rw [hstop0]
  have hInt_N : ∀ k : ℕ, ∫ ω, stoppedProcess N ρ (k : ℝ≥0) ω ∂P = 0 := by
    intro k
    have hset := hNρmart.setIntegral_eq (i := 0) (j := (k : ℝ≥0)) (Nat.cast_nonneg k) MeasurableSet.univ
    simp only [setIntegral_univ] at hset
    rw [← hset]
    have h0 : stoppedProcess N ρ 0 = fun _ => (0 : ℝ) := by
      funext ω
      rw [stoppedProcess_zero_time, hN0]
    rw [h0]
    simp
  have hInt_f : ∀ k : ℕ, ∫ ω,
      ((b : ℝ) * (Gk k).indicator (1 : Ω → ℝ) ω -
        (a : ℝ) * ({ω : Ω | τ ω ≤ (k : ℝ≥0)}.indicator (1 : Ω → ℝ) ω)) ∂P =
      (b : ℝ) * P.real (Gk k) - (a : ℝ) * P.real {ω : Ω | τ ω ≤ (k : ℝ≥0)} := by
    intro k
    have h1 : Integrable (fun ω => (Gk k).indicator (1 : Ω → ℝ) ω) P :=
      (integrable_const (1 : ℝ)).indicator (hGk_meas k)
    have h2 : Integrable (fun ω => ({ω : Ω | τ ω ≤ (k : ℝ≥0)}.indicator (1 : Ω → ℝ) ω)) P :=
      (integrable_const (1 : ℝ)).indicator (hτk_meas k)
    rw [integral_sub (h1.const_mul (b : ℝ)) (h2.const_mul (a : ℝ)),
      integral_const_mul, integral_const_mul]
    have h1i : ∫ ω, (Gk k).indicator (1 : Ω → ℝ) ω ∂P = P.real (Gk k) := integral_indicator_one (hGk_meas k)
    have h2i : ∫ ω, {ω : Ω | τ ω ≤ (k : ℝ≥0)}.indicator (1 : Ω → ℝ) ω ∂P =
        P.real {ω : Ω | τ ω ≤ (k : ℝ≥0)} := integral_indicator_one (hτk_meas k)
    rw [h1i, h2i]
  have hbound_k : ∀ k : ℕ, (b : ℝ) * P.real (Gk k) ≤ (a : ℝ) * P.real {ω : Ω | τ ω ≤ (k : ℝ≥0)} := by
    intro k
    have hle : ∫ ω, ((b : ℝ) * (Gk k).indicator (1 : Ω → ℝ) ω -
        (a : ℝ) * ({ω : Ω | τ ω ≤ (k : ℝ≥0)}.indicator (1 : Ω → ℝ) ω)) ∂P ≤
        ∫ ω, stoppedProcess N ρ (k : ℝ≥0) ω ∂P := by
      refine integral_mono ?_ (hNρmart.integrable (k : ℝ≥0)) (hpoint k)
      have h1 : Integrable (fun ω => (Gk k).indicator (1 : Ω → ℝ) ω) P :=
        (integrable_const (1 : ℝ)).indicator (hGk_meas k)
      have h2 : Integrable (fun ω => ({ω : Ω | τ ω ≤ (k : ℝ≥0)}.indicator (1 : Ω → ℝ) ω)) P :=
        (integrable_const (1 : ℝ)).indicator (hτk_meas k)
      exact (h1.const_mul (b : ℝ)).sub (h2.const_mul (a : ℝ))
    rw [hInt_f k, hInt_N k] at hle
    linarith
  have hGk_mono : Monotone (Gk : ℕ → Set Ω) := by
    intro k l hkl ω hω
    refine ⟨hω.1, ?_⟩
    have hmono : runningSup Npos (k : ℝ≥0) ω ≤ runningSup Npos (l : ℝ≥0) ω :=
      (monotone_runningSup_and_iSup_eq Npos ω).1 (Nat.cast_le.mpr hkl)
    exact le_trans hω.2 hmono
  have hGk_union : (⋃ k : ℕ, Gk k) = G := by
    ext ω
    constructor
    · intro hω
      rcases Set.mem_iUnion.mp hω with ⟨k, hk⟩
      exact hk.1
    · intro hω
      obtain ⟨t, hbt⟩ := hGupper ω hω
      obtain ⟨k, htk⟩ := exists_nat_ge t
      refine Set.mem_iUnion.mpr ⟨k, hω, ?_⟩
      exact (le_runningSup_max_iff (N := N) (hNcont ω) (k := (k : ℝ≥0)) hb').mpr ⟨t, htk, hbt⟩
  have hGk_tend : Tendsto (fun k : ℕ => P (Gk k)) atTop (𝓝 (P G)) := by
    have h := tendsto_measure_iUnion_atTop (μ := P) hGk_mono
    rw [hGk_union] at h
    exact h
  have hGk_real : Tendsto (fun k : ℕ => P.real (Gk k)) atTop (𝓝 (P.real G)) := by
    exact (ENNReal.tendsto_toReal_iff (fun k => measure_ne_top P _) (measure_ne_top P _)).mpr hGk_tend
  have hτk_mono : Monotone (fun k : ℕ => {ω : Ω | τ ω ≤ (k : ℝ≥0)}) := by
    intro k l hkl ω hω
    have hkl' : (k : ℝ≥0) ≤ (l : ℝ≥0) := by exact_mod_cast hkl
    exact hω.trans (WithTop.coe_le_coe.mpr hkl')
  have hτk_union : (⋃ k : ℕ, {ω : Ω | τ ω ≤ (k : ℝ≥0)}) = {ω | τ ω < ⊤} := by
    ext ω
    constructor
    · intro hω
      rcases Set.mem_iUnion.mp hω with ⟨k, hk⟩
      exact lt_of_le_of_lt hk (WithTop.coe_lt_top (k : ℝ≥0))
    · intro hω
      cases h : τ ω with
      | top => exact absurd h (ne_of_lt hω)
      | coe r =>
        obtain ⟨k, hk⟩ := exists_nat_ge r
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        change τ ω ≤ ((k : ℝ≥0) : WithTop ℝ≥0)
        rw [h]
        exact WithTop.coe_le_coe.mpr hk
  have hτk_tend : Tendsto (fun k : ℕ => P {ω : Ω | τ ω ≤ (k : ℝ≥0)}) atTop (𝓝 (P {ω | τ ω < ⊤})) := by
    have h := tendsto_measure_iUnion_atTop (μ := P) hτk_mono
    rw [hτk_union] at h
    exact h
  have hτk_real : Tendsto (fun k : ℕ => P.real {ω : Ω | τ ω ≤ (k : ℝ≥0)}) atTop
      (𝓝 (P.real {ω | τ ω < ⊤})) := by
    exact (ENNReal.tendsto_toReal_iff (fun k => measure_ne_top P _) (measure_ne_top P _)).mpr hτk_tend
  have hlim : Tendsto (fun k : ℕ => (b : ℝ) * P.real (Gk k) - (a : ℝ) * P.real {ω : Ω | τ ω ≤ (k : ℝ≥0)})
      atTop (𝓝 ((b : ℝ) * P.real G - (a : ℝ) * P.real {ω | τ ω < ⊤})) :=
    (hGk_real.const_mul (b : ℝ)).sub (hτk_real.const_mul (a : ℝ))
  have hreal_le : (b : ℝ) * P.real G ≤ (a : ℝ) * P.real {ω | τ ω < ⊤} := by
    have hle : ∀ k : ℕ, (b : ℝ) * P.real (Gk k) - (a : ℝ) * P.real {ω : Ω | τ ω ≤ (k : ℝ≥0)} ≤ 0 := by
      intro k; linarith [hbound_k k]
    have := le_of_tendsto hlim (Eventually.of_forall hle)
    linarith
  have hG_eq : P G = ENNReal.ofReal (P.real G) := (ENNReal.ofReal_toReal (measure_ne_top P G)).symm
  have hτ_eq : P {ω | τ ω < ⊤} = ENNReal.ofReal (P.real {ω | τ ω < ⊤}) :=
    (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
  rw [hG_eq, hτ_eq]
  have hb_eq : ((b : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (b : ℝ) := by simp
  have ha_eq : ((a : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (a : ℝ) := by simp
  rw [hb_eq, ha_eq, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ (b : ℝ) by positivity),
    ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ (a : ℝ) by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal_le

section Helpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Powers with positive exponent commute with suprema in `ℝ≥0∞`. -/
lemma iSup_rpow_of_pos {a : ℕ → ℝ≥0∞} {p : ℝ} (hp : 0 < p) :
    (⨆ n, a n) ^ p = ⨆ n, a n ^ p :=
  (ENNReal.orderIsoRpow p hp).map_iSup a

/-- If stopping times tend to `⊤` along a path, the suprema of the stopped running suprema tend to
the running supremum. -/
lemma iSup_totalSup_stoppedProcess {M : ℝ≥0 → Ω → ℝ} {ρ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω}
    (hρtop : Tendsto (fun n => ρ n ω) atTop (𝓝 ⊤)) :
    ⨆ n, totalSup (stoppedProcess M (ρ n)) ω = totalSup M ω := by
  apply le_antisymm
  · refine iSup_le fun n => ?_
    refine iSup_le fun t => ?_
    exact le_iSup (fun t => ‖M t ω‖ₑ) ((min (t : WithTop ℝ≥0) (ρ n ω)).untopA)
  · refine iSup_le fun t => ?_
    have hpos : ∀ᶠ n in atTop, (t : WithTop ℝ≥0) < ρ n ω :=
      hρtop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))
    obtain ⟨n, hn⟩ := hpos.exists
    have hval : stoppedProcess M (ρ n) t ω = M t ω := stoppedProcess_eq_of_le (le_of_lt hn)
    have hle : ‖M t ω‖ₑ ≤ totalSup (stoppedProcess M (ρ n)) ω := by
      rw [← hval]
      exact le_iSup (fun s => ‖stoppedProcess M (ρ n) s ω‖ₑ) t
    exact hle.trans (le_iSup (fun n => totalSup (stoppedProcess M (ρ n)) ω) n)

/-- If stopping times tend to `⊤` along a path, the suprema of the terminal values of the stopped
processes tend to the terminal value. -/
lemma iSup_terminalValue_stoppedProcess {Q : ℝ≥0 → Ω → ℝ} {ρ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω}
    (hρtop : Tendsto (fun n => ρ n ω) atTop (𝓝 ⊤)) :
    ⨆ n, terminalValue (stoppedProcess Q (ρ n)) ω = terminalValue Q ω := by
  apply le_antisymm
  · refine iSup_le fun n => ?_
    refine iSup_le fun t => ?_
    exact le_iSup (fun t => ENNReal.ofReal (Q t ω)) ((min (t : WithTop ℝ≥0) (ρ n ω)).untopA)
  · refine iSup_le fun t => ?_
    have hpos : ∀ᶠ n in atTop, (t : WithTop ℝ≥0) < ρ n ω :=
      hρtop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))
    obtain ⟨n, hn⟩ := hpos.exists
    have hval : stoppedProcess Q (ρ n) t ω = Q t ω := stoppedProcess_eq_of_le (le_of_lt hn)
    have hle : ENNReal.ofReal (Q t ω) ≤ terminalValue (stoppedProcess Q (ρ n)) ω := by
      rw [← hval]
      exact le_iSup (fun s => ENNReal.ofReal (stoppedProcess Q (ρ n) s ω)) t
    exact hle.trans (le_iSup (fun n => terminalValue (stoppedProcess Q (ρ n)) ω) n)

/-- The terminal value of a process that is a.e. monotone with a.e. measurable values is a.e.
measurable. -/
lemma aemeasurable_terminalValue_of_ae_mono [P.IsComplete]
    {A : ℝ≥0 → Ω → ℝ}
    (hA : ∀ t, AEMeasurable (A t) P) (hmono : ∀ᵐ ω ∂P, Monotone fun t => A t ω) :
    AEMeasurable (terminalValue A) P := by
  classical
  let N : Set Ω := {ω | ¬ Monotone fun t => A t ω}
  have hN : P N = 0 := ae_iff.mp hmono
  let A' : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ N then 0 else A t ω
  have hA'mono : ∀ ω, Monotone fun t => A' t ω := by
    intro ω
    by_cases h : ω ∈ N
    · simpa only [A', h, ite_true] using (monotone_const : Monotone fun _ : ℝ≥0 => (0 : ℝ))
    · have hmonoω : Monotone fun t => A t ω := not_not.mp h
      simpa only [A', h, ite_false] using hmonoω
  have hA'eq : ∀ᵐ ω ∂P, ∀ t, A' t ω = A t ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN] with ω hω t
    simp only [A', hω, ite_false]
  have hA'ae : ∀ t, AEMeasurable (A' t) P := by
    intro t
    exact (hA t).congr (Filter.EventuallyEq.symm (hA'eq.mono fun ω hω => hω t))
  have hTVeq : terminalValue A' =ᵐ[P] terminalValue A := by
    filter_upwards [hA'eq] with ω hω
    simp only [terminalValue]
    exact iSup_congr fun t => by rw [hω t]
  have hTV' : AEMeasurable (terminalValue A') P := by
    have hEq : terminalValue A' = fun ω => ⨆ n : ℕ, ENNReal.ofReal (A' (n : ℝ≥0) ω) := by
      funext ω
      exact Kallenberg.Internal.Compensator.terminalValue_eq_iSup_natCast hA'mono ω
    rw [hEq]
    refine AEMeasurable.iSup fun n => ?_
    exact ENNReal.measurable_ofReal.comp_aemeasurable (hA'ae (n : ℝ≥0))
  exact hTV'.congr hTVeq

end Helpers

section Helpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Restarting a continuous local martingale and its covariation after an optional time preserves
the covariation relation. -/
lemma isCovariation_restart [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hQ : IsCovariation 𝓕 P M M Q)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsCovariation 𝓕 P
      (fun t ω => M t ω - stoppedProcess M τ t ω)
      (fun t ω => M t ω - stoppedProcess M τ t ω)
      (fun t ω => Q t ω - stoppedProcess Q τ t ω) := by
  let Mτ : ℝ≥0 → Ω → ℝ := stoppedProcess M τ
  let Qτ : ℝ≥0 → Ω → ℝ := stoppedProcess Q τ
  have hMτ : IsContinuousLocalMartingale 𝓕 P Mτ :=
    isContinuousLocalMartingale_stoppedProcess h𝓕 hM hτ
  have hStp := isCovariation_stoppedProcess h𝓕 hM hM hQ hτ
  have hM_Mτ : IsCovariation 𝓕 P M Mτ Qτ := isCovariation_comm.1 hStp.1
  have hMτ_Mτ : IsCovariation 𝓕 P Mτ Mτ Qτ := hStp.2
  have hA : IsCovariation 𝓕 P (fun t ω => M t ω - Mτ t ω) M
      (fun t ω => Q t ω - Qτ t ω) := by
    have h := isCovariation_linear h𝓕 hM hMτ hM hQ hStp.1 (1 : ℝ) (-1 : ℝ)
    refine IsCovariation.congr h𝓕 h ?_ ?_ ?_
    · exact .of_forall fun ω t => by ring
    · exact .of_forall fun ω t => rfl
    · exact .of_forall fun ω t => by ring
  have hB : IsCovariation 𝓕 P (fun t ω => M t ω - Mτ t ω) Mτ (fun _ _ => (0 : ℝ)) := by
    have h := isCovariation_linear h𝓕 hM hMτ hMτ hM_Mτ hMτ_Mτ (1 : ℝ) (-1 : ℝ)
    refine IsCovariation.congr h𝓕 h ?_ ?_ ?_
    · exact .of_forall fun ω t => by ring
    · exact .of_forall fun ω t => rfl
    · exact .of_forall fun ω t => by ring
  have hMneg : IsContinuousLocalMartingale 𝓕 P (fun t ω => -Mτ t ω) := by
    simpa only [neg_one_mul] using IsContinuousLocalMartingale.const_mul hMτ (-1)
  have hM' : IsContinuousLocalMartingale 𝓕 P (fun t ω => M t ω - Mτ t ω) := by
    simpa only [sub_eq_add_neg] using IsContinuousLocalMartingale.add h𝓕 hM hMneg
  have h := isCovariation_linear_right h𝓕 hM' hM hMτ hA hB (1 : ℝ) (-1 : ℝ)
  refine IsCovariation.congr h𝓕 h ?_ ?_ ?_
  · exact .of_forall fun ω t => rfl
  · exact .of_forall fun ω t => by ring
  · exact .of_forall fun ω t => by ring

/-- For a real-valued function, the map `u ↦ P {u < f}` is measurable. -/
lemma measurable_measure_lt [IsProbabilityMeasure P] (f : Ω → ℝ) :
    Measurable fun u : ℝ => P {ω : Ω | u < f ω} := by
  have h1 : Measurable fun u : ℝ => P.real {ω : Ω | u < f ω} :=
    Antitone.measurable fun u v huv => measureReal_mono fun ω hω => lt_of_le_of_lt huv hω
  have h2 : Measurable fun u : ℝ => ENNReal.ofReal (P.real {ω : Ω | u < f ω}) :=
    ENNReal.measurable_ofReal.comp h1
  have heq : (fun u : ℝ => ENNReal.ofReal (P.real {ω : Ω | u < f ω})) =
      fun u : ℝ => P {ω : Ω | u < f ω} := by
    funext u
    exact ENNReal.ofReal_toReal (measure_ne_top P _)
  rwa [heq] at h2

/-- For a real-valued function, the map `u ↦ P {u ≤ f}` is measurable. -/
lemma measurable_measure_le [IsProbabilityMeasure P] (f : Ω → ℝ) :
    Measurable fun u : ℝ => P {ω : Ω | u ≤ f ω} := by
  have h1 : Measurable fun u : ℝ => P.real {ω : Ω | u ≤ f ω} :=
    Antitone.measurable fun u v huv => measureReal_mono fun ω hω => le_trans huv hω
  have h2 : Measurable fun u : ℝ => ENNReal.ofReal (P.real {ω : Ω | u ≤ f ω}) :=
    ENNReal.measurable_ofReal.comp h1
  have heq : (fun u : ℝ => ENNReal.ofReal (P.real {ω : Ω | u ≤ f ω})) =
      fun u : ℝ => P {ω : Ω | u ≤ f ω} := by
    funext u
    exact ENNReal.ofReal_toReal (measure_ne_top P _)
  rwa [heq] at h2

/-- A uniformly bounded process has running supremum bounded by `ofReal B`. -/
lemma totalSup_le_ofReal_of_abs_le {M : ℝ≥0 → Ω → ℝ} {ω : Ω} {B : ℝ}
    (hM : ∀ t, |M t ω| ≤ B) : totalSup M ω ≤ ENNReal.ofReal B := by
  refine iSup_le fun t => ?_
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hM t)

/-- A process bounded above by `B` has terminal value bounded by `ofReal B`. -/
lemma terminalValue_le_ofReal_of_le {Q : ℝ≥0 → Ω → ℝ} {ω : Ω} {B : ℝ}
    (hQ : ∀ t, Q t ω ≤ B) : terminalValue Q ω ≤ ENNReal.ofReal B := by
  refine iSup_le fun t => ENNReal.ofReal_le_ofReal (hQ t)

/-- For a complete filtration, the real-valued running supremum of a continuous local martingale is
measurable. -/
lemma measurable_totalSup_toReal [IsProbabilityMeasure P] (h𝓕 : 𝓕.IsCompleteFor P)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) :
    Measurable fun ω => (totalSup M ω).toReal := by
  have hP : P.IsComplete := h𝓕.isComplete
  have h1 : AEMeasurable (totalSup M) P :=
    aemeasurable_totalSup M
      (fun t => ((hM.stronglyAdapted t).mono (𝓕.le t)).aemeasurable)
      (hM.continuous.mono fun ω h => h.isRightContinuous)
  exact (aemeasurable_iff_measurable.mp h1).ennreal_toReal

/-- For a complete filtration, the real-valued terminal value of the covariation of a continuous
local martingale is measurable. -/
lemma measurable_terminalValue_toReal [IsProbabilityMeasure P] (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hQ : IsCovariation 𝓕 P M M Q) (hQmono : ∀ ω, Monotone fun t => Q t ω) :
    Measurable fun ω => (terminalValue Q ω).toReal := by
  have hP : P.IsComplete := h𝓕.isComplete
  have hQad : StronglyAdapted 𝓕 Q :=
    stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hQ
  have hmeas : AEMeasurable (terminalValue Q) P := by
    have hEq : terminalValue Q = fun ω => ⨆ n : ℕ, ENNReal.ofReal (Q (n : ℝ≥0) ω) := by
      funext ω
      exact Kallenberg.Internal.Compensator.terminalValue_eq_iSup_natCast (fun ω => hQmono ω) ω
    rw [hEq]
    refine AEMeasurable.iSup fun n => ?_
    exact (ENNReal.measurable_ofReal.comp ((hQad (n : ℝ≥0)).mono (𝓕.le _)).measurable).aemeasurable
  exact (aemeasurable_iff_measurable.mp hmeas).ennreal_toReal

end Helpers

end Kallenberg.Internal.StochasticCalculus
