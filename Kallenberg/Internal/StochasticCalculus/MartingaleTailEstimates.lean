/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.MartingaleExitEstimates

/-! # Tail estimates for bounded martingales

Upper and lower tail estimates comparing the running supremum of a bounded martingale
with the terminal value of its covariation.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] stoppedProcess_zero_time

private lemma real_of_exit_inequality {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {a b : ℝ≥0} {G H : Set Ω}
    (h : ((b : ℝ≥0) : ℝ≥0∞) * P G ≤ ((a : ℝ≥0) : ℝ≥0∞) * P H) :
    (b : ℝ) * P.real G ≤ (a : ℝ) * P.real H := by
  have hb : ((b : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (b : ℝ) := by simp
  have ha : ((a : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (a : ℝ) := by simp
  have hG : P G = ENNReal.ofReal (P.real G) := (ENNReal.ofReal_toReal (measure_ne_top P G)).symm
  have hH : P H = ENNReal.ofReal (P.real H) := (ENNReal.ofReal_toReal (measure_ne_top P H)).symm
  rw [hb, ha, hG, hH, ← ENNReal.ofReal_mul (NNReal.coe_nonneg b),
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg a)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg a) measureReal_nonneg)).mp h

private lemma ennreal_measure_inequality_of_real {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C : Set Ω} {coeff : ℝ≥0}
    (h : P.real A ≤ P.real B + (coeff : ℝ) * P.real C) :
    P A ≤ P B + ((coeff : ℝ≥0) : ℝ≥0∞) * P C := by
  have h1 : ENNReal.ofReal (P.real A) ≤ ENNReal.ofReal (P.real B + (coeff : ℝ) * P.real C) :=
    ENNReal.ofReal_le_ofReal h
  have h2 : ENNReal.ofReal (P.real B + (coeff : ℝ) * P.real C) =
      ENNReal.ofReal (P.real B) + ENNReal.ofReal ((coeff : ℝ) * P.real C) :=
    ENNReal.ofReal_add measureReal_nonneg (mul_nonneg (NNReal.coe_nonneg coeff) measureReal_nonneg)
  have h3 : ENNReal.ofReal ((coeff : ℝ) * P.real C) =
      ((coeff : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (P.real C) := by
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg coeff)]
    congr 1
    exact ENNReal.ofReal_coe_nnreal
  have hA : ENNReal.ofReal (P.real A) = P A := ENNReal.ofReal_toReal (measure_ne_top P A)
  have hB : ENNReal.ofReal (P.real B) = P B := ENNReal.ofReal_toReal (measure_ne_top P B)
  have hC : ENNReal.ofReal (P.real C) = P C := ENNReal.ofReal_toReal (measure_ne_top P C)
  rw [h2, h3, hA, hB, hC] at h1
  exact h1

/-- Upper tail estimate for a bounded continuous local martingale: the probability that `4 u` is
below the squared running supremum is bounded by the probability that `c u` is below the terminal
covariation plus a multiple of the probability that `u` is below the squared running supremum. -/
lemma measure_totalSup_sq_gt_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q : ℝ≥0 → Ω → ℝ} {B : ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hMcont : ∀ ω, Continuous fun t => M t ω)
    (hM0 : ∀ ω, M 0 ω = 0)
    (hMbdd : ∀ ω t, |M t ω| ≤ B)
    (hQ : IsCovariation 𝓕 P M M Q)
    (hQcont : ∀ ω, Continuous fun t => Q t ω)
    (hQmono : ∀ ω, Monotone fun t => Q t ω)
    (hQ0 : ∀ ω, Q 0 ω = 0)
    (hQbdd : ∀ ω t, |Q t ω| ≤ B)
    {c : ℝ≥0} (hc : 0 < c) (hc1 : c < 1)
    {u : ℝ} (hu : 0 < u) :
    P {ω | 4 * u < ((totalSup M ω).toReal) ^ 2} ≤
      P {ω | (c : ℝ) * u ≤ (terminalValue Q ω).toReal} +
        ((c / (1 - c) : ℝ≥0) : ℝ≥0∞) * P {ω | u ≤ ((totalSup M ω).toReal) ^ 2} := by
  classical
  let s : Ω → ℝ := fun ω => (totalSup M ω).toReal
  let r : Ω → ℝ := fun ω => (terminalValue Q ω).toReal
  have hs_meas : Measurable s := measurable_totalSup_toReal h𝓕 hM
  have hr_meas : Measurable r := measurable_terminalValue_toReal h𝓕 hM hQ hQmono
  have hSfin : ∀ ω, totalSup M ω < ⊤ := fun ω =>
    lt_of_le_of_lt (totalSup_le_ofReal_of_abs_le (hMbdd ω)) ENNReal.ofReal_lt_top
  have hRfin : ∀ ω, terminalValue Q ω < ⊤ := fun ω =>
    lt_of_le_of_lt (terminalValue_le_ofReal_of_le (fun t => (abs_le.mp (hQbdd ω t)).2))
      ENNReal.ofReal_lt_top
  have hs_nn : ∀ ω, 0 ≤ s ω := fun ω => ENNReal.toReal_nonneg
  have hr_nn : ∀ ω, 0 ≤ r ω := fun ω => ENNReal.toReal_nonneg
  have hs_eq : ∀ ω, ENNReal.ofReal (s ω) = totalSup M ω := fun ω => ENNReal.ofReal_toReal (hSfin ω).ne
  have hr_eq : ∀ ω, ENNReal.ofReal (r ω) = terminalValue Q ω := fun ω => ENNReal.ofReal_toReal (hRfin ω).ne
  -- level time τ
  let τ : Ω → WithTop ℝ≥0 := debut {p : ℝ≥0 × Ω | u ≤ (M p.1 p.2) ^ 2}
  have hτ : IsStoppingTime 𝓕 τ := by
    refine isStoppingTime_firstLevel h𝓕 (Y := fun t ω => (M t ω) ^ 2) ?_ ?_ u
    · intro t
      exact (hM.stronglyAdapted t).pow 2
    · intro ω
      exact (hMcont ω).pow 2
  -- restarted process
  let M' : ℝ≥0 → Ω → ℝ := fun t ω => M t ω - stoppedProcess M τ t ω
  let Q' : ℝ≥0 → Ω → ℝ := fun t ω => Q t ω - stoppedProcess Q τ t ω
  let N : ℝ≥0 → Ω → ℝ := fun t ω => (M' t ω) ^ 2 - Q' t ω
  have hCov' : IsCovariation 𝓕 P M' M' Q' := isCovariation_restart h𝓕 hM hQ hτ
  have hNloc : IsLocalMartingale 𝓕 P N := by
    have h := hCov'.isLocalMartingale
    refine IsLocalMartingale.congr_indistinguishable h𝓕 h ?_
    exact .of_forall fun ω t => by simp only [N, M', Q']; ring
  have hMbdd_restart : ∀ ω t, |M' t ω| ≤ 2 * B := by
    intro ω t
    have h1 : |M t ω| ≤ B := hMbdd ω t
    have h2 : |stoppedProcess M τ t ω| ≤ B := by
      have := hMbdd ω ((min t (τ ω) : WithTop ℝ≥0)).untopA
      simpa only [stoppedProcess] using this
    calc |M' t ω| = |M t ω - stoppedProcess M τ t ω| := rfl
      _ ≤ |M t ω| + |stoppedProcess M τ t ω| := abs_sub _ _
      _ ≤ B + B := add_le_add h1 h2
      _ = 2 * B := by ring
  have hQbdd_restart : ∀ ω t, |Q' t ω| ≤ 2 * B := by
    intro ω t
    have h1 : |Q t ω| ≤ B := hQbdd ω t
    have h2 : |stoppedProcess Q τ t ω| ≤ B := by
      have := hQbdd ω ((min t (τ ω) : WithTop ℝ≥0)).untopA
      simpa only [stoppedProcess] using this
    calc |Q' t ω| = |Q t ω - stoppedProcess Q τ t ω| := rfl
      _ ≤ |Q t ω| + |stoppedProcess Q τ t ω| := abs_sub _ _
      _ ≤ B + B := add_le_add h1 h2
      _ = 2 * B := by ring
  have hNbdd : ∀ ω t, |N t ω| ≤ (2 * B) ^ 2 + 2 * B := by
    intro ω t
    calc |N t ω| = |(M' t ω) ^ 2 - Q' t ω| := rfl
      _ ≤ |(M' t ω) ^ 2| + |Q' t ω| := abs_sub _ _
      _ = |M' t ω| ^ 2 + |Q' t ω| := by rw [abs_pow]
      _ ≤ (2 * B) ^ 2 + 2 * B := by
          exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) (hMbdd_restart ω t) 2) (hQbdd_restart ω t)
  have hNmart : Martingale N 𝓕 P :=
    martingale_of_isLocalMartingale_of_bounded hNloc (.of_forall hNbdd)
  have hNcont : ∀ ω, Continuous fun t => N t ω := by
    intro ω
    have hM'c : Continuous fun t => M' t ω :=
      (hMcont ω).sub (continuous_stoppedProcess (hMcont ω) τ)
    have hQ'c : Continuous fun t => Q' t ω :=
      (hQcont ω).sub (continuous_stoppedProcess (hQcont ω) τ)
    exact (hM'c.pow 2).sub hQ'c
  have hNzero : ∀ (ω : Ω) (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ ω → N t ω = 0 := by
    intro ω t ht
    have hMτ : stoppedProcess M τ t ω = M t ω := stoppedProcess_eq_of_le ht
    have hQτ : stoppedProcess Q τ t ω = Q t ω := stoppedProcess_eq_of_le ht
    simp only [N, M', Q', hMτ, hQτ, sub_self, zero_pow two_ne_zero]
  -- constants a, b
  let a : ℝ≥0 := Real.toNNReal ((c : ℝ) * u)
  let b : ℝ≥0 := Real.toNNReal ((1 - (c : ℝ)) * u)
  have hcu_pos : 0 < (c : ℝ) * u := mul_pos (NNReal.coe_pos.mpr hc) hu
  have h1c_pos : 0 < 1 - (c : ℝ) := sub_pos.mpr (by exact_mod_cast hc1)
  have hbu_pos : 0 < (1 - (c : ℝ)) * u := mul_pos h1c_pos hu
  have ha_cast : (a : ℝ) = (c : ℝ) * u := Real.coe_toNNReal _ hcu_pos.le
  have hb_cast : (b : ℝ) = (1 - (c : ℝ)) * u := Real.coe_toNNReal _ hbu_pos.le
  have ha : 0 < a := by
    rw [← NNReal.coe_pos, ha_cast]; exact hcu_pos
  have hb : 0 < b := by
    rw [← NNReal.coe_pos, hb_cast]; exact hbu_pos
  -- facts about Q'
  have hQ_le_r : ∀ ω t, Q t ω ≤ r ω := by
    intro ω t
    have hQnn : 0 ≤ Q t ω := by
      simpa only [hQ0 ω] using hQmono ω (show (0 : ℝ≥0) ≤ t from bot_le)
    have h1 : ENNReal.ofReal (Q t ω) ≤ terminalValue Q ω :=
      le_iSup (fun t => ENNReal.ofReal (Q t ω)) t
    rw [← hr_eq ω] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (hr_nn ω)).mp h1
  have hQ'_nonneg : ∀ ω t, 0 ≤ Q' t ω := by
    intro ω t
    have hle : ((min t (τ ω) : WithTop ℝ≥0)).untopA ≤ t := by
      rw [← WithTop.coe_le_coe, coe_untopA_min]
      exact min_le_left _ _
    have hQmon := hQmono ω hle
    have hQnn : 0 ≤ Q ((min t (τ ω) : WithTop ℝ≥0)).untopA ω := by
      simpa only [hQ0 ω] using hQmono ω ((show (0 : ℝ≥0) ≤ _ from bot_le))
    simp only [Q', stoppedProcess]
    linarith
  have hQ'_le_r : ∀ ω t, Q' t ω ≤ r ω := by
    intro ω t
    have h1 : Q' t ω ≤ Q t ω := by
      have hle : ((min t (τ ω) : WithTop ℝ≥0)).untopA ≤ t := by
        rw [← WithTop.coe_le_coe, coe_untopA_min]
        exact min_le_left _ _
      have hQmon := hQmono ω hle
      have hQnn : 0 ≤ Q ((min t (τ ω) : WithTop ℝ≥0)).untopA ω := by
        simpa only [hQ0 ω] using hQmono ω ((show (0 : ℝ≥0) ≤ _ from bot_le))
      simp only [Q', stoppedProcess]
      linarith
    exact h1.trans (hQ_le_r ω t)
  -- the good event G
  let G : Set Ω := {ω | 4 * u < s ω ^ 2 ∧ r ω < (c : ℝ) * u}
  have hGmeas : MeasurableSet G := by
    have h1 : MeasurableSet {ω : Ω | (4 : ℝ) * u < s ω ^ 2} :=
      measurableSet_lt (f := fun _ : Ω => (4 : ℝ) * u) (g := fun ω => s ω ^ 2)
        measurable_const (hs_meas.pow_const 2)
    have h2 : MeasurableSet {ω : Ω | r ω < (c : ℝ) * u} :=
      measurableSet_lt (f := r) (g := fun _ : Ω => (c : ℝ) * u) hr_meas measurable_const
    exact h1.inter h2
  have hGlower : ∀ ω ∈ G, ∀ t : ℝ≥0, -(a : ℝ) < N t ω := by
    intro ω hωG t
    have hQ'lt : Q' t ω < (c : ℝ) * u := lt_of_le_of_lt (hQ'_le_r ω t) hωG.2
    have hN : N t ω = (M' t ω) ^ 2 - Q' t ω := rfl
    rw [hN, ha_cast]
    have hsq : 0 ≤ (M' t ω) ^ 2 := sq_nonneg _
    linarith
  have hGupper : ∀ ω ∈ G, ∃ t : ℝ≥0, (b : ℝ) ≤ N t ω := by
    intro ω hωG
    have hs_gt : 2 * Real.sqrt u < s ω := by
      have hsq : (2 * Real.sqrt u) ^ 2 < s ω ^ 2 := by
        have h4 : (2 * Real.sqrt u) ^ 2 = 4 * u := by
          rw [mul_pow, Real.sq_sqrt hu.le]; ring
        rw [h4]
        exact hωG.1
      exact (sq_lt_sq₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg u)) (hs_nn ω)).mp hsq
    have hWlt : ENNReal.ofReal (2 * Real.sqrt u) < totalSup M ω := by
      rw [← hs_eq ω]
      have hpos : 0 < s ω := lt_trans (mul_pos (by norm_num) (Real.sqrt_pos.mpr hu)) hs_gt
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hs_gt
    obtain ⟨t, htW⟩ : ∃ t : ℝ≥0, ENNReal.ofReal (2 * Real.sqrt u) < ‖M t ω‖ₑ := by
      by_contra h
      push Not at h
      exact not_lt_of_ge (iSup_le h) hWlt
    have hMt_gt : 2 * Real.sqrt u < |M t ω| := by
      have h1 : ENNReal.ofReal (2 * Real.sqrt u) < ENNReal.ofReal |M t ω| := by
        simpa only [Real.enorm_eq_ofReal_abs] using htW
      have hqpos : 0 < |M t ω| := by
        by_contra h
        push Not at h
        have hzero : |M t ω| = 0 := le_antisymm h (abs_nonneg _)
        rw [hzero] at h1
        simp at h1
      exact (ENNReal.ofReal_lt_ofReal_iff hqpos).mp h1
    have hτt : τ ω < (t : WithTop ℝ≥0) := by
      by_contra h
      have htτ : (t : WithTop ℝ≥0) ≤ τ ω := le_of_not_gt h
      have hMt2 : (M t ω) ^ 2 ≤ u := by
        have := le_of_le_firstLevel (Y := fun t ω => (M t ω) ^ 2) (c := u) ((hMcont ω).pow 2)
          (by simp [hM0 ω, hu.le]) htτ
        simpa only [τ] using this
      have hMt_le : |M t ω| ≤ Real.sqrt u := by
        have hsq : |M t ω| ^ 2 ≤ u := by rwa [sq_abs]
        have hsqrt : Real.sqrt (|M t ω| ^ 2) ≤ Real.sqrt u := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (abs_nonneg _)] at hsqrt
      have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
      linarith
    have hτfin : τ ω < ⊤ := lt_trans hτt (WithTop.coe_lt_top t)
    have hτcoe : ((τ ω).untopA : WithTop ℝ≥0) = τ ω := by
      cases h : τ ω with
      | top => exact absurd h hτfin.ne
      | coe r => rw [show (↑r : WithTop ℝ≥0).untopA = r from rfl]
    have hMs_le : |M ((τ ω).untopA) ω| ≤ Real.sqrt u := by
      have hm2 : (M ((τ ω).untopA) ω) ^ 2 ≤ u := by
        have := le_of_le_firstLevel (Y := fun t ω => (M t ω) ^ 2) (c := u) ((hMcont ω).pow 2)
          (by simp [hM0 ω, hu.le]) (le_of_eq hτcoe)
        simpa only [τ] using this
      have hsq : |M ((τ ω).untopA) ω| ^ 2 ≤ u := by rwa [sq_abs]
      have hsqrt : Real.sqrt (|M ((τ ω).untopA) ω| ^ 2) ≤ Real.sqrt u := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (abs_nonneg _)] at hsqrt
    have hstoppedM : stoppedProcess M τ t ω = M ((τ ω).untopA) ω :=
      stoppedProcess_eq_of_ge (le_of_lt hτt)
    have hM'abs : Real.sqrt u < |M' t ω| := by
      have hsub : |M' t ω| = |M t ω - M ((τ ω).untopA) ω| := by
        simp only [M', hstoppedM]
      rw [hsub]
      have hineq : |M t ω| - |M ((τ ω).untopA) ω| ≤ |M t ω - M ((τ ω).untopA) ω| :=
        abs_sub_abs_le_abs_sub _ _
      linarith
    have hM'2 : u < (M' t ω) ^ 2 := by
      have hsq : (Real.sqrt u) ^ 2 < |M' t ω| ^ 2 :=
        (sq_lt_sq₀ (Real.sqrt_nonneg u) (abs_nonneg _)).mpr hM'abs
      rwa [Real.sq_sqrt hu.le, sq_abs] at hsq
    have hQ'lt : Q' t ω < (c : ℝ) * u := lt_of_le_of_lt (hQ'_le_r ω t) hωG.2
    have hNgt : (1 - (c : ℝ)) * u < N t ω := by
      have hN : N t ω = (M' t ω) ^ 2 - Q' t ω := rfl
      rw [hN]
      linarith
    refine ⟨t, ?_⟩
    rw [hb_cast]
    exact le_of_lt hNgt
  have hexit := measure_exit_above_le h𝓕 hNmart hNcont hτ hNzero ha hb hGmeas hGlower hGupper
  have hreal := real_of_exit_inequality hexit
  -- measure comparisons
  let A : Set Ω := {ω | 4 * u < s ω ^ 2}
  let Bset : Set Ω := {ω | (c : ℝ) * u ≤ r ω}
  let Cset : Set Ω := {ω | u ≤ s ω ^ 2}
  have hA_sub : A ⊆ Bset ∪ G := by
    intro ω hω
    by_cases hB : ω ∈ Bset
    · exact Or.inl hB
    · exact Or.inr ⟨hω, lt_of_not_ge hB⟩
  have hAG : P.real A ≤ P.real Bset + P.real G :=
    (measureReal_mono hA_sub).trans (measureReal_union_le Bset G)
  have habs_le_s : ∀ ω t, |M t ω| ≤ s ω := by
    intro ω t
    have h1 : ‖M t ω‖ₑ ≤ totalSup M ω := le_iSup (fun t => ‖M t ω‖ₑ) t
    rw [Real.enorm_eq_ofReal_abs, ← hs_eq ω] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (hs_nn ω)).mp h1
  have hτC : {ω | τ ω < ⊤} ⊆ Cset := by
    intro ω hω
    have hSne : ∃ t : ℝ≥0, u ≤ (M t ω) ^ 2 := by
      by_contra h
      push Not at h
      have hSempty : {t : ℝ≥0 | (t, ω) ∈ {p : ℝ≥0 × Ω | u ≤ (M p.1 p.2) ^ 2}} = ∅ := by
        ext t; simp [h t]
      have htop : τ ω = ⊤ := by
        simp only [τ, debut, hSempty, Set.image_empty]
        exact WithTop.sInf_empty
      exact hω.ne htop
    obtain ⟨t, ht⟩ := hSne
    have h1 : |M t ω| ^ 2 ≤ s ω ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (habs_le_s ω t) 2
    have h2 : (M t ω) ^ 2 = |M t ω| ^ 2 := (sq_abs (M t ω)).symm
    calc u ≤ (M t ω) ^ 2 := ht
      _ = |M t ω| ^ 2 := h2
      _ ≤ s ω ^ 2 := h1
  have hτC_real : P.real {ω | τ ω < ⊤} ≤ P.real Cset := measureReal_mono hτC
  have hreal2 : (b : ℝ) * P.real A ≤ (b : ℝ) * P.real Bset + (a : ℝ) * P.real Cset := by
    calc (b : ℝ) * P.real A ≤ (b : ℝ) * (P.real Bset + P.real G) :=
          mul_le_mul_of_nonneg_left hAG (NNReal.coe_nonneg b)
      _ = (b : ℝ) * P.real Bset + (b : ℝ) * P.real G := mul_add _ _ _
      _ ≤ (b : ℝ) * P.real Bset + (a : ℝ) * P.real {ω | τ ω < ⊤} := by gcongr
      _ ≤ (b : ℝ) * P.real Bset + (a : ℝ) * P.real Cset := by gcongr
  have hcoeff_cast : (((c / (1 - c) : ℝ≥0)) : ℝ) = (c : ℝ) / (1 - (c : ℝ)) := by
    rw [NNReal.coe_div, NNReal.coe_sub hc1.le]
    norm_num
  have hcoeff_real : P.real A ≤ P.real Bset + (((c / (1 - c) : ℝ≥0)) : ℝ) * P.real Cset := by
    rw [hcoeff_cast]
    have hmul : (1 - (c : ℝ)) * P.real A ≤
        (1 - (c : ℝ)) * (P.real Bset + (c : ℝ) / (1 - (c : ℝ)) * P.real Cset) := by
      have h1 : (1 - (c : ℝ)) * P.real A = (1 / u) * ((b : ℝ) * P.real A) := by
        rw [hb_cast]; field_simp [hu.ne']
      have h2 : (1 - (c : ℝ)) * (P.real Bset + (c : ℝ) / (1 - (c : ℝ)) * P.real Cset) =
          (1 / u) * ((b : ℝ) * P.real Bset + (a : ℝ) * P.real Cset) := by
        rw [hb_cast, ha_cast]; field_simp [hu.ne', h1c_pos.ne']
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hreal2 (by positivity)
    exact (mul_le_mul_iff_right₀ h1c_pos).mp hmul
  exact ennreal_measure_inequality_of_real (A := A) (B := Bset) (C := Cset) hcoeff_real

/-- Lower tail estimate for a bounded continuous local martingale: the probability that `2 u` is
below the terminal covariation is bounded by the probability that `c u` is below the squared running
supremum plus a multiple of the probability that `u` is below the terminal covariation. -/
lemma measure_terminalValue_gt_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q : ℝ≥0 → Ω → ℝ} {B : ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hMcont : ∀ ω, Continuous fun t => M t ω)
    (_hM0 : ∀ ω, M 0 ω = 0)
    (hMbdd : ∀ ω t, |M t ω| ≤ B)
    (hQ : IsCovariation 𝓕 P M M Q)
    (hQcont : ∀ ω, Continuous fun t => Q t ω)
    (hQmono : ∀ ω, Monotone fun t => Q t ω)
    (hQ0 : ∀ ω, Q 0 ω = 0)
    (hQbdd : ∀ ω t, |Q t ω| ≤ B)
    {c : ℝ≥0} (hc : 0 < c) (hc4 : 4 * c < 1)
    {u : ℝ} (hu : 0 < u) :
    P {ω | 2 * u < (terminalValue Q ω).toReal} ≤
      P {ω | (c : ℝ) * u ≤ ((totalSup M ω).toReal) ^ 2} +
        ((4 * c / (1 - 4 * c) : ℝ≥0) : ℝ≥0∞) * P {ω | u ≤ (terminalValue Q ω).toReal} := by
  classical
  let s : Ω → ℝ := fun ω => (totalSup M ω).toReal
  let r : Ω → ℝ := fun ω => (terminalValue Q ω).toReal
  have hs_meas : Measurable s := measurable_totalSup_toReal h𝓕 hM
  have hr_meas : Measurable r := measurable_terminalValue_toReal h𝓕 hM hQ hQmono
  have hSfin : ∀ ω, totalSup M ω < ⊤ := fun ω =>
    lt_of_le_of_lt (totalSup_le_ofReal_of_abs_le (hMbdd ω)) ENNReal.ofReal_lt_top
  have hRfin : ∀ ω, terminalValue Q ω < ⊤ := fun ω =>
    lt_of_le_of_lt (terminalValue_le_ofReal_of_le (fun t => (abs_le.mp (hQbdd ω t)).2))
      ENNReal.ofReal_lt_top
  have hs_nn : ∀ ω, 0 ≤ s ω := fun ω => ENNReal.toReal_nonneg
  have hr_nn : ∀ ω, 0 ≤ r ω := fun ω => ENNReal.toReal_nonneg
  have hs_eq : ∀ ω, ENNReal.ofReal (s ω) = totalSup M ω := fun ω => ENNReal.ofReal_toReal (hSfin ω).ne
  have hr_eq : ∀ ω, ENNReal.ofReal (r ω) = terminalValue Q ω := fun ω => ENNReal.ofReal_toReal (hRfin ω).ne
  have hQad : StronglyAdapted 𝓕 Q :=
    stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hQ
  -- level time τ at Q = u
  let τ : Ω → WithTop ℝ≥0 := debut {p : ℝ≥0 × Ω | u ≤ Q p.1 p.2}
  have hτ : IsStoppingTime 𝓕 τ :=
    isStoppingTime_firstLevel h𝓕 hQad hQcont u
  let M' : ℝ≥0 → Ω → ℝ := fun t ω => M t ω - stoppedProcess M τ t ω
  let Q' : ℝ≥0 → Ω → ℝ := fun t ω => Q t ω - stoppedProcess Q τ t ω
  let N : ℝ≥0 → Ω → ℝ := fun t ω => Q' t ω - (M' t ω) ^ 2
  have hCov' : IsCovariation 𝓕 P M' M' Q' := isCovariation_restart h𝓕 hM hQ hτ
  have hbase : IsLocalMartingale 𝓕 P (fun t ω => (M' t ω) ^ 2 - Q' t ω) := by
    refine IsLocalMartingale.congr_indistinguishable h𝓕 hCov'.isLocalMartingale ?_
    exact .of_forall fun ω t => by ring
  have hNloc : IsLocalMartingale 𝓕 P N := by
    have hneg := IsLocalMartingale.neg hbase
    refine IsLocalMartingale.congr_indistinguishable h𝓕 hneg ?_
    exact .of_forall fun ω t => by simp only [N]; ring
  have hMbdd_restart : ∀ ω t, |M' t ω| ≤ 2 * B := by
    intro ω t
    have h1 : |M t ω| ≤ B := hMbdd ω t
    have h2 : |stoppedProcess M τ t ω| ≤ B := by
      have := hMbdd ω ((min t (τ ω) : WithTop ℝ≥0)).untopA
      simpa only [stoppedProcess] using this
    calc |M' t ω| = |M t ω - stoppedProcess M τ t ω| := rfl
      _ ≤ |M t ω| + |stoppedProcess M τ t ω| := abs_sub _ _
      _ ≤ B + B := add_le_add h1 h2
      _ = 2 * B := by ring
  have hQbdd_restart : ∀ ω t, |Q' t ω| ≤ 2 * B := by
    intro ω t
    have h1 : |Q t ω| ≤ B := hQbdd ω t
    have h2 : |stoppedProcess Q τ t ω| ≤ B := by
      have := hQbdd ω ((min t (τ ω) : WithTop ℝ≥0)).untopA
      simpa only [stoppedProcess] using this
    calc |Q' t ω| = |Q t ω - stoppedProcess Q τ t ω| := rfl
      _ ≤ |Q t ω| + |stoppedProcess Q τ t ω| := abs_sub _ _
      _ ≤ B + B := add_le_add h1 h2
      _ = 2 * B := by ring
  have hNbdd : ∀ ω t, |N t ω| ≤ 2 * B + (2 * B) ^ 2 := by
    intro ω t
    calc |N t ω| = |Q' t ω - (M' t ω) ^ 2| := rfl
      _ ≤ |Q' t ω| + |(M' t ω) ^ 2| := abs_sub _ _
      _ = |Q' t ω| + |M' t ω| ^ 2 := by rw [abs_pow]
      _ ≤ 2 * B + (2 * B) ^ 2 := by
          exact add_le_add (hQbdd_restart ω t) (pow_le_pow_left₀ (abs_nonneg _) (hMbdd_restart ω t) 2)
  have hNmart : Martingale N 𝓕 P :=
    martingale_of_isLocalMartingale_of_bounded hNloc (.of_forall hNbdd)
  have hNcont : ∀ ω, Continuous fun t => N t ω := by
    intro ω
    have hM'c : Continuous fun t => M' t ω :=
      (hMcont ω).sub (continuous_stoppedProcess (hMcont ω) τ)
    have hQ'c : Continuous fun t => Q' t ω :=
      (hQcont ω).sub (continuous_stoppedProcess (hQcont ω) τ)
    exact hQ'c.sub (hM'c.pow 2)
  have hNzero : ∀ (ω : Ω) (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ ω → N t ω = 0 := by
    intro ω t ht
    have hMτ : stoppedProcess M τ t ω = M t ω := stoppedProcess_eq_of_le ht
    have hQτ : stoppedProcess Q τ t ω = Q t ω := stoppedProcess_eq_of_le ht
    simp only [N, M', Q', hMτ, hQτ, sub_self, zero_pow two_ne_zero]
  -- constants a, b
  let a : ℝ≥0 := Real.toNNReal ((4 * (c : ℝ)) * u)
  let b : ℝ≥0 := Real.toNNReal ((1 - 4 * (c : ℝ)) * u)
  have h4cu_pos : 0 < (4 * (c : ℝ)) * u := mul_pos (mul_pos (by norm_num) (NNReal.coe_pos.mpr hc)) hu
  have h14c_pos : 0 < 1 - 4 * (c : ℝ) := sub_pos.mpr (by exact_mod_cast hc4)
  have hbu_pos : 0 < (1 - 4 * (c : ℝ)) * u := mul_pos h14c_pos hu
  have ha_cast : (a : ℝ) = (4 * (c : ℝ)) * u := Real.coe_toNNReal _ h4cu_pos.le
  have hb_cast : (b : ℝ) = (1 - 4 * (c : ℝ)) * u := Real.coe_toNNReal _ hbu_pos.le
  have ha : 0 < a := by
    rw [← NNReal.coe_pos, ha_cast]; exact h4cu_pos
  have hb : 0 < b := by
    rw [← NNReal.coe_pos, hb_cast]; exact hbu_pos
  -- bounds on M and Q
  have habs_le_s : ∀ ω t, |M t ω| ≤ s ω := by
    intro ω t
    have h1 : ‖M t ω‖ₑ ≤ totalSup M ω := le_iSup (fun t => ‖M t ω‖ₑ) t
    rw [Real.enorm_eq_ofReal_abs, ← hs_eq ω] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (hs_nn ω)).mp h1
  have hM_sq_le : ∀ ω t, (M t ω) ^ 2 ≤ s ω ^ 2 := by
    intro ω t
    calc (M t ω) ^ 2 = |M t ω| ^ 2 := (sq_abs _).symm
      _ ≤ s ω ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (habs_le_s ω t) 2
  have hQ_le_r : ∀ ω t, Q t ω ≤ r ω := by
    intro ω t
    have hQnn : 0 ≤ Q t ω := by
      simpa only [hQ0 ω] using hQmono ω (show (0 : ℝ≥0) ≤ t from bot_le)
    have h1 : ENNReal.ofReal (Q t ω) ≤ terminalValue Q ω :=
      le_iSup (fun t => ENNReal.ofReal (Q t ω)) t
    rw [← hr_eq ω] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (hr_nn ω)).mp h1
  have hQ'_nonneg : ∀ ω t, 0 ≤ Q' t ω := by
    intro ω t
    have hle : ((min t (τ ω) : WithTop ℝ≥0)).untopA ≤ t := by
      rw [← WithTop.coe_le_coe, coe_untopA_min]
      exact min_le_left _ _
    have hQmon := hQmono ω hle
    have hQnn : 0 ≤ Q ((min t (τ ω) : WithTop ℝ≥0)).untopA ω := by
      simpa only [hQ0 ω] using hQmono ω (show (0 : ℝ≥0) ≤ _ from bot_le)
    simp only [Q', stoppedProcess]
    linarith
  -- the good event G
  let G : Set Ω := {ω | 2 * u < r ω ∧ s ω ^ 2 < (c : ℝ) * u}
  have hGmeas : MeasurableSet G := by
    have h1 : MeasurableSet {ω : Ω | 2 * u < r ω} :=
      measurableSet_lt (f := fun _ : Ω => 2 * u) (g := r) measurable_const hr_meas
    have h2 : MeasurableSet {ω : Ω | s ω ^ 2 < (c : ℝ) * u} :=
      measurableSet_lt (f := fun ω => s ω ^ 2) (g := fun _ : Ω => (c : ℝ) * u)
        (hs_meas.pow_const 2) measurable_const
    exact h1.inter h2
  have hGlower : ∀ ω ∈ G, ∀ t : ℝ≥0, -(a : ℝ) < N t ω := by
    intro ω hωG t
    have hMsq : (stoppedProcess M τ t ω) ^ 2 ≤ s ω ^ 2 := by
      simpa only [stoppedProcess] using hM_sq_le ω ((min t (τ ω) : WithTop ℝ≥0)).untopA
    have hM'2 : (M' t ω) ^ 2 < 4 * ((c : ℝ) * u) := by
      have hsub : (M' t ω) ^ 2 = (M t ω - stoppedProcess M τ t ω) ^ 2 := rfl
      rw [hsub]
      have hsq_sub : (M t ω - stoppedProcess M τ t ω) ^ 2 ≤
          2 * (M t ω) ^ 2 + 2 * (stoppedProcess M τ t ω) ^ 2 := by
        simp only [stoppedProcess]
        nlinarith [sq_nonneg (M t ω + M ((min t (τ ω) : WithTop ℝ≥0)).untopA ω)]
      have h1 := hM_sq_le ω t
      have h2 := hωG.2
      linarith
    have hQ'nn := hQ'_nonneg ω t
    have hN : N t ω = Q' t ω - (M' t ω) ^ 2 := rfl
    rw [hN, ha_cast]
    linarith
  have hGupper : ∀ ω ∈ G, ∃ t : ℝ≥0, (b : ℝ) ≤ N t ω := by
    intro ω hωG
    have hRgt : ENNReal.ofReal (2 * u) < terminalValue Q ω := by
      rw [← hr_eq ω]
      have hpos : 0 < r ω := lt_trans (mul_pos (by norm_num) hu) hωG.1
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hωG.1
    obtain ⟨t, htQ⟩ : ∃ t : ℝ≥0, ENNReal.ofReal (2 * u) < ENNReal.ofReal (Q t ω) := by
      by_contra h
      push Not at h
      exact not_lt_of_ge (iSup_le h) hRgt
    have hQt_gt : 2 * u < Q t ω := by
      have hpos : 0 < ENNReal.ofReal (Q t ω) :=
        lt_trans (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) hu)) htQ
      have hqpos : 0 < Q t ω := ENNReal.ofReal_pos.mp hpos
      exact (ENNReal.ofReal_lt_ofReal_iff hqpos).mp htQ
    have hτt : τ ω < (t : WithTop ℝ≥0) := by
      by_contra h
      have htτ : (t : WithTop ℝ≥0) ≤ τ ω := le_of_not_gt h
      have hQt_le : Q t ω ≤ u := by
        have := le_of_le_firstLevel (Y := Q) (c := u) (hQcont ω)
          (by rw [hQ0 ω]; exact hu.le) htτ
        simpa only [τ] using this
      linarith
    have hτfin : τ ω < ⊤ := lt_trans hτt (WithTop.coe_lt_top t)
    have hτcoe : ((τ ω).untopA : WithTop ℝ≥0) = τ ω := by
      cases h : τ ω with
      | top => exact absurd h hτfin.ne
      | coe r => rw [show (↑r : WithTop ℝ≥0).untopA = r from rfl]
    have hQτ_le : Q ((τ ω).untopA) ω ≤ u := by
      have := le_of_le_firstLevel (Y := Q) (c := u) (hQcont ω)
        (by rw [hQ0 ω]; exact hu.le) (le_of_eq hτcoe)
      simpa only [τ] using this
    have hstoppedQ : stoppedProcess Q τ t ω = Q ((τ ω).untopA) ω :=
      stoppedProcess_eq_of_ge (le_of_lt hτt)
    have hQ'_gt : u < Q' t ω := by
      have hQ' : Q' t ω = Q t ω - Q ((τ ω).untopA) ω := by
        simp only [Q', hstoppedQ]
      rw [hQ']
      linarith
    have hM'2_lt : (M' t ω) ^ 2 < 4 * ((c : ℝ) * u) := by
      have hMsq : (stoppedProcess M τ t ω) ^ 2 ≤ s ω ^ 2 := by
        simpa only [stoppedProcess] using hM_sq_le ω ((min t (τ ω) : WithTop ℝ≥0)).untopA
      have hsub : (M' t ω) ^ 2 = (M t ω - stoppedProcess M τ t ω) ^ 2 := rfl
      rw [hsub]
      have hsq_sub : (M t ω - stoppedProcess M τ t ω) ^ 2 ≤
          2 * (M t ω) ^ 2 + 2 * (stoppedProcess M τ t ω) ^ 2 := by
        simp only [stoppedProcess]
        nlinarith [sq_nonneg (M t ω + M ((min t (τ ω) : WithTop ℝ≥0)).untopA ω)]
      have h1 := hM_sq_le ω t
      have h2 := hωG.2
      linarith
    have hNgt : (1 - 4 * (c : ℝ)) * u < N t ω := by
      have hN : N t ω = Q' t ω - (M' t ω) ^ 2 := rfl
      rw [hN]
      linarith
    refine ⟨t, ?_⟩
    rw [hb_cast]
    exact le_of_lt hNgt
  have hexit := measure_exit_above_le h𝓕 hNmart hNcont hτ hNzero ha hb hGmeas hGlower hGupper
  have hreal := real_of_exit_inequality hexit
  let A : Set Ω := {ω | 2 * u < r ω}
  let Bset : Set Ω := {ω | (c : ℝ) * u ≤ s ω ^ 2}
  let Cset : Set Ω := {ω | u ≤ r ω}
  have hA_sub : A ⊆ Bset ∪ G := by
    intro ω hω
    by_cases hB : ω ∈ Bset
    · exact Or.inl hB
    · exact Or.inr ⟨hω, lt_of_not_ge hB⟩
  have hAG : P.real A ≤ P.real Bset + P.real G :=
    (measureReal_mono hA_sub).trans (measureReal_union_le Bset G)
  have hτC : {ω | τ ω < ⊤} ⊆ Cset := by
    intro ω hω
    have hSne : ∃ t : ℝ≥0, u ≤ Q t ω := by
      by_contra h
      push Not at h
      have hSempty : {t : ℝ≥0 | (t, ω) ∈ {p : ℝ≥0 × Ω | u ≤ Q p.1 p.2}} = ∅ := by
        ext t; simp [h t]
      have htop : τ ω = ⊤ := by
        simp only [τ, debut, hSempty, Set.image_empty]
        exact WithTop.sInf_empty
      exact hω.ne htop
    obtain ⟨t, ht⟩ := hSne
    have h1 : ENNReal.ofReal u ≤ terminalValue Q ω :=
      le_trans (ENNReal.ofReal_le_ofReal ht) (le_iSup (fun t => ENNReal.ofReal (Q t ω)) t)
    rw [← hr_eq ω] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (hr_nn ω)).mp h1
  have hτC_real : P.real {ω | τ ω < ⊤} ≤ P.real Cset := measureReal_mono hτC
  have hreal2 : (b : ℝ) * P.real A ≤ (b : ℝ) * P.real Bset + (a : ℝ) * P.real Cset := by
    calc (b : ℝ) * P.real A ≤ (b : ℝ) * (P.real Bset + P.real G) :=
          mul_le_mul_of_nonneg_left hAG (NNReal.coe_nonneg b)
      _ = (b : ℝ) * P.real Bset + (b : ℝ) * P.real G := mul_add _ _ _
      _ ≤ (b : ℝ) * P.real Bset + (a : ℝ) * P.real {ω | τ ω < ⊤} := by gcongr
      _ ≤ (b : ℝ) * P.real Bset + (a : ℝ) * P.real Cset := by gcongr
  have hcoeff_cast : (((4 * c / (1 - 4 * c) : ℝ≥0)) : ℝ) =
      (4 * (c : ℝ)) / (1 - 4 * (c : ℝ)) := by
    rw [NNReal.coe_div, NNReal.coe_sub hc4.le]
    norm_num
  have hcoeff_real : P.real A ≤ P.real Bset + (((4 * c / (1 - 4 * c) : ℝ≥0)) : ℝ) * P.real Cset := by
    rw [hcoeff_cast]
    have hmul : (1 - 4 * (c : ℝ)) * P.real A ≤
        (1 - 4 * (c : ℝ)) * (P.real Bset + (4 * (c : ℝ)) / (1 - 4 * (c : ℝ)) * P.real Cset) := by
      have h1 : (1 - 4 * (c : ℝ)) * P.real A = (1 / u) * ((b : ℝ) * P.real A) := by
        rw [hb_cast]; field_simp [hu.ne']
      have h2 : (1 - 4 * (c : ℝ)) * (P.real Bset + (4 * (c : ℝ)) / (1 - 4 * (c : ℝ)) * P.real Cset) =
          (1 / u) * ((b : ℝ) * P.real Bset + (a : ℝ) * P.real Cset) := by
        rw [hb_cast, ha_cast]; field_simp [hu.ne', h14c_pos.ne']
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hreal2 (by positivity)
    exact (mul_le_mul_iff_right₀ h14c_pos).mp hmul
  exact ennreal_measure_inequality_of_real (A := A) (B := Bset) (C := Cset) hcoeff_real

end Kallenberg.Internal.StochasticCalculus
