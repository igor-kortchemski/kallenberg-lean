/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.JumpProcess.Paths
public import Kallenberg.Internal.JumpProcess.StrongMarkov
public import Kallenberg.Internal.JumpProcess.RateKernel
public import Kallenberg.Internal.Markov.PathKernel
public import Kallenberg.Internal.Martingale.OptionalTimes
public import Mathlib.Probability.CDF
public import Kallenberg.Internal.Markov.Period

/-! # Auxiliary results ([kallenberg2021], 13.3)

Lemmas for the proofs of the statements of `Kallenberg.JumpProcess.EmbeddedChain`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

set_option linter.style.longFile 0

namespace Kallenberg.Internal.JumpProcess

/-! ### Shifting a pure jump path at its first jump -/

private theorem isPureJumpPath_shiftPath' {S : Type*} {x : ℝ≥0 → S} (hx : IsPureJumpPath x)
    (t : ℝ≥0) : IsPureJumpPath (shiftPath t x) := by
  constructor
  · intro r
    have hcont : Tendsto (fun s : ℝ≥0 => s + t) (𝓝[>] r) (𝓝[>] (r + t)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_id.add continuous_const).tendsto r).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s hs => by
          simpa [add_comm] using add_lt_add_right hs t⟩
    exact hcont.eventually (hx.eventually_right (r + t))
  · intro r
    have hcont : Tendsto (fun s : ℝ≥0 => s + t) (𝓝[<] r) (𝓝[<] (r + t)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_id.add continuous_const).tendsto r).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s hs => by
          simpa [add_comm] using add_lt_add_right hs t⟩
    obtain ⟨a, ha⟩ := hx.eventually_left (r + t)
    exact ⟨a, hcont.eventually ha⟩

private noncomputable def subTop (s : ℝ≥0) (u : WithTop ℝ≥0) : WithTop ℝ≥0 :=
  WithTop.recTopCoe ⊤ (fun v : ℝ≥0 ↦ ((v - s : ℝ≥0) : WithTop ℝ≥0)) u

private theorem subTop_top (s : ℝ≥0) : subTop s ⊤ = ⊤ := by
  rw [subTop, WithTop.recTopCoe_top]

private theorem subTop_coe (s u : ℝ≥0) :
    subTop s (u : WithTop ℝ≥0) = ((u - s : ℝ≥0) : WithTop ℝ≥0) := by
  rw [subTop, WithTop.recTopCoe_coe]

private theorem eq_after_of_jumpTime_succ_eq_top' {S : Type*} {x : ℝ≥0 → S}
    {n : ℕ} {r : ℝ≥0} (h : jumpTime x (n + 1) = (r : WithTop ℝ≥0))
    (hnext : jumpTime x (n + 1 + 1) = ⊤) : ∀ q : ℝ≥0, r ≤ q → x q = x r := by
  have hnext' : nextJump x r = ⊤ := by
    rw [← jumpTime_succ_of_eq_coe h]
    exact hnext
  intro q hq
  exact eq_of_lt_nextJump hq (by rw [hnext']; exact WithTop.coe_lt_top q)

private theorem jumpTime_shiftPath_one {S : Type*} {x : ℝ≥0 → S} (hx : IsPureJumpPath x)
    {s : ℝ≥0} (hs : jumpTime x 1 = (s : WithTop ℝ≥0)) (n : ℕ) :
    jumpTime (shiftPath s x) n = subTop s (jumpTime x (n + 1)) := by
  induction n with
  | zero =>
    rw [jumpTime_zero, hs, subTop_coe]
    simp
  | succ n ih =>
    have hshift : IsPureJumpPath (shiftPath s x) := isPureJumpPath_shiftPath' hx s
    by_cases hcur_top : jumpTime x (n + 1) = ⊤
    · have hcur_succ_top : jumpTime x (n + 1 + 1) = ⊤ := jumpTime_succ_of_eq_top hcur_top
      have hih_top : jumpTime (shiftPath s x) n = ⊤ := by
        rw [ih, hcur_top, subTop_top]
      rw [jumpTime_succ_of_eq_top hih_top, hcur_succ_top, subTop_top]
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hcur_top
      have hcur : jumpTime x (n + 1) = (r : WithTop ℝ≥0) := hr.symm
      have hsle : s ≤ r := by
        have h := jumpTime_mono x (show 1 ≤ n + 1 by omega)
        rw [hs, hcur] at h
        exact WithTop.coe_le_coe.1 h
      have hih : jumpTime (shiftPath s x) n = ((r - s : ℝ≥0) : WithTop ℝ≥0) := by
        rw [ih, hcur, subTop_coe]
      by_cases hnext_top : jumpTime x (n + 1 + 1) = ⊤
      · have htop : jumpTime (shiftPath s x) (n + 1) = ⊤ := by
          rw [jumpTime_succ_of_eq_coe hih]
          refine le_antisymm le_top (le_nextJump fun w hw hne ↦ ?_)
          have hq : r < w + s := by
            have : r - s < w := hw
            rw [tsub_lt_iff_right hsle] at this
            exact this
          have hqeq := eq_after_of_jumpTime_succ_eq_top' hcur hnext_top (w + s) hq.le
          have hne' : x (w + s) ≠ x r := by
            have hrseq : ((r - s : ℝ≥0) + s) = r := tsub_add_cancel_of_le hsle
            simpa [shiftPath, hrseq] using hne
          exact absurd hqeq hne'
        rw [htop, hnext_top, subTop_top]
      · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 hnext_top
        have hnext_coe : jumpTime x (n + 1 + 1) = (v : WithTop ℝ≥0) := hv.symm
        obtain ⟨r0, hr0, hrv, hxv, hconst⟩ :=
          (jumpTime_succ_eq_coe_iff hx (n + 1) v).1 hnext_coe
        have hr0r : r0 = r := WithTop.coe_eq_coe.1 (hr0.symm.trans hcur)
        rw [hr0r] at hr0 hrv hxv hconst
        have hsv : s ≤ v := hsle.trans hrv.le
        have hw : jumpTime (shiftPath s x) (n + 1) = ((v - s : ℝ≥0) : WithTop ℝ≥0) := by
          rw [jumpTime_succ_of_eq_coe hih]
          refine (nextJump_eq_coe_iff hshift (r - s) (v - s)).2
            ⟨tsub_lt_tsub_right_of_le hsle hrv, ?_, ?_⟩
          · have hv' : ((v - s : ℝ≥0) + s) = v := tsub_add_cancel_of_le hsv
            have hr' : ((r - s : ℝ≥0) + s) = r := tsub_add_cancel_of_le hsle
            simpa [shiftPath, hv', hr'] using hxv
          · intro q hqr hqv
            have hqv' : q + s < v := by
              have : q < v - s := hqv
              rw [lt_tsub_iff_right] at this
              exact this
            have hqs : r ≤ q + s := by
              have : r - s ≤ q := hqr
              rw [tsub_le_iff_right] at this
              simpa [add_comm] using this
            have hEq := hconst (q + s) hqs hqv'
            simpa [shiftPath, tsub_add_cancel_of_le hsle] using hEq
        rw [hw, hnext_coe, subTop_coe]

private noncomputable def canY {S : Type*} (y : PureJumpPath S) : ℕ → S
  | 0 => y.1 0
  | n + 1 => if jumpTime y.1 (n + 1) = ⊤ then canY y n
      else y.1 ((jumpTime y.1 (n + 1)).untopD 0)

private noncomputable def shiftPure {S : Type*} (t : ℝ≥0) (y : PureJumpPath S) : PureJumpPath S :=
  ⟨shiftPath t y.1, isPureJumpPath_shiftPath' y.2 t⟩

private noncomputable def rate {S : Type*} [MeasurableSpace S] (α : Kernel S S) (z : S) : ℝ≥0∞ :=
  α z Set.univ

private noncomputable def canGamma {S : Type*} [MeasurableSpace S] (α : Kernel S S)
    (y : PureJumpPath S) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  if jumpTime y.1 n = ⊤ ∨ rate α (canY y n) = 0 ∨ jumpTime y.1 (n + 1) = ⊤ then g n
  else ((((jumpTime y.1 (n + 1)).untopD 0 : ℝ≥0) - ((jumpTime y.1 n).untopD 0 : ℝ≥0) : ℝ≥0) : ℝ) *
    (rate α (canY y n)).toReal

private theorem measurable_canY {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    (n : ℕ) : Measurable fun y : PureJumpPath S ↦ canY y n := by
  induction n with
  | zero => exact measurable_pureJumpPath_apply (S := S) 0
  | succ n ih =>
    change Measurable fun y : PureJumpPath S ↦
      if jumpTime y.1 (n + 1) = ⊤ then canY y n else y.1 ((jumpTime y.1 (n + 1)).untopD 0)
    have h1 : MeasurableSet {y : PureJumpPath S | jumpTime y.1 (n + 1) = ⊤} :=
      (measurable_jumpTime (S := S) (n + 1)) (measurableSet_singleton ⊤)
    refine Measurable.ite h1 ih ?_
    exact measurable_apply_jumpTime (S := S) (n + 1) 0

private theorem canY_eq_apply_jumpTime {S : Type*} {y : PureJumpPath S} {n : ℕ}
    (h : jumpTime y.1 n ≠ ⊤) :
    canY y n = y.1 ((jumpTime y.1 n).untopD 0) := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [canY, h, ite_false]

private theorem jumpTime_shiftPure_eq_top_iff {S : Type*} {y : PureJumpPath S} {s : ℝ≥0}
    (hs : jumpTime y.1 1 = (s : WithTop ℝ≥0)) (n : ℕ) :
    jumpTime (shiftPure s y).1 n = ⊤ ↔ jumpTime y.1 (n + 1) = ⊤ := by
  rw [show (shiftPure s y).1 = shiftPath s y.1 from rfl, jumpTime_shiftPath_one y.2 hs n]
  by_cases h : jumpTime y.1 (n + 1) = ⊤
  · simp [h, subTop_top]
  · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 h
    rw [← hu, subTop_coe]
    exact ⟨fun h' ↦ absurd h' (WithTop.coe_ne_top (a := u - s)),
      fun h' ↦ absurd h' (WithTop.coe_ne_top (a := u))⟩

private theorem jumpTime_shiftPure_untopD {S : Type*} {y : PureJumpPath S} {s : ℝ≥0}
    (hs : jumpTime y.1 1 = (s : WithTop ℝ≥0)) {n : ℕ}
    (hfin : jumpTime y.1 (n + 1) ≠ ⊤) :
    (jumpTime (shiftPure s y).1 n).untopD 0 =
      ((jumpTime y.1 (n + 1)).untopD 0) - s := by
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 hfin
  have hval : jumpTime y.1 (n + 1) = (u : WithTop ℝ≥0) := hu.symm
  rw [show (shiftPure s y).1 = shiftPath s y.1 from rfl,
    jumpTime_shiftPath_one y.2 hs n, hval, subTop_coe, WithTop.untopD_coe, WithTop.untopD_coe]

private theorem canY_succ_eq_shiftPure {S : Type*} {y : PureJumpPath S} {s : ℝ≥0}
    (hs : jumpTime y.1 1 = (s : WithTop ℝ≥0)) (n : ℕ) :
    canY y (n + 1) = canY (shiftPure s y) n := by
  induction n with
  | zero =>
    simp only [canY, hs, WithTop.coe_ne_top, ite_false, shiftPure, shiftPath, zero_add,
      WithTop.untopD_coe]
  | succ n ih =>
    by_cases htop : jumpTime y.1 (n + 2) = ⊤
    · have htop' : jumpTime (shiftPure s y).1 (n + 1) = ⊤ :=
        (jumpTime_shiftPure_eq_top_iff hs (n + 1)).2 htop
      simp only [canY, htop, htop', ite_true]
      exact ih
    · have htop' : jumpTime (shiftPure s y).1 (n + 1) ≠ ⊤ := by
        rw [ne_eq, jumpTime_shiftPure_eq_top_iff hs (n + 1)]
        exact htop
      have hu : jumpTime y.1 (n + 2) ≠ ⊤ := htop
      obtain ⟨u, hval⟩ := WithTop.ne_top_iff_exists.1 hu
      have hval' : jumpTime y.1 (n + 2) = (u : WithTop ℝ≥0) := hval.symm
      have hsle : s ≤ u := by
        have hmono := jumpTime_mono y.1 (show 1 ≤ n + 2 by omega)
        rw [hs, hval'] at hmono
        exact WithTop.coe_le_coe.1 hmono
      have htail : (jumpTime (shiftPure s y).1 (n + 1)).untopD 0 = u - s := by
        rw [jumpTime_shiftPure_untopD hs (n := n + 1) hu, hval', WithTop.untopD_coe]
      have hcan : canY y (n + 1) = canY (shiftPure s y) n := ih
      simp only [canY, htop, htop', ite_false]
      change y.1 ((jumpTime y.1 (n + 2)).untopD 0) =
        (shiftPure s y).1 ((jumpTime (shiftPure s y).1 (n + 1)).untopD 0)
      rw [hval', WithTop.untopD_coe, htail]
      change y.1 u = shiftPath s y.1 (u - s)
      rw [shiftPath]
      exact congrArg y.1 (tsub_add_cancel_of_le hsle).symm

private lemma nnnorm_tsub_tsub_cancel {a b s : ℝ≥0} (hs : s ≤ b) (hba : b ≤ a) :
    (a - s) - (b - s) = a - b := by
  exact NNReal.eq (by
    rw [NNReal.coe_sub (tsub_le_tsub_right hba s), NNReal.coe_sub hba,
      NNReal.coe_sub hs, NNReal.coe_sub (le_trans hs hba)]
    ring)

private theorem canGamma_succ_eq_shiftPure {S : Type*} [MeasurableSpace S] (α : Kernel S S)
    {y : PureJumpPath S} {s : ℝ≥0} (hs : jumpTime y.1 1 = (s : WithTop ℝ≥0))
    (g : ℕ → ℝ) (n : ℕ) :
    canGamma α y g (n + 1) =
      canGamma α (shiftPure s y) (fun k ↦ g (k + 1)) n := by
  have hY : canY (shiftPure s y) n = canY y (n + 1) := (canY_succ_eq_shiftPure hs n).symm
  have htop1 : jumpTime (shiftPure s y).1 n = ⊤ ↔ jumpTime y.1 (n + 1) = ⊤ :=
    jumpTime_shiftPure_eq_top_iff hs n
  have htop2 : jumpTime (shiftPure s y).1 (n + 1) = ⊤ ↔ jumpTime y.1 (n + 1 + 1) = ⊤ :=
    jumpTime_shiftPure_eq_top_iff hs (n + 1)
  by_cases hfin : jumpTime y.1 (n + 1) = ⊤
  · have h1 : jumpTime (shiftPure s y).1 n = ⊤ := htop1.2 hfin
    simp [canGamma, hfin, h1, hY]
  · have h1 : jumpTime (shiftPure s y).1 n ≠ ⊤ := by
      rw [ne_eq, htop1]
      exact hfin
    by_cases hc : rate α (canY y (n + 1)) = 0
    · have hc' : rate α (canY (shiftPure s y) n) = 0 := by rwa [hY]
      simp [canGamma, hfin, h1, hc, hY]
    · by_cases htopnext : jumpTime y.1 (n + 1 + 1) = ⊤
      · have h2 : jumpTime (shiftPure s y).1 (n + 1) = ⊤ := htop2.2 htopnext
        simp [canGamma, hfin, h1, hc, h2, htopnext, hY]
      · have h2 : jumpTime (shiftPure s y).1 (n + 1) ≠ ⊤ := by
          rw [ne_eq, htop2]
          exact htopnext
        have hc' : rate α (canY (shiftPure s y) n) ≠ 0 := by rwa [hY]
        obtain ⟨u1, hu1⟩ := WithTop.ne_top_iff_exists.1 hfin
        obtain ⟨u2, hu2⟩ := WithTop.ne_top_iff_exists.1 htopnext
        have hval1 : jumpTime y.1 (n + 1) = (u1 : WithTop ℝ≥0) := hu1.symm
        have hval2 : jumpTime y.1 (n + 1 + 1) = (u2 : WithTop ℝ≥0) := hu2.symm
        have hsle : s ≤ u1 := by
          have hmono := jumpTime_mono y.1 (show 1 ≤ n + 1 by omega)
          rw [hs, hval1] at hmono
          exact WithTop.coe_le_coe.1 hmono
        have h12 : u1 ≤ u2 := by
          have hmono := jumpTime_mono y.1 (show n + 1 ≤ n + 1 + 1 by omega)
          rw [hval1, hval2] at hmono
          exact WithTop.coe_le_coe.1 hmono
        have htail1 : (jumpTime (shiftPure s y).1 n).untopD 0 = u1 - s := by
          rw [jumpTime_shiftPure_untopD hs (n := n) hfin, hval1, WithTop.untopD_coe]
        have htail2 : (jumpTime (shiftPure s y).1 (n + 1)).untopD 0 = u2 - s := by
          rw [jumpTime_shiftPure_untopD hs (n := n + 1) htopnext, hval2, WithTop.untopD_coe]
        simp only [canGamma, hfin, h1, hc, htopnext, h2, hY]
        rw [hval1, hval2, WithTop.untopD_coe, WithTop.untopD_coe, htail1, htail2,
          nnnorm_tsub_tsub_cancel hsle h12]

private theorem jumpTime_eq_of_good {S : Type*} [MeasurableSpace S] (α : Kernel S S)
    {y : PureJumpPath S} {g : ℕ → ℝ}
    (hfinRate : ∀ z : S, rate α z ≠ ⊤)
    (hnext : ∀ n : ℕ, jumpTime y.1 n ≠ ⊤ → rate α (canY y n) ≠ 0 →
      jumpTime y.1 (n + 1) ≠ ⊤)
    (habs : ∀ n : ℕ, jumpTime y.1 n ≠ ⊤ → rate α (canY y n) = 0 →
      jumpTime y.1 (n + 1) = ⊤)
    (hpos : ∀ n : ℕ, 0 < g n) (n : ℕ) :
    timeToENNReal (jumpTime y.1 n) =
      holdingSum α (canY y) (canGamma α y g) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show holdingSum α (canY y) (canGamma α y g) (n + 1) =
      holdingSum α (canY y) (canGamma α y g) n +
        ENNReal.ofReal (canGamma α y g n) / rate α (canY y n) from by
      rw [holdingSum, Finset.sum_range_succ]; rfl]
    by_cases htopn : jumpTime y.1 n = ⊤
    · have htopnext : jumpTime y.1 (n + 1) = ⊤ := jumpTime_succ_of_eq_top htopn
      rw [← ih, htopnext, htopn]
      simp [timeToENNReal]
    · have hvaln : jumpTime y.1 n = (((jumpTime y.1 n).untopD 0 : ℝ≥0) : WithTop ℝ≥0) := by
        obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 htopn
        rw [← hs, WithTop.untopD_coe]
      have htime_n : timeToENNReal (jumpTime y.1 n) =
          (((jumpTime y.1 n).untopD 0 : ℝ≥0) : ℝ≥0∞) := by
        rw [hvaln]
        rfl
      by_cases hc0 : rate α (canY y n) = 0
      · have htopnext : jumpTime y.1 (n + 1) = ⊤ := habs n htopn hc0
        have hγ : canGamma α y g n = g n := by
          simp [canGamma, htopn, hc0]
        have hposn : ENNReal.ofReal (g n) ≠ 0 := by
          exact (ENNReal.ofReal_pos.2 (hpos n)).ne'
        rw [← ih, hγ, htopnext, htime_n, hc0]
        simp [timeToENNReal, ENNReal.div_zero hposn]
      · have htopnext : jumpTime y.1 (n + 1) ≠ ⊤ := hnext n htopn hc0
        have hvalnext : jumpTime y.1 (n + 1) =
            (((jumpTime y.1 (n + 1)).untopD 0 : ℝ≥0) : WithTop ℝ≥0) := by
          obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 htopnext
          rw [← hu, WithTop.untopD_coe]
        let s : ℝ≥0 := (jumpTime y.1 n).untopD 0
        let u : ℝ≥0 := (jumpTime y.1 (n + 1)).untopD 0
        have hsle : s ≤ u := by
          have hmono := jumpTime_mono y.1 (show n ≤ n + 1 by omega)
          rw [hvaln, hvalnext] at hmono
          exact WithTop.coe_le_coe.1 hmono
        have hγ : canGamma α y g n =
            (((u - s : ℝ≥0) : ℝ) * (rate α (canY y n)).toReal) := by
          unfold canGamma
          simp only [htopn, hc0, htopnext, or_self, ite_false]
          rw [hvalnext, hvaln, WithTop.untopD_coe, WithTop.untopD_coe]
        have hc_ne_top : rate α (canY y n) ≠ ⊤ := hfinRate (canY y n)
        have hterm : ENNReal.ofReal (canGamma α y g n) / rate α (canY y n) =
            ((u - s : ℝ≥0) : ℝ≥0∞) := by
          rw [hγ, ENNReal.ofReal_mul (NNReal.coe_nonneg (u - s)), ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_toReal hc_ne_top]
          exact ENNReal.mul_div_cancel_right hc0 hc_ne_top
        rw [← ih, hterm, htime_n, hvalnext]
        change ((u : ℝ≥0) : ℝ≥0∞) =
          (((jumpTime y.1 n).untopD 0 : ℝ≥0) : ℝ≥0∞) + ((u - s : ℝ≥0) : ℝ≥0∞)
        have hs_eq : ((jumpTime y.1 n).untopD 0 : ℝ≥0) = s := rfl
        rw [hs_eq, ← ENNReal.coe_add, add_comm, tsub_add_cancel_of_le hsle]

private theorem isWeaklyOptional_of_isStoppingTime' {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsWeaklyOptional 𝓕 τ := by
  intro t ht
  let S : Set ℚ := {q : ℚ | (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (t : ℝ)}
  have hset : {ω : Ω | τ ω < (t : WithTop ℝ≥0)} =
      ⋃ q : S, {ω : Ω | τ ω ≤ ((Real.toNNReal (q.1 : ℝ) : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists, exists_prop]
    constructor
    · intro hlt
      have hτtop : τ ω ≠ ⊤ := ne_top_of_lt hlt
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hτtop
      have hrt : (r : ℝ) < (t : ℝ) := by
        have h' : (r : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := hr ▸ hlt
        exact_mod_cast WithTop.coe_lt_coe.1 h'
      obtain ⟨q, hrq, hqt⟩ := exists_rat_btwn hrt
      have hq0 : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt (NNReal.coe_nonneg r) hrq
      refine ⟨q, ⟨hq0, hqt⟩, ?_⟩
      rw [← hr]
      refine WithTop.coe_le_coe.2 (NNReal.coe_le_coe.1 ?_)
      rw [Real.coe_toNNReal', max_eq_left (le_of_lt hq0)]
      exact hrq.le
    · rintro ⟨q, ⟨hq0, hqt⟩, hle⟩
      have hqle' : ((Real.toNNReal (q : ℝ) : ℝ≥0) : WithTop ℝ≥0) < ((t : ℝ≥0) : WithTop ℝ≥0) := by
        refine WithTop.coe_lt_coe.2 (NNReal.coe_lt_coe.1 ?_)
        rw [Real.coe_toNNReal', max_eq_left (le_of_lt hq0)]
        exact hqt
      exact lt_of_le_of_lt hle hqle'
  rw [hset]
  refine MeasurableSet.iUnion fun q => ?_
  have hqle_t : Real.toNNReal (q.1 : ℝ) ≤ t := by
    refine NNReal.coe_le_coe.1 ?_
    rw [Real.coe_toNNReal', max_eq_left (le_of_lt q.2.1)]
    exact q.2.2.le
  exact 𝓕.mono hqle_t _ (hτ (Real.toNNReal (q.1 : ℝ)))

private noncomputable def purePathFiltr (S : Type*) [MeasurableSpace S] :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (PureJumpPath S)) :=
  Filtration.induced (fun (t : ℝ≥0) (y : PureJumpPath S) ↦ y.1 t) measurable_pureJumpPath_apply

private theorem hasTransitionKernels_purePath {S : Type*} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) (x : S) :
    HasTransitionKernels (fun (t : ℝ≥0) (y : PureJumpPath S) ↦ y.1 t) (purePathFiltr S)
      (fun s t ↦ μ (t - s)) (Q x) := by
  have _ : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  refine Kallenberg.Internal.Markov.hasTransitionKernels_induced_of_map
    (X := fun (t : ℝ≥0) (y : PureJumpPath S) ↦ y.1 t)
    (μ := fun s t ↦ μ (t - s)) (P := Q x)
    (fun t ↦ measurable_pureJumpPath_apply (S := S) t) ?_
  simpa [purePathFiltr] using (hQ.isPathLaw x).hasTransitionKernels

private theorem measurable_shiftPath_time {S : Type*} [MeasurableSpace S]
    {f : PureJumpPath S → ℝ≥0} (hf : Measurable f) :
    Measurable fun y : PureJumpPath S ↦ shiftPath (f y) y.1 := by
  refine measurable_pi_iff.2 fun r ↦ ?_
  have h1 : Measurable (fun y : PureJumpPath S ↦ r + f y) := measurable_const.add hf
  have h2 : Measurable (fun p : ℝ≥0 × PureJumpPath S ↦ p.2.1 p.1) :=
    measurable_pureJumpPath_uncurry
  exact (h2.comp (h1.prodMk measurable_id))

private theorem measurable_shiftPure {S : Type*} [MeasurableSpace S]
    {f : PureJumpPath S → ℝ≥0} (hf : Measurable f) :
    Measurable fun y : PureJumpPath S ↦ shiftPure (f y) y :=
  Measurable.subtype_mk (measurable_shiftPath_time hf)

private theorem map_jumpTime_one_of_rateKernel {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hα : HasRateKernel μ α) (hQ : IsPureJumpFamily μ Q) {x : S}
    (hx : ¬ IsAbsorbing (Q x) x) :
    (Q x).map (fun y : PureJumpPath S ↦ y.1 ((jumpTime y.1 1).untopD 0)) =
      α.jumpKernel x := by
  have hspec := (HasRateKernel_jumpKernel_spec hα hQ x).2.2.2.2 hx
  have hτae : ∀ᵐ y ∂(Q x), jumpTime y.1 1 ≠ ⊤ := (hasLaw_jumpTime_one hQ hx).2.2.1
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply (measurable_apply_jumpTime (S := S) 1 0) hB, hspec B hB]
  refine measure_congr ?_
  filter_upwards [hτae] with y hy
  apply propext
  change (y.1 ((jumpTime y.1 1).untopD 0) ∈ B) ↔
    ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B
  constructor
  · intro hyB
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hy
    refine ⟨t, ht.symm, ?_⟩
    change y.1 ((jumpTime y.1 1).untopD 0) ∈ B at hyB
    rwa [← ht, WithTop.untopD_coe] at hyB
  · rintro ⟨t, ht, hyB⟩
    rw [ht, WithTop.untopD_coe]
    exact hyB

private theorem map_shiftPure_of_rateKernel {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hα : HasRateKernel μ α) (hQ : IsPureJumpFamily μ Q) {x : S}
    (hx : ¬ IsAbsorbing (Q x) x) :
    (Q x).map (fun y : PureJumpPath S ↦ shiftPure ((jumpTime y.1 1).untopD 0) y) =
      (α.jumpKernel x).bind Q := by
  let Qmap : Kernel S (ℝ≥0 → S) := Q.map Subtype.val
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (PureJumpPath S)) := purePathFiltr S
  have _ : IsProbabilityMeasure (Q x) := (isMarkovKernel_of_isPureJumpFamily hQ).isProbabilityMeasure x
  have hX : HasTransitionKernels (fun (t : ℝ≥0) (y : PureJumpPath S) ↦ y.1 t) 𝓕
      (fun s t ↦ μ (t - s)) (Q x) := hasTransitionKernels_purePath hQ x
  have hτ1 : IsStoppingTime 𝓕 (fun y : PureJumpPath S ↦ jumpTime y.1 1) :=
    isStoppingTime_jumpTime_of_measurableEq hX.adapted (fun y ↦ y.2) 1
  have hweak : IsWeaklyOptional 𝓕 (fun y : PureJumpPath S ↦ jumpTime y.1 1) :=
    isWeaklyOptional_of_isStoppingTime' hτ1
  have hτae : ∀ᵐ y ∂(Q x), jumpTime y.1 1 ≠ ⊤ := (hasLaw_jumpTime_one hQ hx).2.2.1
  have hτmem : ∀ᵐ y ∂(Q x), y ∈ {y : PureJumpPath S | jumpTime y.1 1 ≠ ⊤} := hτae
  have hQmap : ∀ z : S, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac z) (Qmap z) := by
    intro z
    rw [show Qmap z = Measure.map Subtype.val (Q z) from Kernel.map_apply Q measurable_subtype_coe z]
    exact hQ.isPathLaw z
  have hmeasY1 : Measurable fun y : PureJumpPath S ↦ y.1 ((jumpTime y.1 1).untopD 0) :=
    measurable_apply_jumpTime (S := S) 1 0
  have hY1law : (Q x).map (fun y : PureJumpPath S ↦ y.1 ((jumpTime y.1 1).untopD 0)) =
      α.jumpKernel x := map_jumpTime_one_of_rateKernel hα hQ hx
  have hFmeas : MeasurableSet[hweak.rightSpace]
      {y : PureJumpPath S | jumpTime y.1 1 ≠ ⊤} := by
    rw [(Kallenberg.Internal.Martingale.rightSpace_eq hweak).1]
    exact ((Kallenberg.Internal.Martingale.measurable_ambientSpace
      (Kallenberg.Internal.Martingale.isWeaklyOptional_iff.1 hweak)) (measurableSet_singleton ⊤)).compl
  have hraw : (Q x).map (fun y : PureJumpPath S ↦ shiftPath ((jumpTime y.1 1).untopD 0) y.1) =
      (α.jumpKernel x).bind Qmap := by
    refine Measure.ext fun A hA ↦ ?_
    have hmeasRaw : Measurable fun y : PureJumpPath S ↦
        shiftPath ((jumpTime y.1 1).untopD 0) y.1 :=
      measurable_shiftPath_time ((measurable_jumpTime (S := S) 1).untopD 0)
    rw [Measure.map_apply hmeasRaw hA]
    have hint := measure_shiftPath_inter_eq_lintegral hX (ae_of_all _ fun y ↦ y.2) hQmap
      hweak hFmeas (fun _ h ↦ h) hA
    have hres : (Q x).restrict {y : PureJumpPath S | jumpTime y.1 1 ≠ ⊤} = Q x := by
      simpa using Measure.restrict_eq_self_of_ae_mem hτmem
    calc
      (Q x) ((fun y : PureJumpPath S ↦ shiftPath ((jumpTime y.1 1).untopD 0) y.1) ⁻¹' A)
          = (Q x) ((fun y : PureJumpPath S ↦ shiftPath ((jumpTime y.1 1).untopD 0) y.1) ⁻¹' A ∩
              {y : PureJumpPath S | jumpTime y.1 1 ≠ ⊤}) := by
            rw [Set.inter_comm, Measure.measure_inter_eq_of_ae hτmem]
      _ = ∫⁻ y in {y : PureJumpPath S | jumpTime y.1 1 ≠ ⊤},
            Qmap (y.1 ((jumpTime y.1 1).untopD 0)) A ∂(Q x) := hint
      _ = ∫⁻ y, Qmap (y.1 ((jumpTime y.1 1).untopD 0)) A ∂(Q x) := by rw [hres]
      _ = ∫⁻ z, Qmap z A ∂((Q x).map fun y : PureJumpPath S ↦
            y.1 ((jumpTime y.1 1).untopD 0)) :=
            (lintegral_map (Qmap.measurable_coe hA) hmeasY1).symm
      _ = ∫⁻ z, Qmap z A ∂(α.jumpKernel x) := by rw [hY1law]
      _ = (α.jumpKernel x).bind Qmap A := (Measure.bind_apply hA Qmap.aemeasurable).symm
  have hmeasShiftFun : Measurable fun y : PureJumpPath S ↦
      shiftPure ((jumpTime y.1 1).untopD 0) y :=
    measurable_shiftPure ((measurable_jumpTime (S := S) 1).untopD 0)
  have hR : ((α.jumpKernel x).bind Q).map Subtype.val = (α.jumpKernel x).bind Qmap := by
    rw [Measure.map_bind Q.aemeasurable measurable_subtype_coe.aemeasurable]
    congr 1
    funext z
    exact (Kernel.map_apply Q measurable_subtype_coe z).symm
  refine map_subtype_val_injective ?_
  change Measure.map Subtype.val
    (Measure.map (fun y : PureJumpPath S ↦ shiftPure ((jumpTime y.1 1).untopD 0) y) (Q x)) =
    Measure.map Subtype.val ((α.jumpKernel x).bind Q)
  rw [Measure.map_map measurable_subtype_coe hmeasShiftFun]
  have hcomp : (Subtype.val ∘ fun y : PureJumpPath S ↦
      shiftPure ((jumpTime y.1 1).untopD 0) y) =
      (fun y : PureJumpPath S ↦ shiftPath ((jumpTime y.1 1).untopD 0) y.1) := rfl
  rw [hcomp, hraw, hR]

private theorem measurable_canGamma {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    (α : Kernel S S) (n : ℕ) :
    Measurable fun p : PureJumpPath S × (ℕ → ℝ) ↦ canGamma α p.1 p.2 n := by
  unfold canGamma
  have hτn : Measurable fun p : PureJumpPath S × (ℕ → ℝ) ↦ jumpTime p.1.1 n :=
    (measurable_jumpTime (S := S) n).comp measurable_fst
  have hτ1 : Measurable fun p : PureJumpPath S × (ℕ → ℝ) ↦ jumpTime p.1.1 (n + 1) :=
    (measurable_jumpTime (S := S) (n + 1)).comp measurable_fst
  have hc : Measurable fun p : PureJumpPath S × (ℕ → ℝ) ↦ rate α (canY p.1 n) :=
    (α.measurable_coe MeasurableSet.univ).comp ((measurable_canY (S := S) n).comp measurable_fst)
  have hcond : MeasurableSet {p : PureJumpPath S × (ℕ → ℝ) |
      jumpTime p.1.1 n = ⊤ ∨ rate α (canY p.1 n) = 0 ∨ jumpTime p.1.1 (n + 1) = ⊤} := by
    have h := ((hτn (measurableSet_singleton ⊤)).union (hc (measurableSet_singleton 0))).union
      (hτ1 (measurableSet_singleton ⊤))
    convert h using 1
    ext p
    simp [or_assoc]
  have hdiffNN : Measurable fun p : PureJumpPath S × (ℕ → ℝ) ↦
      (((jumpTime p.1.1 (n + 1)).untopD 0 : ℝ≥0) - ((jumpTime p.1.1 n).untopD 0 : ℝ≥0)) :=
    (Measurable.untopD (0 : ℝ≥0) hτ1).sub (Measurable.untopD (0 : ℝ≥0) hτn)
  have hdiff : Measurable fun p : PureJumpPath S × (ℕ → ℝ) ↦
      (((((jumpTime p.1.1 (n + 1)).untopD 0 : ℝ≥0) -
        ((jumpTime p.1.1 n).untopD 0 : ℝ≥0) : ℝ≥0) : ℝ)) :=
    hdiffNN.subtype_coe
  refine Measurable.ite hcond ((measurable_pi_apply n).comp measurable_snd) ?_
  exact hdiff.mul hc.ennreal_toReal

private noncomputable def pairPath {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    (α : Kernel S S) (p : PureJumpPath S × (ℕ → ℝ)) : ℕ → S × ℝ :=
  fun n ↦ (canY p.1 n, canGamma α p.1 p.2 n)

private theorem measurable_pairPath_coord {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    (α : Kernel S S) (n : ℕ) :
    Measurable fun p : PureJumpPath S × (ℕ → ℝ) ↦ pairPath α p n :=
  ((measurable_canY (S := S) n).comp measurable_fst).prodMk (measurable_canGamma α n)

private theorem measurable_prod_const_right {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {κ : Kernel α β} [IsMarkovKernel κ] {ρ : Measure γ} [IsProbabilityMeasure ρ] :
    Measurable fun a ↦ (κ a).prod ρ := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (generateFrom_prod.symm) isPiSystem_prod ?_
  intro u hu
  rcases hu with ⟨s, hs, t, ht, heq⟩
  subst heq
  have := (κ.measurable_coe hs).mul_const (ρ t)
  simpa [Measure.prod_prod s t] using this

private theorem prod_bind_measure {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {κ : Kernel α β} [IsMarkovKernel κ] {ρ : Measure γ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] :
    (μ.bind κ).prod ρ = μ.bind (fun a ↦ (κ a).prod ρ) := by
  have _ : IsProbabilityMeasure (μ.bind κ) := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]; simp⟩
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.prod_prod, Measure.bind_apply hs κ.aemeasurable]
  rw [Measure.bind_apply (hs.prod ht) (measurable_prod_const_right (κ := κ) (ρ := ρ)).aemeasurable]
  have hcongr : (fun a => ((κ a).prod ρ) (s ×ˢ t)) = fun a => κ a s * ρ t := by
    funext a
    rw [Measure.prod_prod s t]
  rw [hcongr, lintegral_mul_const (ρ t) (κ.measurable_coe hs)]

private theorem map_expMeasure_mul {c : ℝ} (hc : 0 < c) :
    (expMeasure c).map (fun t : ℝ ↦ c * t) = expMeasure 1 := by
  have hf : Measurable fun t : ℝ ↦ c * t := measurable_const_mul c
  have _ : IsProbabilityMeasure (expMeasure c) := isProbabilityMeasure_expMeasure hc
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure ((expMeasure c).map (fun t : ℝ ↦ c * t)) := ⟨by
    rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  have hpre : (fun t : ℝ ↦ c * t) ⁻¹' Set.Iic x = Set.Iic (x / c) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Iic, mul_comm c t]
    rw [le_div_iff₀ hc]
  rw [Measure.map_apply hf measurableSet_Iic, hpre,
    ← ofReal_cdf (expMeasure c) (x / c), ← ofReal_cdf (expMeasure 1) x,
    cdf_expMeasure_eq hc (x / c), cdf_expMeasure_eq one_pos x]
  congr 1
  by_cases hx : 0 ≤ x
  · have hxc : 0 ≤ x / c := div_nonneg hx hc.le
    simp only [hx, hxc, ite_true]
    congr 1
    rw [mul_div_cancel₀ x hc.ne']
    ring_nf
  · have hxc : ¬ 0 ≤ x / c := by
      exact not_le.2 (div_neg_of_neg_of_pos (not_le.1 hx) hc)
    simp [hx, hxc]

private theorem map_tail_expPi :
    (Measure.infinitePi fun _ : ℕ ↦ (expMeasure (1 : ℝ) : Measure ℝ)).map
      (fun g : ℕ → ℝ ↦ fun k ↦ g (k + 1)) =
      Measure.infinitePi fun _ : ℕ ↦ (expMeasure (1 : ℝ) : Measure ℝ) := by
  let μ : ℕ → Measure ℝ := fun _ ↦ expMeasure 1
  have hbase : iIndepFun (fun (k : ℕ) (g : ℕ → ℝ) ↦ g k) (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (P := μ) (fun _ ↦ measurable_id)
  have hind : iIndepFun (fun (k : ℕ) (g : ℕ → ℝ) ↦ g (k + 1)) (Measure.infinitePi μ) :=
    hbase.precomp Nat.succ_injective
  have hm : ∀ k : ℕ, Measurable fun g : ℕ → ℝ ↦ g (k + 1) := fun k ↦ measurable_pi_apply (k + 1)
  have hmap := (iIndepFun_iff_map_fun_eq_infinitePi_map hm).1 hind
  simpa [μ, Measure.infinitePi_map_eval] using hmap

private noncomputable def Pexp : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ (expMeasure (1 : ℝ) : Measure ℝ)

private theorem isProbabilityMeasure_Pexp : IsProbabilityMeasure Pexp := by
  unfold Pexp
  infer_instance

private theorem map_tail_Pexp :
    Pexp.map (fun g : ℕ → ℝ ↦ fun k ↦ g (k + 1)) = Pexp := by
  simpa [Pexp] using map_tail_expPi

private noncomputable def tailPureFun {S : Type*} [MeasurableSpace S]
    (p : PureJumpPath S × (ℕ → ℝ)) : PureJumpPath S :=
  shiftPure ((jumpTime p.1.1 1).untopD 0) p.1

private noncomputable def tailGFun {S : Type*} [MeasurableSpace S]
    (p : PureJumpPath S × (ℕ → ℝ)) : ℕ → ℝ :=
  fun k ↦ p.2 (k + 1)

private theorem measurable_tailPureFun {S : Type*} [MeasurableSpace S] [MeasurableEq S] :
    Measurable fun p : PureJumpPath S × (ℕ → ℝ) ↦ tailPureFun p :=
  (measurable_shiftPure ((measurable_jumpTime (S := S) 1).untopD 0)).comp measurable_fst

private theorem measurable_tailGFun {S : Type*} [MeasurableSpace S] :
    Measurable fun p : PureJumpPath S × (ℕ → ℝ) ↦ tailGFun p :=
  measurable_pi_iff.2 fun k ↦ (measurable_pi_apply (k + 1)).comp measurable_snd

private theorem map_tail_ours {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hα : HasRateKernel μ α) (hQ : IsPureJumpFamily μ Q) {x : S}
    (hx : ¬ IsAbsorbing (Q x) x) :
    ((Q x).prod Pexp).map (fun p : PureJumpPath S × (ℕ → ℝ) ↦ (tailPureFun p, tailGFun p)) =
      (α.jumpKernel x).bind (fun z ↦ (Q z).prod Pexp) := by
  have _ : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have _ : IsProbabilityMeasure Pexp := isProbabilityMeasure_Pexp
  have hf : Measurable fun y : PureJumpPath S ↦ shiftPure ((jumpTime y.1 1).untopD 0) y :=
    measurable_shiftPure ((measurable_jumpTime (S := S) 1).untopD 0)
  have hh : Measurable fun g : ℕ → ℝ ↦ fun k ↦ g (k + 1) :=
    measurable_pi_iff.2 fun k ↦ measurable_pi_apply (k + 1)
  calc
    ((Q x).prod Pexp).map (fun p : PureJumpPath S × (ℕ → ℝ) ↦ (tailPureFun p, tailGFun p))
        = ((Q x).map (fun y : PureJumpPath S ↦ shiftPure ((jumpTime y.1 1).untopD 0) y)).prod
            (Pexp.map fun g : ℕ → ℝ ↦ fun k ↦ g (k + 1)) := by
          have hmap := Measure.map_prod_map (Q x) Pexp hf hh
          have hfun : (fun p : PureJumpPath S × (ℕ → ℝ) ↦ (tailPureFun p, tailGFun p)) =
              Prod.map (fun y : PureJumpPath S ↦ shiftPure ((jumpTime y.1 1).untopD 0) y)
                (fun g : ℕ → ℝ ↦ fun k ↦ g (k + 1)) := by
            funext p
            exact Prod.ext rfl (funext fun _ ↦ rfl)
          rw [hfun]
          exact hmap.symm
    _ = ((α.jumpKernel x).bind Q).prod Pexp := by
          rw [map_shiftPure_of_rateKernel hα hQ hx, map_tail_Pexp]
    _ = (α.jumpKernel x).bind (fun z ↦ (Q z).prod Pexp) :=
          prod_bind_measure (μ := α.jumpKernel x) (κ := Q) (ρ := Pexp)

private theorem map_const_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} [IsProbabilityMeasure μ] {x : β} {f : α → γ}
    (hf : Measurable f) :
    μ.map (fun a ↦ (x, f a)) = (Measure.dirac x).prod (μ.map f) := by
  have hmeas : Measurable fun a : α ↦ (x, f a) := measurable_const.prodMk hf
  have _ : IsFiniteMeasure (μ.map fun a : α ↦ (x, f a)) := by
    constructor
    rw [Measure.map_apply hmeas MeasurableSet.univ]
    simp
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply hmeas (hs.prod ht), Measure.prod_prod s t]
  by_cases hxs : x ∈ s
  · have hpre : (fun a : α ↦ (x, f a)) ⁻¹' (s ×ˢ t) = f ⁻¹' t := by
      ext a
      simp [hxs]
    rw [hpre, ← Measure.map_apply hf ht, Measure.dirac_apply' _ hs, Set.indicator_of_mem hxs]
    simp
  · have hpre : (fun a : α ↦ (x, f a)) ⁻¹' (s ×ˢ t) = ∅ := by
      ext a
      simp [hxs]
    rw [hpre]
    simp [Measure.dirac_apply' _ hs, hxs]

private theorem ae_fst_of_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν] {p : α → Prop}
    (h : ∀ᵐ a ∂μ, p a) : ∀ᵐ z ∂(μ.prod ν), p z.1 := by
  have hmap : (μ.prod ν).map Prod.fst = μ := measurePreserving_fst.map_eq
  rw [← hmap] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

private theorem map_zero_nonabsorbing {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hα : HasRateKernel μ α) (hQ : IsPureJumpFamily μ Q) {x : S}
    (hx : ¬ IsAbsorbing (Q x) x) :
    ((Q x).prod Pexp).map (fun p : PureJumpPath S × (ℕ → ℝ) ↦ pairPath α p 0) =
      (Measure.dirac x).prod (expMeasure 1) := by
  have _ : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have _ : IsProbabilityMeasure Pexp := isProbabilityMeasure_Pexp
  have hαprops := HasRateKernel_properties hα
  have hfinRate : ∀ z : S, rate α z ≠ ⊤ := fun z ↦ (hαprops.1 z).ne
  have hc_ne : rate α x ≠ 0 := by
    have hiff := (HasRateKernel_jumpKernel_spec hα hQ x).2.2.1
    exact fun h ↦ hx (hiff.2 h)
  have hτae : ∀ᵐ y ∂(Q x), jumpTime y.1 1 ≠ ⊤ := (hasLaw_jumpTime_one hQ hx).2.2.1
  have h0ae : ∀ᵐ y ∂(Q x), y.1 0 = x := by
    have hzero : (Q x) {y : PureJumpPath S | y.1 0 ≠ x} = 0 := by
      have h := congrArg (fun ν : Measure S ↦ ν ({x}ᶜ))
        (map_apply_zero_of_isPureJumpFamily hQ x)
      rw [Measure.map_apply (measurable_pureJumpPath_apply (S := S) 0)
        (measurableSet_singleton x).compl] at h
      have hdirac : (Measure.dirac x : Measure S) ({x}ᶜ) = 0 := by simp
      rw [hdirac] at h
      have hset : (fun y : PureJumpPath S ↦ y.1 0) ⁻¹' ({x}ᶜ) = {y | y.1 0 ≠ x} := by
        ext y
        simp
      rwa [hset] at h
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with y hy
    exact not_not.1 hy
  have hpairae : (fun p : PureJumpPath S × (ℕ → ℝ) ↦ pairPath α p 0) =ᵐ[((Q x).prod Pexp)]
      fun p ↦ (x, (((jumpTime p.1.1 1).untopD 0 : ℝ≥0) : ℝ) * (rate α x).toReal) := by
    filter_upwards [ae_fst_of_prod h0ae, ae_fst_of_prod hτae] with p h0 hτ
    have hp0 : canY p.1 0 = x := h0
    have hτ0 : jumpTime p.1.1 0 ≠ ⊤ := by simp [jumpTime_zero]
    have hτ1 : jumpTime p.1.1 1 ≠ ⊤ := hτ
    have hrate0 : rate α (canY p.1 0) ≠ 0 := by rw [hp0]; exact hc_ne
    have hg : canGamma α p.1 p.2 0 =
        (((((jumpTime p.1.1 1).untopD 0 : ℝ≥0) -
          ((jumpTime p.1.1 0).untopD 0 : ℝ≥0) : ℝ≥0) : ℝ)) *
          (rate α (canY p.1 0)).toReal := by
      unfold canGamma
      simp only [hτ0, hrate0, hτ1, or_self, ite_false]
    rw [pairPath, hp0, hg, hp0]
    have hzero : (jumpTime p.1.1 0).untopD 0 = 0 := by simp [jumpTime_zero]
    rw [hzero]
    simp
  have hmeasf : Measurable fun y : PureJumpPath S ↦
      (x, (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ) * (rate α x).toReal) :=
    measurable_const.prodMk (((Measurable.untopD (0 : ℝ≥0) (measurable_jumpTime (S := S) 1)).subtype_coe).mul
      measurable_const)
  have h1 : ((Q x).prod Pexp).map (fun p : PureJumpPath S × (ℕ → ℝ) ↦
        (x, (((jumpTime p.1.1 1).untopD 0 : ℝ≥0) : ℝ) * (rate α x).toReal)) =
      (Q x).map (fun y : PureJumpPath S ↦
        (x, (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ) * (rate α x).toReal)) := by
    have hcomp : (fun p : PureJumpPath S × (ℕ → ℝ) ↦
          (x, (((jumpTime p.1.1 1).untopD 0 : ℝ≥0) : ℝ) * (rate α x).toReal)) =
        (fun y : PureJumpPath S ↦
          (x, (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ) * (rate α x).toReal)) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map hmeasf measurable_fst, measurePreserving_fst.map_eq]
  have h2 : (Q x).map (fun y : PureJumpPath S ↦
        (x, (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ) * (rate α x).toReal)) =
      (Measure.dirac x).prod ((Q x).map (fun y : PureJumpPath S ↦
        (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ) * (rate α x).toReal)) := by
    refine map_const_prod (μ := Q x) ?_
    exact ((Measurable.untopD (0 : ℝ≥0) (measurable_jumpTime (S := S) 1)).subtype_coe).mul measurable_const
  have h3 : (Q x).map (fun y : PureJumpPath S ↦
        (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ) * (rate α x).toReal) = expMeasure 1 := by
    have hcpos : 0 < (rate α x).toReal := ENNReal.toReal_pos hc_ne (hfinRate x)
    have hTlaw : HasLaw (fun y : PureJumpPath S ↦
        (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ)) (expMeasure (rate α x).toReal) (Q x) := by
      rw [show rate α x = holdingRate (Q x) from (HasRateKernel_jumpKernel_spec hα hQ x).1]
      exact (hasLaw_jumpTime_one hQ hx).2.2.2
    have hfun : (fun y : PureJumpPath S ↦
        (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ) * (rate α x).toReal) =
        (fun t : ℝ ↦ (rate α x).toReal * t) ∘
          (fun y : PureJumpPath S ↦ (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ)) := by
      funext y
      simp only [Function.comp_apply]
      ring_nf
    have hg : Measurable fun t : ℝ ↦ (rate α x).toReal * t :=
      measurable_const_mul (rate α x).toReal
    have hf : Measurable fun y : PureJumpPath S ↦
        (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ) :=
      (Measurable.untopD (0 : ℝ≥0) (measurable_jumpTime (S := S) 1)).subtype_coe
    rw [hfun, ← Measure.map_map hg hf, hTlaw.map_eq, map_expMeasure_mul hcpos]
  calc
    ((Q x).prod Pexp).map (fun p : PureJumpPath S × (ℕ → ℝ) ↦ pairPath α p 0)
        = ((Q x).prod Pexp).map (fun p : PureJumpPath S × (ℕ → ℝ) ↦
            (x, (((jumpTime p.1.1 1).untopD 0 : ℝ≥0) : ℝ) * (rate α x).toReal)) :=
          Measure.map_congr hpairae
    _ = (Q x).map (fun y : PureJumpPath S ↦
            (x, (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ) * (rate α x).toReal)) := h1
    _ = (Measure.dirac x).prod ((Q x).map (fun y : PureJumpPath S ↦
            (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ) * (rate α x).toReal)) := h2
    _ = (Measure.dirac x).prod (expMeasure 1) := by rw [h3]

private theorem indepFun_eval0_tailG_Pexp :
    IndepFun (fun g : ℕ → ℝ ↦ g 0) (fun g : ℕ → ℝ ↦ fun k ↦ g (k + 1)) Pexp := by
  let S : Set ℕ := {0}
  let T : Set ℕ := {n : ℕ | 0 < n}
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]
    intro a haS haT
    simp [S] at haS
    simp [T] at haT
    omega
  have hbase : iIndepFun (fun (k : ℕ) (g : ℕ → ℝ) ↦ g k) Pexp :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x)
      (P := fun _ : ℕ ↦ (expMeasure (1 : ℝ) : Measure ℝ)) (fun _ ↦ measurable_id)
  have h := hbase.indepFun_set S T hdisj (fun k ↦ measurable_pi_apply k)
  have hleft : Measurable fun t : S → ℝ ↦ t ⟨0, by simp [S]⟩ := measurable_pi_apply _
  have hright : Measurable fun t : T → ℝ ↦ fun k : ℕ ↦ t ⟨k + 1, by simp [T]⟩ :=
    measurable_pi_iff.2 fun k ↦ measurable_pi_apply _
  simpa [Function.comp_def] using h.comp hleft hright

private theorem map_eval0_tailG_Pexp :
    Pexp.map (fun g : ℕ → ℝ ↦ (g 0, fun k ↦ g (k + 1))) =
      (expMeasure 1).prod Pexp := by
  have _ : IsProbabilityMeasure Pexp := isProbabilityMeasure_Pexp
  have hm0 : Measurable fun g : ℕ → ℝ ↦ g 0 := measurable_pi_apply 0
  have hmt : Measurable fun g : ℕ → ℝ ↦ fun k ↦ g (k + 1) :=
    measurable_pi_iff.2 fun k ↦ measurable_pi_apply (k + 1)
  have hmap := (indepFun_eval0_tailG_Pexp).map_prod_eq_prod_map_map hm0.aemeasurable hmt.aemeasurable
  have h0 : Pexp.map (fun g : ℕ → ℝ ↦ g 0) = expMeasure 1 := by
    simpa [Pexp] using Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ (expMeasure (1 : ℝ) : Measure ℝ)) 0
  have ht : Pexp.map (fun g : ℕ → ℝ ↦ fun k ↦ g (k + 1)) = Pexp := map_tail_Pexp
  simpa [h0, ht] using hmap

private theorem prod_assoc_left {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {ρ : Measure γ}
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    (μ.prod ν).prod ρ = (μ.prod (ν.prod ρ)).map MeasurableEquiv.prodAssoc.symm := by
  symm
  rw [← Measure.prodAssoc_prod (μ := μ) (ν := ν) (τ := ρ)]
  rw [Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable MeasurableEquiv.prodAssoc.measurable]
  simp

private noncomputable def pairRaw {S : Type*} [MeasurableSpace S]
    (p : (ℕ → S) × (ℕ → ℝ)) : ℕ → S × ℝ :=
  fun n ↦ (p.1 n, p.2 n)

private theorem measurable_pairRaw {S : Type*} [MeasurableSpace S] :
    Measurable (pairRaw (S := S)) :=
  measurable_pi_iff.2 fun n ↦
    ((measurable_pi_apply n).comp measurable_fst).prodMk
      ((measurable_pi_apply n).comp measurable_snd)

private noncomputable def targetPairMeasure {S : Type*} [MeasurableSpace S]
    (α : Kernel S S) (x : S) : Measure (ℕ → S × ℝ) :=
  (((α.jumpKernel).pathKernel x).prod Pexp).map pairRaw

private noncomputable def oursPairMeasure {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    (α : Kernel S S) (Q : Kernel S (PureJumpPath S)) (x : S) : Measure (ℕ → S × ℝ) :=
  ((Q x).prod Pexp).map (pairPath α)

private theorem map_shift_pathKernel {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (x : S) :
    (κ.pathKernel x).map (shiftPath 1) = (κ x).bind κ.pathKernel := by
  have hmeas : Measurable (shiftPath 1 : (ℕ → S) → ℕ → S) :=
    Measurable.of_eval fun n ↦ measurable_pi_apply (n + 1)
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hmeas hA,
    Kallenberg.Internal.Markov.pathKernel_shiftPath_preimage (κ := κ) x 1 hA, pow_one]
  exact (Measure.bind_apply hA κ.pathKernel.aemeasurable).symm

private theorem map_tail_target {S : Type*} [MeasurableSpace S]
    (α : Kernel S S) (x : S) :
    (targetPairMeasure α x).map (fun p : ℕ → S × ℝ ↦ fun n ↦ p (n + 1)) =
      (α.jumpKernel x).bind (fun z ↦ targetPairMeasure α z) := by
  let κ : Kernel S S := α.jumpKernel
  have _ : IsProbabilityMeasure Pexp := isProbabilityMeasure_Pexp
  have hpairRaw : Measurable (pairRaw (S := S)) := measurable_pairRaw
  have hshift : Measurable (shiftPath 1 : (ℕ → S) → ℕ → S) :=
    Measurable.of_eval fun n ↦ measurable_pi_apply (n + 1)
  have htailG : Measurable fun g : ℕ → ℝ ↦ fun k ↦ g (k + 1) :=
    measurable_pi_iff.2 fun k ↦ measurable_pi_apply (k + 1)
  have hG : Measurable fun q : (ℕ → S) × (ℕ → ℝ) ↦ (shiftPath 1 q.1, fun k ↦ q.2 (k + 1)) :=
    (hshift.comp measurable_fst).prodMk (htailG.comp measurable_snd)
  have htail : Measurable fun p : ℕ → S × ℝ ↦ fun n ↦ p (n + 1) :=
    measurable_pi_iff.2 fun n ↦ measurable_pi_apply (n + 1)
  have hcomp : (fun p : ℕ → S × ℝ ↦ fun n ↦ p (n + 1)) ∘ pairRaw =
      fun q : (ℕ → S) × (ℕ → ℝ) ↦
        pairRaw (shiftPath 1 q.1, fun k ↦ q.2 (k + 1)) := by
    funext q n
    rfl
  have hstep1 : ((κ.pathKernel x).prod Pexp).map
        (fun q : (ℕ → S) × (ℕ → ℝ) ↦ (shiftPath 1 q.1, fun k ↦ q.2 (k + 1))) =
      ((κ.pathKernel x).map (shiftPath 1)).prod (Pexp.map fun g : ℕ → ℝ ↦ fun k ↦ g (k + 1)) := by
    have h := Measure.map_prod_map (κ.pathKernel x) Pexp hshift htailG
    have hfun : (fun q : (ℕ → S) × (ℕ → ℝ) ↦ (shiftPath 1 q.1, fun k ↦ q.2 (k + 1))) =
        Prod.map (shiftPath 1) (fun g : ℕ → ℝ ↦ fun k ↦ g (k + 1)) := rfl
    rw [hfun]
    exact h.symm
  have hstep2 : (((κ.pathKernel x).map (shiftPath 1)).prod
        (Pexp.map fun g : ℕ → ℝ ↦ fun k ↦ g (k + 1))) =
      ((κ x).bind κ.pathKernel).prod Pexp := by
    rw [map_shift_pathKernel κ x, map_tail_Pexp]
  have hstep3 : (((κ x).bind κ.pathKernel).prod Pexp).map pairRaw =
      (κ x).bind (fun z ↦ targetPairMeasure α z) := by
    have hmeasK : Measurable fun z : S ↦ (κ.pathKernel z).prod Pexp :=
      measurable_prod_const_right (κ := κ.pathKernel) (ρ := Pexp)
    have hmapbind := Measure.map_bind (m := κ x)
      (f := fun z : S ↦ (κ.pathKernel z).prod Pexp) (g := pairRaw)
      hmeasK.aemeasurable hpairRaw.aemeasurable
    rw [prod_bind_measure (μ := κ x) (κ := κ.pathKernel) (ρ := Pexp), hmapbind]
    rfl
  calc
    (targetPairMeasure α x).map (fun p : ℕ → S × ℝ ↦ fun n ↦ p (n + 1))
        = ((κ.pathKernel x).prod Pexp).map
            (fun q : (ℕ → S) × (ℕ → ℝ) ↦
              pairRaw (shiftPath 1 q.1, fun k ↦ q.2 (k + 1))) := by
          rw [targetPairMeasure, Measure.map_map htail hpairRaw, hcomp]
    _ = (((κ.pathKernel x).map (shiftPath 1)).prod
            (Pexp.map fun g : ℕ → ℝ ↦ fun k ↦ g (k + 1))).map pairRaw := by
          have hL : (fun q : (ℕ → S) × (ℕ → ℝ) ↦
              pairRaw (shiftPath 1 q.1, fun k ↦ q.2 (k + 1))) =
              pairRaw ∘ (fun q : (ℕ → S) × (ℕ → ℝ) ↦
                (shiftPath 1 q.1, fun k ↦ q.2 (k + 1))) := rfl
          rw [hL, ← Measure.map_map hpairRaw hG, hstep1]
    _ = (((κ x).bind κ.pathKernel).prod Pexp).map pairRaw := by rw [hstep2]
    _ = (κ x).bind (fun z ↦ targetPairMeasure α z) := hstep3

private theorem map_zero_target {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (α : Kernel S S) (x : S) :
    (targetPairMeasure α x).map (fun p : ℕ → S × ℝ ↦ p 0) =
      (Measure.dirac x).prod (expMeasure 1) := by
  let κ : Kernel S S := α.jumpKernel
  have _ : IsProbabilityMeasure Pexp := isProbabilityMeasure_Pexp
  have hpairRaw : Measurable (pairRaw (S := S)) := measurable_pairRaw
  have heval : Measurable fun p : ℕ → S × ℝ ↦ p 0 := measurable_pi_apply 0
  have hstep1 : (targetPairMeasure α x).map (fun p : ℕ → S × ℝ ↦ p 0) =
      ((κ.pathKernel x).prod Pexp).map
        (fun q : (ℕ → S) × (ℕ → ℝ) ↦ (q.1 0, q.2 0)) := by
    rw [targetPairMeasure, Measure.map_map heval hpairRaw]
    rfl
  have hw0ae : ∀ᵐ w ∂(κ.pathKernel x), w 0 = x := by
    have h0 : (κ.pathKernel x).map (fun w : ℕ → S ↦ w 0) = Measure.dirac x :=
      (Kallenberg.Internal.Markov.isPathLaw_pathKernel κ x).map_bot
    have hzero : (κ.pathKernel x) {w : ℕ → S | w 0 ≠ x} = 0 := by
      have h := congrArg (fun ν : Measure S ↦ ν ({x}ᶜ)) h0
      rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton x).compl] at h
      have hdirac : (Measure.dirac x : Measure S) ({x}ᶜ) = 0 := by simp
      rw [hdirac] at h
      have hset : (fun w : ℕ → S ↦ w 0) ⁻¹' ({x}ᶜ) = {w | w 0 ≠ x} := by
        ext w
        simp
      rwa [hset] at h
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with w hw
    exact not_not.1 hw
  have hae : (fun q : (ℕ → S) × (ℕ → ℝ) ↦ (q.1 0, q.2 0)) =ᵐ[(κ.pathKernel x).prod Pexp]
      (fun q ↦ (x, q.2 0)) := by
    filter_upwards [ae_fst_of_prod hw0ae] with q hq
    simp [hq]
  have hstep2 : ((κ.pathKernel x).prod Pexp).map (fun q ↦ (x, q.2 0)) =
      (Measure.dirac x).prod (Pexp.map fun g : ℕ → ℝ ↦ g 0) := by
    have h := Measure.map_prod_map (κ.pathKernel x) Pexp (measurable_const (a := x))
      (measurable_pi_apply 0)
    change Measure.map (Prod.map (fun _ : ℕ → S ↦ x) (fun g : ℕ → ℝ ↦ g 0))
      ((κ.pathKernel x).prod Pexp) = (Measure.dirac x).prod (Pexp.map fun g : ℕ → ℝ ↦ g 0)
    rw [← h]
    have hmapc : (κ.pathKernel x).map (fun _ : ℕ → S ↦ x) = Measure.dirac x := by
      rw [Measure.map_const, measure_univ, one_smul]
    rw [hmapc]
  have h0exp : Pexp.map (fun g : ℕ → ℝ ↦ g 0) = expMeasure 1 := by
    simpa [Pexp] using Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ (expMeasure (1 : ℝ) : Measure ℝ)) 0
  rw [hstep1, Measure.map_congr hae, hstep2, h0exp]

private theorem indepFun_subtype_mk {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure Ω} {f : Ω → α} {g : Ω → β} {q : α → Prop} (hq : ∀ ω, q (f ω))
    (h : IndepFun f g μ) :
    IndepFun (fun ω ↦ (⟨f ω, hq ω⟩ : Subtype q)) g μ := by
  refine (indepFun_iff_measure_inter_preimage_eq_mul (f := fun ω ↦ (⟨f ω, hq ω⟩ : Subtype q))).2
    fun s t hs ht ↦ ?_
  obtain ⟨s', hs'm, rfl⟩ :=
    (MeasurableSpace.measurableSet_comap (f := (Subtype.val : Subtype q → α))).1 hs
  have hpre : (fun ω ↦ (⟨f ω, hq ω⟩ : Subtype q)) ⁻¹' (Subtype.val ⁻¹' s') = f ⁻¹' s' := rfl
  rw [hpre]
  exact (indepFun_iff_measure_inter_preimage_eq_mul).1 h s' t hs'm ht

private theorem indepFun_tau_tailY {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) {x : S}
    (hx : ¬ IsAbsorbing (Q x) x) :
    IndepFun (fun y : PureJumpPath S ↦ (jumpTime y.1 1).untopD 0)
      (fun y : PureJumpPath S ↦ shiftPure ((jumpTime y.1 1).untopD 0) y) (Q x) := by
  have h1 : IndepFun (fun y : PureJumpPath S ↦
        shiftPath ((jumpTime y.1 1).untopD 0) y.1)
      (fun y : PureJumpPath S ↦ (jumpTime y.1 1).untopD 0) (Q x) :=
    (indepFun_shiftPath_jumpTime_one hQ hx).comp measurable_id
      (Measurable.untopD (0 : ℝ≥0) (measurable_id : Measurable id))
  have h2 := indepFun_subtype_mk
    (f := fun y : PureJumpPath S ↦ shiftPath ((jumpTime y.1 1).untopD 0) y.1)
    (q := IsPureJumpPath)
    (fun y => isPureJumpPath_shiftPath' y.2 ((jumpTime y.1 1).untopD 0)) h1
  exact h2.symm

private theorem map_first_pair_ours {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hα : HasRateKernel μ α) (hQ : IsPureJumpFamily μ Q) {x : S}
    (hx : ¬ IsAbsorbing (Q x) x) :
    (Q x).map (fun y : PureJumpPath S ↦
      (x, (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ) * (rate α x).toReal)) =
      (Measure.dirac x).prod (expMeasure 1) := by
  have _ : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hαprops := HasRateKernel_properties hα
  have hfinRate : ∀ z : S, rate α z ≠ ⊤ := fun z ↦ (hαprops.1 z).ne
  have hc_ne : rate α x ≠ 0 := by
    have hiff := (HasRateKernel_jumpKernel_spec hα hQ x).2.2.1
    exact fun h ↦ hx (hiff.2 h)
  have h2 : (Q x).map (fun y : PureJumpPath S ↦
        (x, (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ) * (rate α x).toReal)) =
      (Measure.dirac x).prod ((Q x).map (fun y : PureJumpPath S ↦
        (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ) * (rate α x).toReal)) := by
    refine map_const_prod (μ := Q x) ?_
    exact ((Measurable.untopD (0 : ℝ≥0) (measurable_jumpTime (S := S) 1)).subtype_coe).mul measurable_const
  have h3 : (Q x).map (fun y : PureJumpPath S ↦
        (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ) * (rate α x).toReal) = expMeasure 1 := by
    have hcpos : 0 < (rate α x).toReal := ENNReal.toReal_pos hc_ne (hfinRate x)
    have hTlaw : HasLaw (fun y : PureJumpPath S ↦
        (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ)) (expMeasure (rate α x).toReal) (Q x) := by
      rw [show rate α x = holdingRate (Q x) from (HasRateKernel_jumpKernel_spec hα hQ x).1]
      exact (hasLaw_jumpTime_one hQ hx).2.2.2
    have hfun : (fun y : PureJumpPath S ↦
        (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ) * (rate α x).toReal) =
        (fun t : ℝ ↦ (rate α x).toReal * t) ∘
          (fun y : PureJumpPath S ↦ (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ)) := by
      funext y
      simp only [Function.comp_apply]
      ring_nf
    have hg : Measurable fun t : ℝ ↦ (rate α x).toReal * t :=
      measurable_const_mul (rate α x).toReal
    have hf : Measurable fun y : PureJumpPath S ↦
        (((jumpTime y.1 1).untopD 0 : ℝ≥0) : ℝ) :=
      (Measurable.untopD (0 : ℝ≥0) (measurable_jumpTime (S := S) 1)).subtype_coe
    rw [hfun, ← Measure.map_map hg hf, hTlaw.map_eq, map_expMeasure_mul hcpos]
  rw [h2, h3]

private theorem map_rotate {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure α} {ν : Measure β} {ρ : Measure γ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (f : α → δ) (hf : Measurable f) :
    (μ.prod (ν.prod ρ)).map (fun p : α × (β × γ) ↦ (p.2.1, (f p.1, p.2.2))) =
      ν.prod ((μ.map f).prod ρ) := by
  have hmeas : Measurable fun p : α × (β × γ) ↦ (p.2.1, (f p.1, p.2.2)) :=
    (measurable_fst.comp measurable_snd).prodMk
      ((hf.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have _ : IsProbabilityMeasure
      ((μ.prod (ν.prod ρ)).map (fun p : α × (β × γ) ↦ (p.2.1, (f p.1, p.2.2)))) := ⟨by
    rw [Measure.map_apply hmeas MeasurableSet.univ]; simp⟩
  refine Measure.ext_prod₃ fun {s t u} hs ht hu ↦ ?_
  have hpre : (fun p : α × (β × γ) ↦ (p.2.1, (f p.1, p.2.2))) ⁻¹'
      (s ×ˢ (t ×ˢ u)) = (f ⁻¹' t) ×ˢ (s ×ˢ u) := by
    ext p
    simp [and_assoc, and_comm]
  rw [Measure.map_apply hmeas (hs.prod (ht.prod hu)), hpre,
    Measure.prod_prod (f ⁻¹' t) (s ×ˢ u), Measure.prod_prod s u,
    Measure.prod_prod s (t ×ˢ u), Measure.prod_prod t u,
    Measure.map_apply hf ht]
  ac_rfl

private noncomputable def tauFun {S : Type*} (y : PureJumpPath S) : ℝ≥0 :=
  (jumpTime y.1 1).untopD 0

private noncomputable def tailYFun {S : Type*} [MeasurableSpace S] (y : PureJumpPath S) :
    PureJumpPath S :=
  shiftPure (tauFun y) y

private theorem measurable_tauFun {S : Type*} [MeasurableSpace S] [MeasurableEq S] :
    Measurable (tauFun (S := S)) :=
  Measurable.untopD (0 : ℝ≥0) (measurable_jumpTime (S := S) 1)

private theorem measurable_tailYFun {S : Type*} [MeasurableSpace S] [MeasurableEq S] :
    Measurable (tailYFun (S := S)) :=
  measurable_shiftPure (measurable_tauFun (S := S))

private theorem map_tailSeq_ours {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hα : HasRateKernel μ α) (hQ : IsPureJumpFamily μ Q) {x : S}
    (hx : ¬ IsAbsorbing (Q x) x) :
    ((Q x).map (tailYFun (S := S)) |>.prod Pexp).map (pairPath α) =
      (α.jumpKernel x).bind (fun z ↦ oursPairMeasure α Q z) := by
  have _ : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have _ : IsProbabilityMeasure Pexp := isProbabilityMeasure_Pexp
  have hpairPath : Measurable (pairPath α : PureJumpPath S × (ℕ → ℝ) → ℕ → S × ℝ) :=
    measurable_pi_iff.2 fun n ↦ measurable_pairPath_coord α n
  have hmeasK : Measurable fun z : S ↦ (Q z).prod Pexp :=
    measurable_prod_const_right (κ := Q) (ρ := Pexp)
  have hshift : (Q x).map (tailYFun (S := S)) =
      (α.jumpKernel x).bind Q := by
    have hfun : tailYFun (S := S) = fun y : PureJumpPath S ↦
        shiftPure ((jumpTime y.1 1).untopD 0) y := by
      funext y
      rfl
    rw [hfun]
    exact map_shiftPure_of_rateKernel hα hQ hx
  rw [hshift, prod_bind_measure (μ := α.jumpKernel x) (κ := Q) (ρ := Pexp)]
  rw [Measure.map_bind (m := α.jumpKernel x)
    (f := fun z : S ↦ (Q z).prod Pexp) (g := pairPath α)
    hmeasK.aemeasurable hpairPath.aemeasurable]
  rfl

private theorem map_split_ours {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hα : HasRateKernel μ α) (hQ : IsPureJumpFamily μ Q) {x : S}
    (hx : ¬ IsAbsorbing (Q x) x) :
    ((Q x).prod Pexp).map (fun p : PureJumpPath S × (ℕ → ℝ) ↦
        (pairPath α p 0, fun n ↦ pairPath α p (n + 1))) =
      ((Measure.dirac x).prod (expMeasure 1)).prod
        ((α.jumpKernel x).bind (fun z ↦ oursPairMeasure α Q z)) := by
  have _ : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have _ : IsProbabilityMeasure Pexp := isProbabilityMeasure_Pexp
  have _ : IsProbabilityMeasure (Q x) := (isMarkovKernel_of_isPureJumpFamily hQ).isProbabilityMeasure x
  have _ : IsProbabilityMeasure ((Q x).map tauFun) := ⟨by
    rw [Measure.map_apply (measurable_tauFun (S := S)) MeasurableSet.univ]; simp⟩
  have _ : IsProbabilityMeasure ((Q x).map tailYFun) := ⟨by
    rw [Measure.map_apply (measurable_tailYFun (S := S)) MeasurableSet.univ]; simp⟩
  let φ : ℝ≥0 → S × ℝ := fun r ↦ (x, ((r : ℝ≥0) : ℝ) * (rate α x).toReal)
  have hφ : Measurable φ :=
    measurable_const.prodMk ((measurable_subtype_coe : Measurable fun r : ℝ≥0 ↦ (r : ℝ)).mul measurable_const)
  have hpairPath : Measurable (pairPath α : PureJumpPath S × (ℕ → ℝ) → ℕ → S × ℝ) :=
    measurable_pi_iff.2 fun n ↦ measurable_pairPath_coord α n
  have hτ : Measurable (tauFun (S := S)) := measurable_tauFun
  have htY : Measurable (tailYFun (S := S)) := measurable_tailYFun
  have htailG : Measurable fun g : ℕ → ℝ ↦ fun k ↦ g (k + 1) :=
    measurable_pi_iff.2 fun k ↦ measurable_pi_apply (k + 1)
  have htailFun : Measurable fun p : PureJumpPath S × (ℕ → ℝ) ↦
      (tailYFun p.1, tailGFun p) :=
    (htY.comp measurable_fst).prodMk (measurable_tailGFun (S := S))
  have htriple : Measurable fun p : PureJumpPath S × (ℕ → ℝ) ↦
      (tauFun p.1, (tailYFun p.1, tailGFun p)) :=
    (hτ.comp measurable_fst).prodMk
      ((htY.comp measurable_fst).prodMk (htailG.comp measurable_snd))
  -- law of the triple
  have hIndep : IndepFun (tauFun (S := S)) (tailYFun (S := S)) (Q x) :=
    indepFun_tau_tailY hQ hx
  have hprodτ : (Q x).map (fun y : PureJumpPath S ↦ (tauFun y, tailYFun y)) =
      ((Q x).map tauFun).prod ((Q x).map tailYFun) :=
    hIndep.map_prod_eq_prod_map_map hτ.aemeasurable htY.aemeasurable
  have hmap1 : ((Q x).prod Pexp).map (fun p : PureJumpPath S × (ℕ → ℝ) ↦
        ((tauFun p.1, tailYFun p.1), tailGFun p)) =
      ((Q x).map (fun y : PureJumpPath S ↦ (tauFun y, tailYFun y))).prod Pexp := by
    have hf : Measurable fun y : PureJumpPath S ↦ (tauFun y, tailYFun y) := hτ.prodMk htY
    have hmap := Measure.map_prod_map (Q x) Pexp hf htailG
    rw [map_tail_Pexp] at hmap
    have hfun : (fun p : PureJumpPath S × (ℕ → ℝ) ↦
          ((tauFun p.1, tailYFun p.1), tailGFun p)) =
        Prod.map (fun y : PureJumpPath S ↦ (tauFun y, tailYFun y))
          (fun g : ℕ → ℝ ↦ fun k ↦ g (k + 1)) := rfl
    rw [hfun]
    exact hmap.symm
  have htripleLaw : ((Q x).prod Pexp).map (fun p : PureJumpPath S × (ℕ → ℝ) ↦
        (tauFun p.1, (tailYFun p.1, tailGFun p))) =
      ((Q x).map tauFun).prod (((Q x).map tailYFun).prod Pexp) := by
    calc
      ((Q x).prod Pexp).map (fun p : PureJumpPath S × (ℕ → ℝ) ↦
          (tauFun p.1, (tailYFun p.1, tailGFun p)))
          = (((Q x).prod Pexp).map (fun p : PureJumpPath S × (ℕ → ℝ) ↦
              ((tauFun p.1, tailYFun p.1), tailGFun p))).map MeasurableEquiv.prodAssoc := by
            have hH : Measurable fun p : PureJumpPath S × (ℕ → ℝ) ↦
                ((tauFun p.1, tailYFun p.1), tailGFun p) :=
              ((hτ.comp measurable_fst).prodMk (htY.comp measurable_fst)).prodMk
                (htailG.comp measurable_snd)
            have hfun : (fun p : PureJumpPath S × (ℕ → ℝ) ↦
                (tauFun p.1, (tailYFun p.1, tailGFun p))) =
                (MeasurableEquiv.prodAssoc :
                  ((ℝ≥0 × PureJumpPath S) × (ℕ → ℝ)) → ℝ≥0 × PureJumpPath S × (ℕ → ℝ)) ∘
                  (fun p : PureJumpPath S × (ℕ → ℝ) ↦
                    ((tauFun p.1, tailYFun p.1), tailGFun p)) := by
              funext p
              rfl
            rw [hfun, Measure.map_map MeasurableEquiv.prodAssoc.measurable hH]
      _ = ((((Q x).map tauFun).prod ((Q x).map tailYFun)).prod Pexp).map
            MeasurableEquiv.prodAssoc := by rw [hmap1, hprodτ]
      _ = ((Q x).map tauFun).prod (((Q x).map tailYFun).prod Pexp) :=
            Measure.prodAssoc_prod
  -- rewrite split map a.e. as ψ ∘ triple
  have hpairae : (fun p : PureJumpPath S × (ℕ → ℝ) ↦
        (pairPath α p 0, fun n ↦ pairPath α p (n + 1))) =ᵐ[((Q x).prod Pexp)]
      fun p ↦ (φ (tauFun p.1), pairPath α (tailYFun p.1, tailGFun p)) := by
    filter_upwards [ae_fst_of_prod (show ∀ᵐ y ∂(Q x), y.1 0 = x from by
        have hzero : (Q x) {y : PureJumpPath S | y.1 0 ≠ x} = 0 := by
          have h := congrArg (fun ν : Measure S ↦ ν ({x}ᶜ))
            (map_apply_zero_of_isPureJumpFamily hQ x)
          rw [Measure.map_apply (measurable_pureJumpPath_apply (S := S) 0)
            (measurableSet_singleton x).compl] at h
          have hdirac : (Measure.dirac x : Measure S) ({x}ᶜ) = 0 := by simp
          rw [hdirac] at h
          have hset : (fun y : PureJumpPath S ↦ y.1 0) ⁻¹' ({x}ᶜ) = {y | y.1 0 ≠ x} := by
            ext y; simp
          rwa [hset] at h
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with y hy
        exact not_not.1 hy),
      ae_fst_of_prod ((hasLaw_jumpTime_one hQ hx).2.2.1)] with p h0 hτ
    have hval0 : canY p.1 0 = x := h0
    have hτ0 : jumpTime p.1.1 0 ≠ ⊤ := by simp [jumpTime_zero]
    have hτ1 : jumpTime p.1.1 1 ≠ ⊤ := hτ
    have hc0 : rate α (canY p.1 0) ≠ 0 := by
      have hiff := (HasRateKernel_jumpKernel_spec hα hQ x).2.2.1
      rw [hval0]
      exact fun h ↦ hx (hiff.2 h)
    have hg0 : canGamma α p.1 p.2 0 =
        ((((jumpTime p.1.1 1).untopD 0 : ℝ≥0) -
          ((jumpTime p.1.1 0).untopD 0 : ℝ≥0) : ℝ≥0) : ℝ) *
          (rate α (canY p.1 0)).toReal := by
      unfold canGamma
      simp only [hτ0, hc0, hτ1, or_self, ite_false]
    have hτzero : (jumpTime p.1.1 0).untopD 0 = 0 := by simp [jumpTime_zero]
    have hfirst : pairPath α p 0 = φ (tauFun p.1) := by
      rw [pairPath, hval0, hg0, hval0, hτzero]
      simp [φ, tauFun]
    have hseq : jumpTime p.1.1 1 = ((tauFun p.1 : ℝ≥0) : WithTop ℝ≥0) := by
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hτ1
      rw [← hs]
      change (s : WithTop ℝ≥0) =
        (((jumpTime p.1.1 1).untopD 0 : ℝ≥0) : WithTop ℝ≥0)
      rw [← hs, WithTop.untopD_coe]
    have hss : jumpTime p.1.1 1 = ((tauFun p.1 : ℝ≥0) : WithTop ℝ≥0) := hseq
    have hsecond : (fun n ↦ pairPath α p (n + 1)) =
        pairPath α (tailYFun p.1, tailGFun p) := by
      funext n
      rw [pairPath]
      ext1
      · exact canY_succ_eq_shiftPure hss n
      · exact canGamma_succ_eq_shiftPure α hss p.2 n
    rw [hfirst, hsecond]
  have hψ : Measurable fun q : ℝ≥0 × (PureJumpPath S × (ℕ → ℝ)) ↦
      (φ q.1, pairPath α q.2) :=
    (hφ.comp measurable_fst).prodMk (hpairPath.comp measurable_snd)
  have hsplitEq : (fun p : PureJumpPath S × (ℕ → ℝ) ↦
        (φ (tauFun p.1), pairPath α (tailYFun p.1, tailGFun p))) =
      (fun q : ℝ≥0 × (PureJumpPath S × (ℕ → ℝ)) ↦ (φ q.1, pairPath α q.2)) ∘
        (fun p : PureJumpPath S × (ℕ → ℝ) ↦
          (tauFun p.1, (tailYFun p.1, tailGFun p))) := rfl
  calc
    ((Q x).prod Pexp).map (fun p : PureJumpPath S × (ℕ → ℝ) ↦
        (pairPath α p 0, fun n ↦ pairPath α p (n + 1)))
        = ((Q x).prod Pexp).map (fun p : PureJumpPath S × (ℕ → ℝ) ↦
            (φ (tauFun p.1), pairPath α (tailYFun p.1, tailGFun p))) :=
          Measure.map_congr hpairae
    _ = (((Q x).prod Pexp).map (fun p : PureJumpPath S × (ℕ → ℝ) ↦
          (tauFun p.1, (tailYFun p.1, tailGFun p)))).map
            (fun q : ℝ≥0 × (PureJumpPath S × (ℕ → ℝ)) ↦ (φ q.1, pairPath α q.2)) := by
          rw [hsplitEq, Measure.map_map hψ htriple]
    _ = ((((Q x).map tauFun).prod (((Q x).map tailYFun).prod Pexp)).map
            (fun q : ℝ≥0 × (PureJumpPath S × (ℕ → ℝ)) ↦ (φ q.1, pairPath α q.2))) := by
          rw [htripleLaw]
    _ = (((Q x).map tauFun).map φ).prod
          ((((Q x).map tailYFun).prod Pexp).map (pairPath α)) := by
          change Measure.map (Prod.map φ (pairPath α))
            (((Q x).map tauFun).prod (((Q x).map tailYFun).prod Pexp)) = _
          rw [← Measure.map_prod_map ((Q x).map tauFun)
            (((Q x).map tailYFun).prod Pexp) hφ hpairPath]
    _ = ((Measure.dirac x).prod (expMeasure 1)).prod
          ((α.jumpKernel x).bind (fun z ↦ oursPairMeasure α Q z)) := by
          have h1 : ((Q x).map tauFun).map φ = (Measure.dirac x).prod (expMeasure 1) := by
            rw [Measure.map_map hφ hτ]
            simpa [Function.comp_def, φ, tauFun] using map_first_pair_ours hα hQ hx
          have h2 : (((Q x).map tailYFun).prod Pexp).map (pairPath α) =
              (α.jumpKernel x).bind (fun z ↦ oursPairMeasure α Q z) :=
            map_tailSeq_ours hα hQ hx
          rw [h1, h2]

private theorem ae_eval_zero_pathKernel {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] (x : S) :
    ∀ᵐ w ∂(κ.pathKernel x), w 0 = x := by
  have h0 : (κ.pathKernel x).map (fun w : ℕ → S ↦ w 0) = Measure.dirac x :=
    (Kallenberg.Internal.Markov.isPathLaw_pathKernel κ x).map_bot
  have hzero : (κ.pathKernel x) {w : ℕ → S | w 0 ≠ x} = 0 := by
    have h := congrArg (fun ν : Measure S ↦ ν ({x}ᶜ)) h0
    rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton x).compl] at h
    have hdirac : (Measure.dirac x : Measure S) ({x}ᶜ) = 0 := by simp
    rw [hdirac] at h
    have hset : (fun w : ℕ → S ↦ w 0) ⁻¹' ({x}ᶜ) = {w | w 0 ≠ x} := by
      ext w
      simp
    rwa [hset] at h
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with w hw
  exact not_not.1 hw

private theorem map_bind_prod_pairRaw {S : Type*} [MeasurableSpace S]
    (α : Kernel S S) (x : S) :
    (((α.jumpKernel x).bind (α.jumpKernel).pathKernel).prod Pexp).map pairRaw =
      (α.jumpKernel x).bind (fun z ↦ targetPairMeasure α z) := by
  let κ : Kernel S S := α.jumpKernel
  have _ : IsProbabilityMeasure Pexp := isProbabilityMeasure_Pexp
  have hmeasK : Measurable fun z : S ↦ (κ.pathKernel z).prod Pexp :=
    measurable_prod_const_right (κ := κ.pathKernel) (ρ := Pexp)
  rw [prod_bind_measure (μ := κ x) (κ := κ.pathKernel) (ρ := Pexp)]
  rw [Measure.map_bind (m := κ x) (f := fun z : S ↦ (κ.pathKernel z).prod Pexp)
    (g := pairRaw) hmeasK.aemeasurable measurable_pairRaw.aemeasurable]
  rfl

private theorem map_split_target {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (α : Kernel S S) (x : S) :
    (targetPairMeasure α x).map (fun p : ℕ → S × ℝ ↦ (p 0, fun n ↦ p (n + 1))) =
      ((Measure.dirac x).prod (expMeasure 1)).prod
        ((α.jumpKernel x).bind (fun z ↦ targetPairMeasure α z)) := by
  let κ : Kernel S S := α.jumpKernel
  have _ : IsProbabilityMeasure Pexp := isProbabilityMeasure_Pexp
  have _ : IsProbabilityMeasure (Pexp.map fun g : ℕ → ℝ ↦ g 0) := ⟨by
    rw [Measure.map_apply (measurable_pi_apply 0) MeasurableSet.univ]; simp⟩
  have _ : IsProbabilityMeasure (κ x) := (show IsMarkovKernel κ from inferInstance).isProbabilityMeasure x
  have hpairRaw : Measurable (pairRaw (S := S)) := measurable_pairRaw
  have heval : Measurable fun p : ℕ → S × ℝ ↦ p 0 := measurable_pi_apply 0
  have htail : Measurable fun p : ℕ → S × ℝ ↦ fun n ↦ p (n + 1) :=
    measurable_pi_iff.2 fun n ↦ measurable_pi_apply (n + 1)
  have hsplit : Measurable fun p : ℕ → S × ℝ ↦ (p 0, fun n ↦ p (n + 1)) :=
    heval.prodMk htail
  have hshift : Measurable (shiftPath 1 : (ℕ → S) → ℕ → S) :=
    Measurable.of_eval fun n ↦ measurable_pi_apply (n + 1)
  have htailG : Measurable fun g : ℕ → ℝ ↦ fun k ↦ g (k + 1) :=
    measurable_pi_iff.2 fun k ↦ measurable_pi_apply (k + 1)
  -- Step 0: split after pairRaw
  have hF1 : ((κ.pathKernel x).prod Pexp).map
        (fun q : (ℕ → S) × (ℕ → ℝ) ↦
          ((q.1 0, q.2 0), pairRaw (shiftPath 1 q.1, fun k ↦ q.2 (k + 1)))) =
      (targetPairMeasure α x).map (fun p : ℕ → S × ℝ ↦ (p 0, fun n ↦ p (n + 1))) := by
    rw [targetPairMeasure, Measure.map_map hsplit hpairRaw]
    rfl
  -- replace w 0 by x a.e.
  have hw0 : ∀ᵐ w ∂(κ.pathKernel x), w 0 = x := ae_eval_zero_pathKernel κ x
  have hae : (fun q : (ℕ → S) × (ℕ → ℝ) ↦
        ((q.1 0, q.2 0), pairRaw (shiftPath 1 q.1, fun k ↦ q.2 (k + 1)))) =ᵐ[((κ.pathKernel x).prod Pexp)]
      (fun q : (ℕ → S) × (ℕ → ℝ) ↦
        ((x, q.2 0), pairRaw (shiftPath 1 q.1, fun k ↦ q.2 (k + 1)))) := by
    filter_upwards [ae_fst_of_prod hw0] with q hq
    simp [hq]
  -- Step A: law of (w, (g0, tailG g))
  let hfun : (ℕ → ℝ) → ℝ × (ℕ → ℝ) := fun g ↦ (g 0, fun k ↦ g (k + 1))
  have hfun_meas : Measurable hfun :=
    (measurable_pi_apply 0).prodMk htailG
  have hA : ((κ.pathKernel x).prod Pexp).map
        (fun q : (ℕ → S) × (ℕ → ℝ) ↦ (q.1, (q.2 0, fun k ↦ q.2 (k + 1)))) =
      (κ.pathKernel x).prod ((expMeasure 1).prod Pexp) := by
    have hmap := Measure.map_prod_map (κ.pathKernel x) Pexp measurable_id hfun_meas
    rw [Measure.map_id, map_eval0_tailG_Pexp] at hmap
    have hf : (fun q : (ℕ → S) × (ℕ → ℝ) ↦
        (q.1, (q.2 0, fun k ↦ q.2 (k + 1)))) = Prod.map id hfun := rfl
    rw [hf]
    exact hmap.symm
  -- Step B: rotate and shift
  have hrot_meas : Measurable fun p : (ℕ → S) × (ℝ × (ℕ → ℝ)) ↦
      (p.2.1, (shiftPath 1 p.1, p.2.2)) :=
    (measurable_fst.comp measurable_snd).prodMk
      ((hshift.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hB : ((κ.pathKernel x).prod ((expMeasure 1).prod Pexp)).map
        (fun p : (ℕ → S) × (ℝ × (ℕ → ℝ)) ↦
          (p.2.1, (shiftPath 1 p.1, p.2.2))) =
      (expMeasure 1).prod (((κ x).bind κ.pathKernel).prod Pexp) := by
    rw [map_rotate (μ := κ.pathKernel x) (ν := expMeasure 1) (ρ := Pexp) (shiftPath 1) hshift,
      map_shift_pathKernel κ x]
  -- Step C: map to (first pair, tail pair)
  have hconst_meas : Measurable fun r : ℝ ↦ (x, r) := measurable_const.prodMk measurable_id
  have hC : ((expMeasure 1).prod (((κ x).bind κ.pathKernel).prod Pexp)).map
        (fun p : ℝ × ((ℕ → S) × (ℕ → ℝ)) ↦ ((x, p.1), pairRaw p.2)) =
      ((Measure.dirac x).prod (expMeasure 1)).prod
        ((κ x).bind (fun z ↦ targetPairMeasure α z)) := by
    have hmap := Measure.map_prod_map (expMeasure 1)
      (((κ x).bind κ.pathKernel).prod Pexp) hconst_meas hpairRaw
    have hfun : (fun p : ℝ × ((ℕ → S) × (ℕ → ℝ)) ↦ ((x, p.1), pairRaw p.2)) =
        Prod.map (fun r : ℝ ↦ (x, r)) pairRaw := rfl
    rw [hfun, ← hmap]
    congr 1
    · have hc : (expMeasure 1).map (fun r : ℝ ↦ (x, r)) =
          (Measure.dirac x).prod (expMeasure 1) := by
        have := map_const_prod (μ := expMeasure 1) (x := x) (f := id) measurable_id
        simp only [Measure.map_id] at this
        exact this
      exact hc
    · exact map_bind_prod_pairRaw α x
  -- Combine
  have hrot_comp : (fun q : (ℕ → S) × (ℕ → ℝ) ↦
        ((x, q.2 0), pairRaw (shiftPath 1 q.1, fun k ↦ q.2 (k + 1)))) =
      (fun p : ℝ × ((ℕ → S) × (ℕ → ℝ)) ↦ ((x, p.1), pairRaw p.2)) ∘
        ((fun p : (ℕ → S) × (ℝ × (ℕ → ℝ)) ↦ (p.2.1, (shiftPath 1 p.1, p.2.2))) ∘
          (fun q : (ℕ → S) × (ℕ → ℝ) ↦ (q.1, (q.2 0, fun k ↦ q.2 (k + 1))))) := by
    funext q
    rfl
  have hAfun : Measurable fun q : (ℕ → S) × (ℕ → ℝ) ↦
      (q.1, (q.2 0, fun k ↦ q.2 (k + 1))) :=
    measurable_fst.prodMk
      (((measurable_pi_apply 0).comp measurable_snd).prodMk (htailG.comp measurable_snd))
  have hCmeas : Measurable fun p : ℝ × ((ℕ → S) × (ℕ → ℝ)) ↦ ((x, p.1), pairRaw p.2) :=
    (hconst_meas.comp measurable_fst).prodMk (hpairRaw.comp measurable_snd)
  have hF2 : ((κ.pathKernel x).prod Pexp).map
        (fun q : (ℕ → S) × (ℕ → ℝ) ↦
          ((x, q.2 0), pairRaw (shiftPath 1 q.1, fun k ↦ q.2 (k + 1)))) =
      ((Measure.dirac x).prod (expMeasure 1)).prod
        ((κ x).bind (fun z ↦ targetPairMeasure α z)) := by
    rw [hrot_comp, ← Measure.map_map hCmeas (hrot_meas.comp hAfun),
      ← Measure.map_map hrot_meas hAfun, hA, hB, hC]
  calc
    (targetPairMeasure α x).map (fun p : ℕ → S × ℝ ↦ (p 0, fun n ↦ p (n + 1)))
        = ((κ.pathKernel x).prod Pexp).map
            (fun q : (ℕ → S) × (ℕ → ℝ) ↦
              ((q.1 0, q.2 0), pairRaw (shiftPath 1 q.1, fun k ↦ q.2 (k + 1)))) := hF1.symm
    _ = ((κ.pathKernel x).prod Pexp).map
            (fun q : (ℕ → S) × (ℕ → ℝ) ↦
              ((x, q.2 0), pairRaw (shiftPath 1 q.1, fun k ↦ q.2 (k + 1)))) :=
          Measure.map_congr hae
    _ = ((Measure.dirac x).prod (expMeasure 1)).prod
          ((κ x).bind (fun z ↦ targetPairMeasure α z)) := hF2

private noncomputable def finSuccEquiv (A : Type*) [MeasurableSpace A] (N : ℕ) :
    (Fin (N + 1) → A) ≃ᵐ A × (Fin N → A) where
  toFun f := (f 0, fun j ↦ f j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv p := by
    ext <;> simp
  measurable_toFun :=
    (measurable_pi_apply (X := fun _ : Fin (N + 1) ↦ A) 0).prodMk
      (measurable_pi_iff.2 fun j ↦ measurable_pi_apply (X := fun _ : Fin (N + 1) ↦ A) j.succ)
  measurable_invFun := measurable_pi_iff.2 fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [Fin.cons_zero] using (measurable_fst : Measurable fun p : A × (Fin N → A) ↦ p.1)
    · simpa [Fin.cons_succ, Function.comp_def] using
        ((measurable_pi_apply (X := fun _ : Fin N ↦ A) j).comp
          (measurable_snd : Measurable fun p : A × (Fin N → A) ↦ p.2))

private noncomputable def pref {A : Type*} [MeasurableSpace A] (N : ℕ)
    (ν : Measure (ℕ → A)) : Measure (Fin N → A) :=
  ν.map fun p : ℕ → A ↦ fun i : Fin N ↦ p i

private theorem measurable_prefix {A : Type*} [MeasurableSpace A] (N : ℕ) :
    Measurable fun p : ℕ → A ↦ fun i : Fin N ↦ p i :=
  measurable_pi_iff.2 fun i ↦ measurable_pi_apply (X := fun _ : ℕ ↦ A) i

private theorem isProbabilityMeasure_pref {A : Type*} [MeasurableSpace A] {N : ℕ}
    {ν : Measure (ℕ → A)} [IsProbabilityMeasure ν] : IsProbabilityMeasure (pref N ν) := ⟨by
  rw [pref, Measure.map_apply (measurable_prefix N) MeasurableSet.univ]
  simp⟩

private noncomputable def splitPref {A : Type*} [MeasurableSpace A] (N : ℕ)
    (ν : Measure (ℕ → A)) : Measure (A × (Fin N → A)) :=
  ν.map fun p : ℕ → A ↦ (p 0, fun i : Fin N ↦ p i.succ)

private theorem splitPref_eq_pref_succ_map {A : Type*} [MeasurableSpace A] (N : ℕ)
    (ν : Measure (ℕ → A)) :
    (pref (N + 1) ν).map (finSuccEquiv A N) = splitPref N ν := by
  rw [pref, splitPref, Measure.map_map (finSuccEquiv A N).measurable (measurable_prefix (N + 1))]
  congr 1

private theorem pref_succ_eq_of_splitPref_eq {A : Type*} [MeasurableSpace A] {N : ℕ}
    {ν₁ ν₂ : Measure (ℕ → A)} (h : splitPref N ν₁ = splitPref N ν₂) :
    pref (N + 1) ν₁ = pref (N + 1) ν₂ := by
  have h1 := congrArg (fun μ ↦ μ.map (finSuccEquiv A N).symm) h
  rw [← splitPref_eq_pref_succ_map, ← splitPref_eq_pref_succ_map] at h1
  have hcomp : ∀ ν : Measure (ℕ → A),
      ((pref (N + 1) ν).map (finSuccEquiv A N)).map (finSuccEquiv A N).symm = pref (N + 1) ν := by
    intro ν
    rw [Measure.map_map (finSuccEquiv A N).symm.measurable (finSuccEquiv A N).measurable]
    simp
  rwa [hcomp, hcomp] at h1

private theorem pref_zero_eq {A : Type*} [MeasurableSpace A] {ν : Measure (ℕ → A)}
    [IsProbabilityMeasure ν] :
    pref (A := A) 0 ν = Measure.dirac (default : Fin 0 → A) := by
  have _ : IsProbabilityMeasure (pref (A := A) 0 ν) := isProbabilityMeasure_pref
  refine Measure.ext fun s hs => ?_
  by_cases hdef : (default : Fin 0 → A) ∈ s
  · have hsuniv : s = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      have hx : x = default := Subsingleton.elim x default
      rw [hx]
      exact hdef
    rw [hsuniv, measure_univ]
    simp
  · have hse : s = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hx' : x = default := Subsingleton.elim x default
      rw [hx'] at hx
      exact hdef hx
    rw [hse, measure_empty]
    simp

private theorem pref_zero_eq_of_prob {A : Type*} [MeasurableSpace A]
    {ν₁ ν₂ : Measure (ℕ → A)} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    pref (A := A) 0 ν₁ = pref (A := A) 0 ν₂ := by
  rw [pref_zero_eq (ν := ν₁), pref_zero_eq (ν := ν₂)]

private theorem meas_oursPairMeasure {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    (α : Kernel S S) (Q : Kernel S (PureJumpPath S)) [IsMarkovKernel Q] :
    Measurable fun z : S ↦ oursPairMeasure α Q z := by
  have _ : IsProbabilityMeasure Pexp := isProbabilityMeasure_Pexp
  have hpairPath : Measurable (pairPath α : PureJumpPath S × (ℕ → ℝ) → ℕ → S × ℝ) :=
    measurable_pi_iff.2 fun n ↦ measurable_pairPath_coord α n
  have hprod : Measurable fun z : S ↦ (Q z).prod Pexp :=
    measurable_prod_const_right (κ := Q) (ρ := Pexp)
  exact (Measure.measurable_map (pairPath α) hpairPath).comp hprod

private theorem meas_targetPairMeasure {S : Type*} [MeasurableSpace S]
    (α : Kernel S S) :
    Measurable fun z : S ↦ targetPairMeasure α z := by
  have _ : IsProbabilityMeasure Pexp := isProbabilityMeasure_Pexp
  have hprod : Measurable fun z : S ↦ ((α.jumpKernel).pathKernel z).prod Pexp :=
    measurable_prod_const_right (κ := (α.jumpKernel).pathKernel) (ρ := Pexp)
  exact (Measure.measurable_map pairRaw measurable_pairRaw).comp hprod

private theorem pref_bind {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {κ : Kernel S S} (x : S) {F : S → Measure (ℕ → A)} (hF : Measurable F) (N : ℕ) :
    pref N ((κ x).bind F) = (κ x).bind (fun z ↦ pref N (F z)) := by
  change Measure.map (fun p : ℕ → A ↦ fun i : Fin N ↦ p i) ((κ x).bind F) =
    (κ x).bind (fun z ↦ Measure.map (fun p : ℕ → A ↦ fun i : Fin N ↦ p i) (F z))
  rw [Measure.map_bind hF.aemeasurable (measurable_prefix N).aemeasurable]

private theorem isProbabilityMeasure_oursPairMeasure {S : Type*} [MeasurableSpace S]
    [MeasurableEq S] (α : Kernel S S) (Q : Kernel S (PureJumpPath S)) [IsMarkovKernel Q]
    (z : S) : IsProbabilityMeasure (oursPairMeasure α Q z) := by
  have _ : IsProbabilityMeasure Pexp := isProbabilityMeasure_Pexp
  have hpairPath : Measurable (pairPath α : PureJumpPath S × (ℕ → ℝ) → ℕ → S × ℝ) :=
    measurable_pi_iff.2 fun n ↦ measurable_pairPath_coord α n
  rw [oursPairMeasure]
  exact (Measure.isProbabilityMeasure_map_iff hpairPath.aemeasurable).2 inferInstance

private theorem isProbabilityMeasure_targetPairMeasure {S : Type*} [MeasurableSpace S]
    (α : Kernel S S) (z : S) : IsProbabilityMeasure (targetPairMeasure α z) := by
  have _ : IsProbabilityMeasure Pexp := isProbabilityMeasure_Pexp
  rw [targetPairMeasure]
  exact (Measure.isProbabilityMeasure_map_iff measurable_pairRaw.aemeasurable).2 inferInstance

private theorem splitPref_eq_restrict_map {A : Type*} [MeasurableSpace A] (N : ℕ)
    (ν : Measure (ℕ → A)) :
    splitPref N ν =
      (ν.map (fun p : ℕ → A ↦ (p 0, fun n ↦ p (n + 1)))).map
        (fun q : A × (ℕ → A) ↦ (q.1, fun i : Fin N ↦ q.2 i)) := by
  have hsplit : Measurable fun p : ℕ → A ↦ (p 0, fun n ↦ p (n + 1)) :=
    (measurable_pi_apply (X := fun _ : ℕ ↦ A) 0).prodMk
      (measurable_pi_iff.2 fun n ↦ measurable_pi_apply (X := fun _ : ℕ ↦ A) (n + 1))
  have hres : Measurable fun q : A × (ℕ → A) ↦ (q.1, fun i : Fin N ↦ q.2 i) :=
    measurable_fst.prodMk ((measurable_prefix N).comp measurable_snd)
  rw [splitPref, Measure.map_map hres hsplit]
  congr 1

private theorem splitPref_ours {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hα : HasRateKernel μ α) (hQ : IsPureJumpFamily μ Q) {x : S}
    (hx : ¬ IsAbsorbing (Q x) x) (N : ℕ) :
    splitPref N (oursPairMeasure α Q x) =
      ((Measure.dirac x).prod (expMeasure 1)).prod
        (pref N ((α.jumpKernel x).bind (fun z ↦ oursPairMeasure α Q z))) := by
  have _ : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have _ : IsProbabilityMeasure Pexp := isProbabilityMeasure_Pexp
  have _ : IsProbabilityMeasure ((α.jumpKernel x).bind (fun z ↦ oursPairMeasure α Q z)) := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ (meas_oursPairMeasure α Q).aemeasurable]
    simp [isProbabilityMeasure_oursPairMeasure α Q]⟩
  let restrictTail : (S × ℝ) × (ℕ → S × ℝ) → (S × ℝ) × (Fin N → S × ℝ) :=
    fun q ↦ (q.1, fun i : Fin N ↦ q.2 i)
  have hres : Measurable restrictTail :=
    measurable_fst.prodMk ((measurable_prefix N).comp measurable_snd)
  have hpairPath : Measurable (pairPath α : PureJumpPath S × (ℕ → ℝ) → ℕ → S × ℝ) :=
    measurable_pi_iff.2 fun n ↦ measurable_pairPath_coord α n
  have hsplitFull : Measurable fun q : ℕ → S × ℝ ↦ (q 0, fun n ↦ q (n + 1)) :=
    (measurable_pi_apply 0).prodMk
      (measurable_pi_iff.2 fun n ↦ measurable_pi_apply (n + 1))
  have hfull : (fun q : ℕ → S × ℝ ↦ (q 0, fun n ↦ q (n + 1))) ∘ pairPath α =
      fun p : PureJumpPath S × (ℕ → ℝ) ↦
        (pairPath α p 0, fun n ↦ pairPath α p (n + 1)) := rfl
  rw [splitPref_eq_restrict_map, oursPairMeasure, Measure.map_map hsplitFull hpairPath, hfull,
    map_split_ours hα hQ hx]
  change Measure.map restrictTail
    (((Measure.dirac x).prod (expMeasure 1)).prod
      ((α.jumpKernel x).bind (fun z ↦ oursPairMeasure α Q z))) = _
  have hmap := Measure.map_prod_map ((Measure.dirac x).prod (expMeasure 1))
    ((α.jumpKernel x).bind (fun z ↦ oursPairMeasure α Q z)) measurable_id (measurable_prefix N)
  rw [Measure.map_id] at hmap
  have hres_eq : restrictTail = Prod.map id (fun p : ℕ → S × ℝ ↦ fun i : Fin N ↦ p i) := rfl
  rw [hres_eq]
  exact hmap.symm

private theorem splitPref_target {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (α : Kernel S S) (x : S) (N : ℕ) :
    splitPref N (targetPairMeasure α x) =
      ((Measure.dirac x).prod (expMeasure 1)).prod
        (pref N ((α.jumpKernel x).bind (fun z ↦ targetPairMeasure α z))) := by
  have _ : IsProbabilityMeasure Pexp := isProbabilityMeasure_Pexp
  have _ : IsProbabilityMeasure ((α.jumpKernel x).bind (fun z ↦ targetPairMeasure α z)) := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ (meas_targetPairMeasure α).aemeasurable]
    simp [isProbabilityMeasure_targetPairMeasure α]⟩
  let restrictTail : (S × ℝ) × (ℕ → S × ℝ) → (S × ℝ) × (Fin N → S × ℝ) :=
    fun q ↦ (q.1, fun i : Fin N ↦ q.2 i)
  have hres : Measurable restrictTail :=
    measurable_fst.prodMk ((measurable_prefix N).comp measurable_snd)
  rw [splitPref_eq_restrict_map]
  change Measure.map restrictTail
    (Measure.map (fun q : ℕ → S × ℝ ↦ (q 0, fun n ↦ q (n + 1))) (targetPairMeasure α x)) = _
  rw [map_split_target α x]
  have hmap := Measure.map_prod_map ((Measure.dirac x).prod (expMeasure 1))
    ((α.jumpKernel x).bind (fun z ↦ targetPairMeasure α z)) measurable_id (measurable_prefix N)
  rw [Measure.map_id] at hmap
  have hres_eq : restrictTail = Prod.map id (fun p : ℕ → S × ℝ ↦ fun i : Fin N ↦ p i) := rfl
  rw [hres_eq]
  exact hmap.symm

private theorem pathKernel_dirac_of_dirac {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {x : S} (hκ : κ x = Measure.dirac x) :
    κ.pathKernel x = Measure.dirac (fun _ : ℕ ↦ x) := by
  let P : Measure Unit := Measure.dirac ()
  have hpow : ∀ n : ℕ, (κ ^ n) x = Measure.dirac x := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact Kernel.id_apply x
    | succ n ih =>
      rw [show n + 1 = 1 + n by omega, Kernel.pow_add, pow_one]
      rw [Kernel.comp_apply, ih, Measure.dirac_bind (Kernel.measurable _), hκ]
  have hX : HasTransitionKernels (fun (_ : ℕ) (_ : Unit) ↦ x) (⊥ : Filtration ℕ inferInstance)
      (fun s t ↦ κ ^ (t - s)) P := by
    refine (Kallenberg.Internal.Markov.hasTransitionKernels_pow_iff κ).2 ⟨fun n ↦ measurable_const, fun n B hB ↦ ?_⟩
    have hc : (((fun _ : Unit ↦ x) ⁻¹' B).indicator fun _ ↦ (1 : ℝ)) =
        fun _ ↦ (κ x).real B := by
      ext u
      by_cases hx : x ∈ B <;> simp [hx, hκ, measureReal_def, Measure.dirac_apply' _ hB]
    rw [hc, condExp_const ((⊥ : Filtration ℕ _).le n)]
  have hpath := Kallenberg.Internal.Markov.map_path_eq_bind_pathKernel (κ := κ) hX
  have h0 : P.map (fun _ : Unit ↦ x) = Measure.dirac x := by
    dsimp [P]
    exact Measure.map_dirac' (f := fun _ : Unit ↦ x) measurable_const ()
  have hP : P.map (fun _ : Unit ↦ (fun _ : ℕ ↦ x)) = Measure.dirac (fun _ : ℕ ↦ x) := by
    dsimp [P]
    exact Measure.map_dirac' (f := fun _ : Unit ↦ fun _ : ℕ ↦ x) measurable_const ()
  rw [hP, h0, Measure.dirac_bind (Kernel.measurable _)] at hpath
  exact hpath.symm

private theorem map_ignore_fst_const {S α : Type*} [MeasurableSpace S] [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {x : S} :
    (μ.prod Pexp).map (fun q : α × (ℕ → ℝ) ↦ fun n ↦ (x, q.2 n)) =
      Pexp.map (fun g : ℕ → ℝ ↦ fun n ↦ (x, g n)) := by
  have _ : IsProbabilityMeasure Pexp := isProbabilityMeasure_Pexp
  let hfun : (ℕ → ℝ) → (ℕ → S × ℝ) := fun g n ↦ (x, g n)
  have hfun_meas : Measurable hfun :=
    measurable_pi_iff.2 fun n ↦ measurable_const.prodMk (measurable_pi_apply n)
  have hfun_eq : (fun q : α × (ℕ → ℝ) ↦ fun n ↦ (x, q.2 n)) = hfun ∘ Prod.snd := by
    funext q
    rfl
  rw [hfun_eq, ← Measure.map_map hfun_meas measurable_snd, measurePreserving_snd.map_eq]

private theorem oursPairMeasure_absorbing {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hα : HasRateKernel μ α) (hQ : IsPureJumpFamily μ Q) {x : S}
    (habs : IsAbsorbing (Q x) x) :
    oursPairMeasure α Q x = Pexp.map (fun g : ℕ → ℝ ↦ fun n ↦ (x, g n)) := by
  have _ : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have _ : IsProbabilityMeasure Pexp := isProbabilityMeasure_Pexp
  have hrate0 : rate α x = 0 :=
    (HasRateKernel_jumpKernel_spec hα hQ x).2.2.1.mp habs
  have hfst : ∀ᵐ p ∂((Q x).prod Pexp), ∀ t : ℝ≥0, p.1.1 t = x :=
    ae_fst_of_prod habs
  have hae : pairPath α =ᵐ[(Q x).prod Pexp]
      (fun p : PureJumpPath S × (ℕ → ℝ) ↦ fun n ↦ (x, p.2 n)) := by
    filter_upwards [hfst] with p hp
    have hcan : ∀ n, canY p.1 n = x := by
      intro n
      induction n with
      | zero => simpa [canY] using hp 0
      | succ n ih =>
        by_cases htop : jumpTime p.1.1 (n + 1) = ⊤
        · simp [canY, htop, ih]
        · simp [canY, htop]
          exact hp _
    funext n
    apply Prod.ext
    · exact hcan n
    · simp [pairPath, canGamma, hcan n, hrate0]
  rw [oursPairMeasure, Measure.map_congr hae]
  exact map_ignore_fst_const

private theorem targetPairMeasure_absorbing {S : Type*} [MeasurableSpace S]
    [MeasurableEq S] {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}
    {Q : Kernel S (PureJumpPath S)} (hα : HasRateKernel μ α) (hQ : IsPureJumpFamily μ Q)
    {x : S} (habs : IsAbsorbing (Q x) x) :
    targetPairMeasure α x = Pexp.map (fun g : ℕ → ℝ ↦ fun n ↦ (x, g n)) := by
  have _ : IsProbabilityMeasure Pexp := isProbabilityMeasure_Pexp
  have hκ : α.jumpKernel x = Measure.dirac x :=
    (HasRateKernel_jumpKernel_spec hα hQ x).2.2.2.1 habs
  have hpath : (α.jumpKernel).pathKernel x = Measure.dirac (fun _ : ℕ ↦ x) :=
    pathKernel_dirac_of_dirac (α.jumpKernel) hκ
  rw [targetPairMeasure, hpath]
  have hdirac : ∀ᵐ w ∂(Measure.dirac (fun _ : ℕ ↦ x)), w = fun _ : ℕ ↦ x := by
    have hset : MeasurableSet {w : ℕ → S | w = fun _ : ℕ ↦ x} := by
      rw [show {w : ℕ → S | w = fun _ : ℕ ↦ x} =
        ⋂ n : ℕ, (fun w : ℕ → S ↦ w n) ⁻¹' {x} by
        ext w
        simp [funext_iff]]
      exact MeasurableSet.iInter fun n ↦ (measurable_pi_apply n) (measurableSet_singleton x)
    exact (ae_dirac_iff hset).2 rfl
  have hae : pairRaw =ᵐ[((Measure.dirac (fun _ : ℕ ↦ x) : Measure (ℕ → S)).prod Pexp)]
      (fun q : (ℕ → S) × (ℕ → ℝ) ↦ fun n ↦ (x, q.2 n)) := by
    filter_upwards [ae_fst_of_prod hdirac] with q hq
    funext n
    simp [pairRaw, hq]
  rw [Measure.map_congr hae]
  exact map_ignore_fst_const

private theorem pref_eq_all {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hα : HasRateKernel μ α) (hQ : IsPureJumpFamily μ Q) :
    ∀ (N : ℕ) (x : S), pref N (oursPairMeasure α Q x) = pref N (targetPairMeasure α x) := by
  intro N
  induction N with
  | zero =>
    intro x
    have _ : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
    have _ : IsProbabilityMeasure (oursPairMeasure α Q x) :=
      isProbabilityMeasure_oursPairMeasure α Q x
    have _ : IsProbabilityMeasure (targetPairMeasure α x) :=
      isProbabilityMeasure_targetPairMeasure α x
    exact pref_zero_eq_of_prob
  | succ N ih =>
    intro x
    by_cases hx : IsAbsorbing (Q x) x
    · rw [oursPairMeasure_absorbing hα hQ hx, targetPairMeasure_absorbing hα hQ hx]
    · apply pref_succ_eq_of_splitPref_eq
      have _ : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
      have hinner : pref N ((α.jumpKernel x).bind (fun z ↦ oursPairMeasure α Q z)) =
          pref N ((α.jumpKernel x).bind (fun z ↦ targetPairMeasure α z)) := by
        rw [pref_bind x (meas_oursPairMeasure α Q) N,
          pref_bind x (meas_targetPairMeasure α) N]
        congr 1
        funext z
        exact ih z
      rw [splitPref_ours hα hQ hx N, splitPref_target α x N, hinner]

private theorem measure_eq_of_pref_eq {A : Type*} [MeasurableSpace A]
    {ν₁ ν₂ : Measure (ℕ → A)} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h : ∀ N : ℕ, pref N ν₁ = pref N ν₂) : ν₁ = ν₂ := by
  have hfin : ∀ J : Finset ℕ, IsFiniteMeasure (ν₂.map J.restrict) := fun J => ⟨by
    rw [Measure.map_apply (Finset.measurable_restrict J) MeasurableSet.univ]
    exact measure_lt_top ν₂ _⟩
  refine IsProjectiveLimit.unique (P := fun J : Finset ℕ ↦ ν₂.map J.restrict) ?_ (fun J ↦ rfl)
  intro J
  let M : ℕ := J.sup id + 1
  have hle : ∀ j : ℕ, j ∈ J → j < M := by
    intro j hj
    have h1 : j ≤ J.sup id := by simpa using Finset.le_sup (f := id) hj
    dsimp [M]
    omega
  let φ : J → Fin M := fun j ↦ ⟨j.1, hle j.1 j.2⟩
  let ψ : (Fin M → A) → (J → A) := fun f j ↦ f (φ j)
  have hψ : Measurable ψ := measurable_pi_iff.2 fun j ↦ measurable_pi_apply (φ j)
  have hJ : J.restrict = ψ ∘ (fun p : ℕ → A ↦ fun i : Fin M ↦ p i) := by
    funext p j
    rfl
  have hmap : ∀ ν : Measure (ℕ → A),
      ν.map J.restrict = (pref M ν).map ψ := by
    intro ν
    rw [hJ, ← Measure.map_map hψ (measurable_prefix M)]
    rfl
  rw [hmap ν₁]
  change Measure.map ψ (pref M ν₁) = Measure.map J.restrict ν₂
  rw [hmap ν₂, h M]

private theorem oursPairMeasure_eq_targetPairMeasure {S : Type*} [MeasurableSpace S]
    [MeasurableEq S] {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}
    {Q : Kernel S (PureJumpPath S)} (hα : HasRateKernel μ α) (hQ : IsPureJumpFamily μ Q)
    (x : S) : oursPairMeasure α Q x = targetPairMeasure α x := by
  have _ : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have _ : IsProbabilityMeasure (oursPairMeasure α Q x) := isProbabilityMeasure_oursPairMeasure α Q x
  have _ : IsProbabilityMeasure (targetPairMeasure α x) := isProbabilityMeasure_targetPairMeasure α x
  apply measure_eq_of_pref_eq
  intro N
  exact pref_eq_all hα hQ N x

private theorem isChainWithClocks_of_pair_law {S Ω' : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {α : Kernel S S}
    {Y : ℕ → Ω' → S} {γ : ℕ → Ω' → ℝ}
    (hYmeas : ∀ n, Measurable (Y n)) (hγmeas : ∀ n, Measurable (γ n))
    (hlaw : P'.map (fun ω ↦ (fun n ↦ Y n ω, fun n ↦ γ n ω)) =
      chainClockLaw α (P'.map (Y 0))) :
    IsChainWithClocks α.jumpKernel Y γ P' := by
  let κ : Kernel S S := α.jumpKernel
  have _ : IsProbabilityMeasure Pexp := isProbabilityMeasure_Pexp
  have hYseq : Measurable fun ω n ↦ Y n ω := measurable_pi_iff.2 hYmeas
  have hγseq : Measurable fun ω n ↦ γ n ω := measurable_pi_iff.2 hγmeas
  have hYlaw : P'.map (fun ω n ↦ Y n ω) = (P'.map (Y 0)).bind κ.pathKernel := by
    have h := congrArg (fun μ : Measure ((ℕ → S) × (ℕ → ℝ)) ↦ μ.map Prod.fst) hlaw
    rw [chainClockLaw] at h
    have hL : (P'.map (fun ω ↦ (fun n ↦ Y n ω, fun n ↦ γ n ω))).map Prod.fst =
        P'.map (fun ω n ↦ Y n ω) := by
      rw [Measure.map_map measurable_fst (hYseq.prodMk hγseq)]
      rfl
    rw [hL, Measure.map_fst_prod] at h
    have h1 : (Measure.infinitePi fun _ : ℕ ↦ (expMeasure (1 : ℝ) : Measure ℝ)) Set.univ = 1 :=
      measure_univ
    rw [h1, one_smul] at h
    exact h
  have hγseqLaw : P'.map (fun ω n ↦ γ n ω) = Pexp := by
    have h := congrArg (fun μ : Measure ((ℕ → S) × (ℕ → ℝ)) ↦ μ.map Prod.snd) hlaw
    rw [chainClockLaw] at h
    have hL : (P'.map (fun ω ↦ (fun n ↦ Y n ω, fun n ↦ γ n ω))).map Prod.snd =
        P'.map (fun ω n ↦ γ n ω) := by
      rw [Measure.map_map measurable_snd (hYseq.prodMk hγseq)]
      rfl
    rw [hL, Measure.map_snd_prod] at h
    have h1 : ((P'.map (Y 0)).bind (α.jumpKernel).pathKernel) Set.univ = 1 := by
      rw [Measure.bind_apply MeasurableSet.univ (α.jumpKernel).pathKernel.aemeasurable]
      simp
    rw [h1, one_smul] at h
    simpa [Pexp] using h
  have hchain : HasTransitionKernels Y (Filtration.induced Y hYmeas)
      (fun s t ↦ κ ^ (t - s)) P' := by
    have hpath : IsPathLaw (fun s t ↦ κ ^ (t - s)) (P'.map (Y 0))
        (P'.map (fun ω n ↦ Y n ω)) :=
      (Kallenberg.Internal.Markov.isPathLaw_iff_eq_bind_pathKernel κ _ _).2 hYlaw
    exact Kallenberg.Internal.Markov.hasTransitionKernels_induced_of_map hYmeas hpath.hasTransitionKernels
  have hcl : ∀ n, HasLaw (γ n) (expMeasure 1) P' := by
    intro n
    refine ⟨(hγmeas n).aemeasurable, ?_⟩
    calc
      P'.map (fun ω ↦ γ n ω)
          = P'.map ((fun g : ℕ → ℝ ↦ g n) ∘ fun ω k ↦ γ k ω) := rfl
      _ = (P'.map (fun ω k ↦ γ k ω)).map (fun g : ℕ → ℝ ↦ g n) := by
            rw [Measure.map_map (measurable_pi_apply n) hγseq]
      _ = Pexp.map (fun g : ℕ → ℝ ↦ g n) := by rw [hγseqLaw]
      _ = expMeasure 1 := by
            simpa [Pexp] using Measure.infinitePi_map_eval
              (μ := fun _ : ℕ ↦ (expMeasure (1 : ℝ) : Measure ℝ)) n
  have hclock_iIndep : iIndepFun γ P' := by
    have hm : P'.map (fun ω n ↦ γ n ω) =
        Measure.infinitePi (fun n ↦ P'.map (γ n)) := by
      rw [hγseqLaw]
      unfold Pexp
      congr 1
      funext n
      exact (hcl n).map_eq.symm
    exact (iIndepFun_iff_map_fun_eq_infinitePi_map hγmeas).2 hm
  have hindep : IndepFun (fun ω n ↦ γ n ω) (fun ω n ↦ Y n ω) P' := by
    have hprod : P'.map (fun ω ↦ (fun n ↦ Y n ω, fun n ↦ γ n ω)) =
        (P'.map (fun ω n ↦ Y n ω)).prod (P'.map (fun ω n ↦ γ n ω)) := by
      rw [hlaw, chainClockLaw, hYlaw, hγseqLaw]
      simp [κ, Pexp]
    have hYγ : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ γ n ω) P' :=
      (indepFun_iff_map_prod_eq_prod_map_map hYseq.aemeasurable hγseq.aemeasurable).2 hprod
    exact hYγ.symm
  exact ⟨hYmeas, hγmeas, hchain, hcl, hclock_iIndep, hindep⟩

private def GoodJump {S : Type*} [MeasurableSpace S] (α : Kernel S S) (n : ℕ)
    (y : PureJumpPath S) : Prop :=
  (jumpTime y.1 n = ⊤ ∨ rate α (canY y n) = 0 ∨ jumpTime y.1 (n + 1) ≠ ⊤) ∧
    (jumpTime y.1 n = ⊤ ∨ rate α (canY y n) ≠ 0 ∨ jumpTime y.1 (n + 1) = ⊤)

private theorem measurableSet_goodJump {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    (α : Kernel S S) (n : ℕ) : MeasurableSet {y : PureJumpPath S | GoodJump α n y} := by
  have htop : MeasurableSet {y : PureJumpPath S | jumpTime y.1 n = ⊤} :=
    (measurable_jumpTime (S := S) n) (measurableSet_singleton ⊤)
  have hzero : MeasurableSet {y : PureJumpPath S | rate α (canY y n) = 0} :=
    ((α.measurable_coe MeasurableSet.univ).comp (measurable_canY (S := S) n))
      (measurableSet_singleton 0)
  have hnext_top : MeasurableSet {y : PureJumpPath S | jumpTime y.1 (n + 1) = ⊤} :=
    (measurable_jumpTime (S := S) (n + 1)) (measurableSet_singleton ⊤)
  have hset := (htop.union (hzero.union hnext_top.compl)).inter
    (htop.union (hzero.compl.union hnext_top))
  convert hset using 1
  ext y
  simp [GoodJump, and_or_left]

private theorem ae_bind_of_forall_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → Measure β} (hf : AEMeasurable f μ)
    {p : β → Prop} (hp : MeasurableSet {b | p b}) (h : ∀ a, ∀ᵐ b ∂(f a), p b) :
    ∀ᵐ b ∂(μ.bind f), p b := by
  rw [ae_iff]
  change (μ.bind f) {b | p b}ᶜ = 0
  rw [Measure.bind_apply hp.compl hf]
  have hzero : ∀ a, f a {b | p b}ᶜ = 0 := fun a => by
    have := h a
    rw [ae_iff] at this
    simpa only [Set.compl_ofPred] using this
  simp [hzero]

private theorem goodJump_Q {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hα : HasRateKernel μ α) (hQ : IsPureJumpFamily μ Q) :
    ∀ (n : ℕ) (x : S), ∀ᵐ y ∂(Q x), GoodJump α n y := by
  have h0ae : ∀ x : S, ∀ᵐ y ∂(Q x), y.1 0 = x := by
    intro x
    have hzero : (Q x) {y : PureJumpPath S | y.1 0 ≠ x} = 0 := by
      have h := congrArg (fun ν : Measure S ↦ ν ({x}ᶜ))
        (map_apply_zero_of_isPureJumpFamily hQ x)
      rw [Measure.map_apply (measurable_pureJumpPath_apply (S := S) 0)
        (measurableSet_singleton x).compl] at h
      have hdirac : (Measure.dirac x : Measure S) ({x}ᶜ) = 0 := by simp
      rw [hdirac] at h
      have hset : (fun y : PureJumpPath S ↦ y.1 0) ⁻¹' ({x}ᶜ) = {y | y.1 0 ≠ x} := by
        ext y; simp
      rwa [hset] at h
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with y hy
    exact not_not.1 hy
  intro n
  induction n with
  | zero =>
    intro x
    by_cases hx : IsAbsorbing (Q x) x
    · have hrate : rate α x = 0 := (HasRateKernel_jumpKernel_spec hα hQ x).2.2.1.mp hx
      have hτ : ∀ᵐ y ∂(Q x), jumpTime y.1 1 = ⊤ := (isAbsorbing_iff_jumpTime hQ x).1 hx
      filter_upwards [hτ, h0ae x] with y hy hy0
      have hcan0 : canY y 0 = x := hy0
      refine ⟨Or.inr (Or.inl ?_), Or.inr (Or.inr hy)⟩
      simp [hcan0, hrate]
    · have hrate : rate α x ≠ 0 := by
        have hiff := (HasRateKernel_jumpKernel_spec hα hQ x).2.2.1
        exact fun h ↦ hx (hiff.2 h)
      have hτ : ∀ᵐ y ∂(Q x), jumpTime y.1 1 ≠ ⊤ := (hasLaw_jumpTime_one hQ hx).2.2.1
      filter_upwards [hτ, h0ae x] with y hy hy0
      have hcan0 : canY y 0 = x := hy0
      refine ⟨Or.inr (Or.inr hy), Or.inr (Or.inl ?_)⟩
      simp [hcan0, hrate]
  | succ n ih =>
    intro x
    by_cases hx : IsAbsorbing (Q x) x
    · have hτ1 : ∀ᵐ y ∂(Q x), jumpTime y.1 1 = ⊤ := (isAbsorbing_iff_jumpTime hQ x).1 hx
      filter_upwards [hτ1] with y hy
      have htop : jumpTime y.1 (n + 1) = ⊤ := by
        have hle : jumpTime y.1 1 ≤ jumpTime y.1 (n + 1) := jumpTime_mono y.1 (by omega)
        rw [hy] at hle
        exact top_le_iff.1 hle
      exact ⟨Or.inl htop, Or.inl htop⟩
    · have hτ1 : ∀ᵐ y ∂(Q x), jumpTime y.1 1 ≠ ⊤ := (hasLaw_jumpTime_one hQ hx).2.2.1
      have htail_law : ∀ᵐ y' ∂((α.jumpKernel x).bind Q), GoodJump α n y' := by
        refine ae_bind_of_forall_ae (μ := α.jumpKernel x) (f := Q) Q.aemeasurable
          (measurableSet_goodJump α n) (fun z ↦ ih z)
      have htail_pull : ∀ᵐ y ∂(Q x), GoodJump α n (tailYFun y) := by
        have hmap : (Q x).map (tailYFun (S := S)) = (α.jumpKernel x).bind Q := by
          have hfun : tailYFun (S := S) = fun y : PureJumpPath S ↦
              shiftPure ((jumpTime y.1 1).untopD 0) y := by
            funext y
            rfl
          rw [hfun]
          exact map_shiftPure_of_rateKernel hα hQ hx
        have h' : ∀ᵐ y' ∂((Q x).map (tailYFun (S := S))), GoodJump α n y' := by
          rwa [hmap]
        exact ae_of_ae_map (measurable_tailYFun (S := S)).aemeasurable h'
      filter_upwards [hτ1, htail_pull] with y hτ1y htail
      obtain ⟨s, hs'⟩ := WithTop.ne_top_iff_exists.1 hτ1y
      have hs : jumpTime y.1 1 = ((tauFun y : ℝ≥0) : WithTop ℝ≥0) := by
        rw [← hs']
        change (s : WithTop ℝ≥0) =
          (((jumpTime y.1 1).untopD 0 : ℝ≥0) : WithTop ℝ≥0)
        rw [← hs', WithTop.untopD_coe]
      have htop1 : jumpTime (tailYFun y).1 n = ⊤ ↔ jumpTime y.1 (n + 1) = ⊤ :=
        jumpTime_shiftPure_eq_top_iff hs n
      have htop2 : jumpTime (tailYFun y).1 (n + 1) = ⊤ ↔
          jumpTime y.1 (n + 1 + 1) = ⊤ :=
        jumpTime_shiftPure_eq_top_iff hs (n + 1)
      have hcan : canY (tailYFun y) n = canY y (n + 1) :=
        (canY_succ_eq_shiftPure hs n).symm
      rcases htail with ⟨hA, hB⟩
      constructor
      · rcases hA with h | h | h
        · exact Or.inl (htop1.mp h)
        · exact Or.inr (Or.inl (by rwa [hcan] at h))
        · exact Or.inr (Or.inr (by rwa [ne_eq, htop2] at h))
      · rcases hB with h | h | h
        · exact Or.inl (htop1.mp h)
        · exact Or.inr (Or.inl (by rwa [hcan] at h))
        · exact Or.inr (Or.inr (by rwa [htop2] at h))

private theorem jumpTime_eq_of_goodJump {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}
    (hα : HasRateKernel μ α) {y : PureJumpPath S} {g : ℕ → ℝ}
    (hgood : ∀ n, GoodJump α n y) (hpos : ∀ n, 0 < g n) (n : ℕ) :
    timeToENNReal (jumpTime y.1 n) = holdingSum α (canY y) (canGamma α y g) n := by
  have hfinRate : ∀ z : S, rate α z ≠ ⊤ := fun z ↦ (HasRateKernel_properties hα).1 z |>.ne
  have hnext : ∀ n : ℕ, jumpTime y.1 n ≠ ⊤ → rate α (canY y n) ≠ 0 →
      jumpTime y.1 (n + 1) ≠ ⊤ := by
    intro m hm hr
    rcases (hgood m).1 with h | h | h
    · exact absurd h hm
    · exact absurd h hr
    · exact h
  have habs : ∀ n : ℕ, jumpTime y.1 n ≠ ⊤ → rate α (canY y n) = 0 →
      jumpTime y.1 (n + 1) = ⊤ := by
    intro m hm hr
    rcases (hgood m).2 with h | h | h
    · exact absurd h hm
    · exact absurd hr h
    · exact h
  exact jumpTime_eq_of_good α hfinRate hnext habs hpos n

private noncomputable def pairInv {S : Type*} [MeasurableSpace S]
    (p : ℕ → S × ℝ) : (ℕ → S) × (ℕ → ℝ) :=
  (fun n ↦ (p n).1, fun n ↦ (p n).2)

private theorem measurable_pairInv {S : Type*} [MeasurableSpace S] :
    Measurable (pairInv (S := S)) :=
  (measurable_pi_iff.2 fun n ↦ measurable_fst.comp (measurable_pi_apply n)).prodMk
    (measurable_pi_iff.2 fun n ↦ measurable_snd.comp (measurable_pi_apply n))

private theorem map_pairRaw_pairInv {S : Type*} [MeasurableSpace S]
    (ν : Measure ((ℕ → S) × (ℕ → ℝ))) :
    (ν.map pairRaw).map pairInv = ν := by
  rw [Measure.map_map measurable_pairInv measurable_pairRaw]
  have hcomp : (pairInv (S := S)) ∘ (pairRaw (S := S)) = id := by
    funext q
    rfl
  rw [hcomp, Measure.map_id]

private theorem nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra h
  have _ : IsEmpty Ω := not_nonempty_iff.mp h
  have h0 : (Set.univ : Set Ω) = ∅ := by
    ext x
    exact (IsEmpty.false x).elim
  have h1 := measure_univ (μ := P)
  rw [h0, measure_empty] at h1
  exact zero_ne_one h1

private theorem eq_chain_of_pureJump {S : Type*} {y : PureJumpPath S} {n : ℕ} {t : ℝ≥0}
    (h1 : jumpTime y.1 n ≤ (t : WithTop ℝ≥0)) (h2 : (t : WithTop ℝ≥0) < jumpTime y.1 (n + 1)) :
    y.1 t = canY y n := by
  have hne : jumpTime y.1 n ≠ ⊤ := by
    intro htop
    rw [htop] at h1
    exact (WithTop.not_top_le_coe t) h1
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hne
  have hs' : jumpTime y.1 n = (s : WithTop ℝ≥0) := hs.symm
  have hts : s ≤ t := by
    exact WithTop.coe_le_coe.1 (hs' ▸ h1)
  rw [canY_eq_apply_jumpTime hne, hs', WithTop.untopD_coe]
  exact eq_of_jumpTime_eq_coe hs' hts h2

private theorem ae_pos_expMeasure_one : ∀ᵐ x ∂(expMeasure (1 : ℝ)), 0 < x := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ (0 : ℝ) < x} = Set.Iic 0 := by
    ext x
    simp [not_lt]
  rw [hset, ← ofReal_cdf (expMeasure (1 : ℝ)) 0, cdf_expMeasure_eq one_pos 0]
  simp

private theorem ae_pos_Pexp_eval (n : ℕ) : ∀ᵐ g ∂Pexp, 0 < g n := by
  have hmap : Pexp.map (fun g : ℕ → ℝ ↦ g n) = expMeasure 1 := by
    simpa [Pexp] using Measure.infinitePi_map_eval
      (μ := fun _ : ℕ ↦ (expMeasure (1 : ℝ) : Measure ℝ)) n
  have h' : ∀ᵐ x ∂(Pexp.map (fun g : ℕ → ℝ ↦ g n)), 0 < x := by
    rw [hmap]
    exact ae_pos_expMeasure_one
  exact ae_of_ae_map (measurable_pi_apply n).aemeasurable h'

private theorem map_Z_eq_bind {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : ℝ≥0 → Kernel S S}
    {Q : Kernel S (PureJumpPath S)} {X : ℝ≥0 → Ω → S} {𝓕 : Filtration ℝ≥0 inferInstance}
    (hQ : IsPureJumpFamily μ Q) (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    {Z : Ω → PureJumpPath S} (hZ : Measurable Z)
    (hZX : ∀ᵐ ω ∂P, (Z ω).1 = fun t ↦ X t ω) :
    P.map Z = (P.map (X 0)).bind Q := by
  have hXmeas (t : ℝ≥0) : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  have h1 : (P.map Z).map Subtype.val = P.map (fun ω t ↦ X t ω) := by
    rw [Measure.map_map measurable_subtype_coe hZ]
    exact Measure.map_congr hZX
  have h2 : (((P.map (X 0)).bind Q).map Subtype.val) = P.map (fun ω t ↦ X t ω) :=
    (map_path_eq_bind hQ hX).symm
  exact map_subtype_val_injective (h1.trans h2.symm)

private theorem ae_snd_of_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {p : β → Prop}
    (h : ∀ᵐ b ∂ν, p b) : ∀ᵐ z ∂(μ.prod ν), p z.2 := by
  have hmap : (μ.prod ν).map Prod.snd = ν := measurePreserving_snd.map_eq
  rw [← hmap] at h
  exact ae_of_ae_map measurable_snd.aemeasurable h

/-- [kallenberg2021], Theorem 13.3 (existence): on an extension of the probability space, a pure
jump Markov process with rate kernel `α` is the path of an embedded chain with independent
exponential clocks. -/
theorem exists_isEmbeddedChain {Ω : Type u} {S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [MeasurableEq S] {X : ℝ≥0 → Ω → S}
    {𝓕 : Filtration ℝ≥0 m} {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}
    (hα : HasRateKernel μ α)
    (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → S)
      (γ : ℕ → Ω' → ℝ), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        IsEmbeddedChain (fun t ↦ X t ∘ π) α Y γ P' := by
  obtain ⟨Q, hQ, hαeq⟩ := hα
  have hα : HasRateKernel μ α := ⟨Q, hQ, hαeq⟩
  have _ : Nonempty (ℝ≥0 → Kernel S S) := ⟨μ⟩
  have _ : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have _ : IsProbabilityMeasure Pexp := isProbabilityMeasure_Pexp
  have hXmeas (t : ℝ≥0) : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  have hΩne : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  obtain ⟨ω0⟩ := hΩne
  have _ : Nonempty S := ⟨X 0 ω0⟩
  obtain ⟨Z, hZ, hZX⟩ := exists_measurable_pureJumpPath hXmeas hj
  let Ω' : Type u := Ω × (ℕ → ℝ)
  let π : Ω' → Ω := Prod.fst
  let P' : Measure Ω' := P.prod Pexp
  let pairFun : Ω' → (ℕ → S × ℝ) := fun ω' ↦ pairPath α (Z ω'.1, ω'.2)
  let Y : ℕ → Ω' → S := fun n ω' ↦ canY (Z ω'.1) n
  let γ : ℕ → Ω' → ℝ := fun n ω' ↦ canGamma α (Z ω'.1) ω'.2 n
  have hP'prob : IsProbabilityMeasure P' := inferInstance
  have hZpair_meas : Measurable fun ω' : Ω' ↦ (Z ω'.1, ω'.2) :=
    (hZ.comp measurable_fst).prodMk measurable_snd
  have hpairFun_meas : Measurable pairFun := by
    exact ((measurable_pi_iff.2 fun n ↦ measurable_pairPath_coord α n)).comp hZpair_meas
  have hpair_coord (n : ℕ) : Measurable fun ω' : Ω' ↦ pairFun ω' n :=
    (measurable_pi_apply n).comp hpairFun_meas
  have hYmeas : ∀ n, Measurable (Y n) := fun n ↦ measurable_fst.comp (hpair_coord n)
  have hγmeas : ∀ n, Measurable (γ n) := fun n ↦ measurable_snd.comp (hpair_coord n)
  have hZbind : P.map Z = (P.map (X 0)).bind Q := map_Z_eq_bind hQ hX hZ hZX
  have hX0prob : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hXmeas 0).aemeasurable).2 inferInstance
  have hZprod : P'.map (fun ω' : Ω' ↦ (Z ω'.1, ω'.2)) = (P.map Z).prod Pexp := by
    have h := Measure.map_prod_map (μa := P) (μc := Pexp) hZ measurable_id
    rw [Measure.map_id] at h
    have hfun : (fun ω' : Ω' ↦ (Z ω'.1, ω'.2)) = Prod.map Z id := rfl
    rw [hfun]
    exact h.symm
  have hpairFun_eq2 : P'.map pairFun = (P.map (X 0)).bind (fun z ↦ oursPairMeasure α Q z) := by
    have hL : P'.map pairFun =
        (P'.map (fun ω' : Ω' ↦ (Z ω'.1, ω'.2))).map (pairPath α) := by
      rw [Measure.map_map (measurable_pi_iff.2 fun n ↦ measurable_pairPath_coord α n)
        hZpair_meas]
      rfl
    rw [hL, hZprod, hZbind, prod_bind_measure (μ := P.map (X 0)) (κ := Q) (ρ := Pexp)]
    rw [Measure.map_bind (m := P.map (X 0)) (f := fun z : S ↦ (Q z).prod Pexp)
      (g := pairPath α)
      (measurable_prod_const_right (κ := Q) (ρ := Pexp)).aemeasurable
      (measurable_pi_iff.2 fun n ↦ measurable_pairPath_coord α n).aemeasurable]
    rfl
  have hpairFunLaw : P'.map pairFun =
      (P.map (X 0)).bind (fun z ↦ targetPairMeasure α z) := by
    rw [hpairFun_eq2]
    congr 1
    funext z
    exact oursPairMeasure_eq_targetPairMeasure hα hQ z
  have hY0 : P'.map (Y 0) = P.map (X 0) := by
    have hae : (fun ω' : Ω' ↦ Y 0 ω') =ᵐ[P'] fun ω' ↦ X 0 ω'.1 := by
      filter_upwards [ae_fst_of_prod hZX] with ω' hω'
      change (Z ω'.1).1 0 = X 0 ω'.1
      exact congrFun hω' 0
    rw [Measure.map_congr hae]
    have hcomp : (fun ω' : Ω' ↦ X 0 ω'.1) = (X 0) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (hXmeas 0) measurable_fst,
      (measurePreserving_fst (μ := P) (ν := Pexp)).map_eq]
  have htargetInv : ∀ z : S, (targetPairMeasure α z).map pairInv =
      ((α.jumpKernel).pathKernel z).prod Pexp := by
    intro z
    rw [targetPairMeasure, map_pairRaw_pairInv]
  have hpair_law : P'.map (fun ω' : Ω' ↦ (fun n ↦ Y n ω', fun n ↦ γ n ω')) =
      chainClockLaw α (P'.map (Y 0)) := by
    have hcomp : (fun ω' : Ω' ↦ (fun n ↦ Y n ω', fun n ↦ γ n ω')) = pairInv ∘ pairFun := by
      funext ω'
      rfl
    rw [hcomp, ← Measure.map_map measurable_pairInv hpairFun_meas, hpairFunLaw,
      Measure.map_bind (m := P.map (X 0)) (f := fun z ↦ targetPairMeasure α z)
        (g := pairInv) (meas_targetPairMeasure α).aemeasurable measurable_pairInv.aemeasurable]
    have hfun : (fun z ↦ (targetPairMeasure α z).map pairInv) =
        fun z ↦ ((α.jumpKernel).pathKernel z).prod Pexp := by
      funext z
      exact htargetInv z
    rw [hfun, chainClockLaw, hY0]
    exact (prod_bind_measure (μ := P.map (X 0)) (κ := (α.jumpKernel).pathKernel)
      (ρ := Pexp)).symm
  have hchainClocks : IsChainWithClocks α.jumpKernel Y γ P' :=
    isChainWithClocks_of_pair_law hYmeas hγmeas hpair_law
  have heq_chain : ∀ᵐ ω' ∂P', ∀ (n : ℕ) (t : ℝ≥0),
      jumpTime (fun s ↦ X s (π ω')) n ≤ (t : WithTop ℝ≥0) →
      (t : WithTop ℝ≥0) < jumpTime (fun s ↦ X s (π ω')) (n + 1) →
      X t (π ω') = Y n ω' := by
    filter_upwards [ae_fst_of_prod hZX] with ω' hω' n t h1 h2
    have hfun : (fun s : ℝ≥0 ↦ X s (π ω')) = (Z ω'.1).1 := by
      funext s
      exact (congrFun hω' s).symm
    have h1' : jumpTime (Z ω'.1).1 n ≤ (t : WithTop ℝ≥0) := by
      rwa [hfun] at h1
    have h2' : (t : WithTop ℝ≥0) < jumpTime (Z ω'.1).1 (n + 1) := by
      rwa [hfun] at h2
    have hgoal : (Z ω'.1).1 t = canY (Z ω'.1) n := eq_chain_of_pureJump h1' h2'
    rw [show X t (π ω') = (Z ω'.1).1 t from (congrFun hω' t).symm]
    exact hgoal
  have hgoodZ : ∀ n, ∀ᵐ y ∂(P.map Z), GoodJump α n y := by
    intro n
    rw [hZbind]
    exact ae_bind_of_forall_ae (μ := P.map (X 0)) (f := Q) Q.aemeasurable
      (measurableSet_goodJump α n) (fun z ↦ goodJump_Q hα hQ n z)
  have hZfst : P'.map (fun ω' : Ω' ↦ Z ω'.1) = P.map Z := by
    have hcomp : (fun ω' : Ω' ↦ Z ω'.1) = Z ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map hZ measurable_fst,
      (measurePreserving_fst (μ := P) (ν := Pexp)).map_eq]
  have hgoodP' : ∀ᵐ ω' ∂P', ∀ n, GoodJump α n (Z ω'.1) := by
    rw [ae_all_iff]
    intro n
    have h' : ∀ᵐ y ∂(P'.map (fun ω' : Ω' ↦ Z ω'.1)), GoodJump α n y := by
      rw [hZfst]
      exact hgoodZ n
    exact ae_of_ae_map (hZ.comp measurable_fst).aemeasurable h'
  have hposP' : ∀ᵐ ω' ∂P', ∀ n, 0 < ω'.2 n := by
    rw [ae_all_iff]
    exact fun n ↦ ae_snd_of_prod (ae_pos_Pexp_eval n)
  have hjump_eq : ∀ᵐ ω' ∂P', ∀ n,
      timeToENNReal (jumpTime (fun s ↦ X s (π ω')) n) =
        holdingSum α (fun k ↦ Y k ω') (fun k ↦ γ k ω') n := by
    filter_upwards [ae_fst_of_prod hZX, hgoodP', hposP'] with ω' hω' hgood hpos
    intro n
    have heq := jumpTime_eq_of_goodJump hα hgood hpos n
    have hfun : (fun s : ℝ≥0 ↦ X s (π ω')) = (Z ω'.1).1 := by
      funext s
      exact (congrFun hω' s).symm
    rw [hfun]
    simpa [Y, γ] using heq
  refine ⟨Ω', inferInstance, P', π, Y, γ, hP'prob, ?_, ?_, ?_⟩
  · exact measurePreserving_fst (μ := P) (ν := Pexp)
  · intro ω
    exact ⟨(ω, fun _ ↦ 0), rfl⟩
  · exact ⟨hchainClocks, heq_chain, hjump_eq⟩

private theorem timeToENNReal_coe (u : ℝ≥0) :
    timeToENNReal (u : WithTop ℝ≥0) = (u : ℝ≥0∞) := rfl

private theorem timeToENNReal_top : timeToENNReal ⊤ = ∞ := rfl

private theorem timeToENNReal_mono : Monotone (timeToENNReal : WithTop ℝ≥0 → ℝ≥0∞) := by
  intro a b h
  cases a with
  | top =>
    have hb : b = ⊤ := top_le_iff.1 h
    rw [hb, timeToENNReal_top]
  | coe x =>
    cases b with
    | top => simp [timeToENNReal_top]
    | coe y =>
      simp only [timeToENNReal_coe]
      exact ENNReal.coe_le_coe.2 (WithTop.coe_le_coe.1 h)

private theorem lt_timeToENNReal {t : ℝ≥0} {τ : WithTop ℝ≥0}
    (h : (t : WithTop ℝ≥0) < τ) : (t : ℝ≥0∞) < timeToENNReal τ := by
  cases τ with
  | top => simp [timeToENNReal_top]
  | coe u =>
    simp only [timeToENNReal_coe]
    exact ENNReal.coe_lt_coe.2 (WithTop.coe_lt_coe.1 h)

private theorem clockPath_eq_of_embedded {S : Type*} [MeasurableSpace S] (α : Kernel S S)
    {x : ℝ≥0 → S} (hx : IsPureJumpPath x) {y : ℕ → S} {g : ℕ → ℝ}
    (hτ : ∀ n, timeToENNReal (jumpTime x n) = holdingSum α y g n)
    (heq : ∀ (n : ℕ) (t : ℝ≥0), jumpTime x n ≤ (t : WithTop ℝ≥0) →
      (t : WithTop ℝ≥0) < jumpTime x (n + 1) → x t = y n) :
    ∀ t : ℝ≥0, x t = clockPath α y g t := by
  intro t
  obtain ⟨n, h1, h2⟩ := (isPureJumpPath_iff_exists_jumpTime).1 hx t
  have hset : {m : ℕ | holdingSum α y g m ≤ (t : ℝ≥0∞)} = {m : ℕ | m ≤ n} := by
    ext m
    simp only [Set.mem_ofPred_eq]
    rw [← hτ m]
    constructor
    · intro hm
      by_contra hmn
      have hnm : n + 1 ≤ m := by omega
      have hle : jumpTime x (n + 1) ≤ jumpTime x m := jumpTime_mono x hnm
      have hlt : (t : WithTop ℝ≥0) < jumpTime x m := lt_of_lt_of_le h2 hle
      have hgt : (t : ℝ≥0∞) < timeToENNReal (jumpTime x m) := lt_timeToENNReal hlt
      exact not_le.2 hgt hm
    · intro hmn
      have hle : jumpTime x m ≤ jumpTime x n := jumpTime_mono x hmn
      have hm_le : jumpTime x m ≤ (t : WithTop ℝ≥0) := hle.trans h1
      have := timeToENNReal_mono hm_le
      have htc : timeToENNReal (t : WithTop ℝ≥0) = (t : ℝ≥0∞) := timeToENNReal_coe t
      rwa [htc] at this
  have hsup : sSup {m : ℕ | m ≤ n} = n := by
    apply le_antisymm
    · refine csSup_le ⟨0, by simp⟩ ?_
      intro m hm
      exact hm
    · exact le_csSup ⟨n, fun m hm ↦ hm⟩ (by simp)
  unfold clockPath
  rw [hset, hsup]
  exact heq n t h1 h2

private theorem holdingSum_mono' {S : Type*} [MeasurableSpace S] (α : Kernel S S)
    (y : ℕ → S) (g : ℕ → ℝ) {k m : ℕ} (hkm : k ≤ m) :
    holdingSum α y g k ≤ holdingSum α y g m := by
  unfold holdingSum
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkm) ?_
  intro i hi hik
  exact zero_le

private theorem measurable_holdingSum {S : Type*} [MeasurableSpace S] (α : Kernel S S) (n : ℕ) :
    Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ holdingSum α p.1 p.2 n := by
  unfold holdingSum
  refine Finset.measurable_sum _ fun k hk ↦ ?_
  have hg : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ ENNReal.ofReal (p.2 k) :=
    ((measurable_pi_apply k).comp measurable_snd).ennreal_ofReal
  have hr : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ α (p.1 k) Set.univ :=
    (α.measurable_coe MeasurableSet.univ).comp ((measurable_pi_apply k).comp measurable_fst)
  exact hg.div hr

/-- The value at time `t` of the path built from a chain and clocks is a measurable function of the
two sequences. -/
theorem measurable_clockPath_coord {S : Type*} [MeasurableSpace S]
    (α : Kernel S S) (t : ℝ≥0) :
    Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ clockPath α p.1 p.2 t := by
  let P : ((ℕ → S) × (ℕ → ℝ)) → ℕ → Prop :=
    fun p n ↦ holdingSum α p.1 p.2 n ≤ (t : ℝ≥0∞)
  have hP (n : ℕ) : MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) | P p n} := by
    change MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) | holdingSum α p.1 p.2 n ≤ (t : ℝ≥0∞)}
    exact (measurable_holdingSum α n) measurableSet_Iic
  have hBdd_meas : MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) | BddAbove {n | P p n}} := by
    have hset : {p : (ℕ → S) × (ℕ → ℝ) | BddAbove {n | P p n}} =
        ⋃ M : ℕ, ⋂ n : ℕ, {p | P p n → n ≤ M} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, bddAbove_def]
    rw [hset]
    refine MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun n ↦ ?_
    by_cases hM : n ≤ M
    · have hsetT : {p : (ℕ → S) × (ℕ → ℝ) | P p n → n ≤ M} = Set.univ := by
        ext p
        simp [hM]
      rw [hsetT]
      exact MeasurableSet.univ
    · have hsetF : {p : (ℕ → S) × (ℕ → ℝ) | P p n → n ≤ M} = {p | ¬ P p n} := by
        ext p
        simp [hM]
      rw [hsetF]
      exact (hP n).compl
  have hfiber (n : ℕ) : MeasurableSet
      {p : (ℕ → S) × (ℕ → ℝ) | sSup {m | P p m} = n} := by
    have hset : {p : (ℕ → S) × (ℕ → ℝ) | sSup {m | P p m} = n} =
        ({p | BddAbove {m | P p m}} ∩ ({p | P p n} \ {p | P p (n + 1)})) ∪
          (if n = 0 then {p | ¬ BddAbove {m | P p m}} else ∅) := by
      ext p
      by_cases hb : BddAbove {m | P p m}
      · have hne : ({m | P p m}).Nonempty := ⟨0, by simp [P, holdingSum]⟩
        have hmem := Nat.sSup_mem hne hb
        have hub : ∀ m ∈ {m | P p m}, m ≤ sSup {m | P p m} := fun m hm ↦ le_csSup hb hm
        have hnot : p ∉ (if n = 0 then {p | ¬ BddAbove {m | P p m}} else ∅) := by
          by_cases hn : n = 0
          · simp [hn, hb]
          · simp [hn]
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, hb,
          true_and, hnot, or_false]
        constructor
        · intro hs
          refine ⟨?_, ?_⟩
          · rw [hs] at hmem
            exact hmem
          · intro hnext
            have hle : n + 1 ≤ sSup {m | P p m} :=
              le_csSup hb (by simpa using hnext)
            rw [hs] at hle
            omega
        · rintro ⟨hn, hnnext⟩
          apply le_antisymm
          · refine csSup_le hne ?_
            intro m hm
            by_contra hmn
            have hnm : n + 1 ≤ m := by omega
            exact hnnext (le_trans (holdingSum_mono' α p.1 p.2 hnm) hm)
          · exact hub n hn
      · have hzero : sSup {m | P p m} = 0 := Nat.sSup_of_not_bddAbove hb
        by_cases hn : n = 0
        · simp [hb, hn]
        · have hn0 : ¬ (0 : ℕ) = n := fun h ↦ hn h.symm
          simp [hb, hn0]
          exact hn
    rw [hset]
    have hcond : MeasurableSet
        (if n = 0 then {p : (ℕ → S) × (ℕ → ℝ) | ¬ BddAbove {m | P p m}} else ∅) := by
      split_ifs with hn
      · exact hBdd_meas.compl
      · exact MeasurableSet.empty
    exact (hBdd_meas.inter ((hP n).diff (hP (n + 1)))).union hcond
  intro B hB
  have hpre : (fun p : (ℕ → S) × (ℕ → ℝ) ↦ clockPath α p.1 p.2 t) ⁻¹' B =
      ⋃ n : ℕ, {p | sSup {m | P p m} = n} ∩ {p | p.1 n ∈ B} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      clockPath]
    constructor
    · intro hp
      exact ⟨sSup {m | holdingSum α p.1 p.2 m ≤ (t : ℝ≥0∞)}, rfl, hp⟩
    · rintro ⟨n, hn, hp⟩
      rw [show sSup {m | holdingSum α p.1 p.2 m ≤ (t : ℝ≥0∞)} = n from hn]
      exact hp
  rw [hpre]
  exact MeasurableSet.iUnion fun n =>
    (hfiber n).inter ((measurable_pi_apply n).comp measurable_fst hB)

private theorem map_chain_clocks_eq' {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : Kernel S S} {Y : ℕ → Ω → S} {γ : ℕ → Ω → ℝ}
    (h : IsChainWithClocks α.jumpKernel Y γ P) :
    P.map (fun ω ↦ (fun n ↦ Y n ω, fun n ↦ γ n ω)) =
      chainClockLaw α (P.map (Y 0)) := by
  have _ : IsProbabilityMeasure Pexp := isProbabilityMeasure_Pexp
  have hYseq : Measurable fun ω n ↦ Y n ω := measurable_pi_iff.2 h.measurable_chain
  have hγseq : Measurable fun ω n ↦ γ n ω := measurable_pi_iff.2 h.measurable_clock
  have hY : P.map (fun ω n ↦ Y n ω) = (P.map (Y 0)).bind α.jumpKernel.pathKernel :=
    Kallenberg.Internal.Markov.map_path_eq_bind_pathKernel (κ := α.jumpKernel) h.chain
  have hγ : P.map (fun ω n ↦ γ n ω) = Pexp := by
    have hm : P.map (fun ω n ↦ γ n ω) =
        Measure.infinitePi (fun n ↦ P.map (γ n)) :=
      (iIndepFun_iff_map_fun_eq_infinitePi_map h.measurable_clock).1 h.iIndepFun_clock
    rw [hm]
    unfold Pexp
    congr 1
    funext n
    exact (h.hasLaw_clock n).map_eq
  have hprod : P.map (fun ω ↦ (fun n ↦ Y n ω, fun n ↦ γ n ω)) =
      (P.map (fun ω n ↦ Y n ω)).prod (P.map (fun ω n ↦ γ n ω)) :=
    h.indepFun.symm.map_prod_eq_prod_map_map hYseq.aemeasurable hγseq.aemeasurable
  rw [hprod, hY, hγ, chainClockLaw]
  rfl

/-- With a rate kernel `α`, the path law `Q x` is the law of the path built from the jump chain and
independent exponential clocks: it is determined by `α`. -/
theorem raw_path_law_determined {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hα : HasRateKernel μ α) (hQ : IsPureJumpFamily μ Q) (x : S) :
    (Q x).map Subtype.val =
      (chainClockLaw α (Measure.dirac x)).map
        (fun p : (ℕ → S) × (ℕ → ℝ) ↦ fun t ↦ clockPath α p.1 p.2 t) := by
  have _ : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  let Pcan : Measure (PureJumpPath S) := Q x
  have hXcan : HasTransitionKernels (fun (t : ℝ≥0) (y : PureJumpPath S) ↦ y.1 t)
      (purePathFiltr S) (fun s t ↦ μ (t - s)) Pcan := hasTransitionKernels_purePath hQ x
  obtain ⟨Ω', m', P', π, Y, γ, hP', hπ, hsurj, hEmb⟩ :=
    exists_isEmbeddedChain (Ω := PureJumpPath S) hα hXcan (ae_of_all _ fun y ↦ y.2)
  have _ : IsProbabilityMeasure P' := hP'
  have hpath_eq : (fun ω' (t : ℝ≥0) ↦ (π ω').1 t) =ᵐ[P']
      (fun ω' (t : ℝ≥0) ↦ clockPath α (fun k ↦ Y k ω') (fun k ↦ γ k ω') t) := by
    filter_upwards [hEmb.eq_chain, hEmb.jumpTime_eq] with ω' heq hjump
    funext t
    exact (clockPath_eq_of_embedded α (π ω').2 hjump heq) t
  have hraw_left : P'.map (fun ω' t ↦ (π ω').1 t) = (Q x).map Subtype.val := by
    have hcomp : (fun ω' : Ω' ↦ fun t : ℝ≥0 ↦ (π ω').1 t) = Subtype.val ∘ π := rfl
    rw [hcomp, ← Measure.map_map measurable_subtype_coe hπ.measurable, hπ.map_eq]
  have hY0 : P'.map (Y 0) = Measure.dirac x := by
    have hae : (fun ω' : Ω' ↦ Y 0 ω') =ᵐ[P'] fun ω' ↦ (π ω').1 0 := by
      filter_upwards [hEmb.eq_chain] with ω' heq
      have h1 : jumpTime (fun s : ℝ≥0 ↦ (π ω').1 s) 0 ≤ (0 : WithTop ℝ≥0) := by simp
      have h2 : (0 : WithTop ℝ≥0) < jumpTime (fun s : ℝ≥0 ↦ (π ω').1 s) (0 + 1) := by
        simpa [jumpTime_one] using lt_nextJump (π ω').2 0
      exact (heq 0 0 h1 h2).symm
    rw [Measure.map_congr hae]
    have hcomp : (fun ω' : Ω' ↦ (π ω').1 0) =
        (fun y : PureJumpPath S ↦ y.1 0) ∘ π := rfl
    rw [hcomp, ← Measure.map_map (measurable_pureJumpPath_apply (S := S) 0) hπ.measurable,
      hπ.map_eq]
    exact map_apply_zero_of_isPureJumpFamily hQ x
  have hpair : P'.map (fun ω' ↦ (fun k ↦ Y k ω', fun k ↦ γ k ω')) =
      chainClockLaw α (Measure.dirac x) := by
    rw [map_chain_clocks_eq' hEmb.isChainWithClocks, hY0]
  have hclockpush : P'.map (fun ω' t ↦ clockPath α (fun k ↦ Y k ω') (fun k ↦ γ k ω') t) =
      (chainClockLaw α (Measure.dirac x)).map
        (fun p : (ℕ → S) × (ℕ → ℝ) ↦ fun t ↦ clockPath α p.1 p.2 t) := by
    have hclock_meas : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦
        fun t : ℝ≥0 ↦ clockPath α p.1 p.2 t :=
      measurable_pi_iff.2 fun t ↦ measurable_clockPath_coord α t
    have hpair_meas : Measurable fun ω' : Ω' ↦ (fun k ↦ Y k ω', fun k ↦ γ k ω') :=
      (measurable_pi_iff.2 hEmb.isChainWithClocks.measurable_chain).prodMk
        (measurable_pi_iff.2 hEmb.isChainWithClocks.measurable_clock)
    have hcomp : (fun ω' : Ω' ↦ fun t : ℝ≥0 ↦
          clockPath α (fun k ↦ Y k ω') (fun k ↦ γ k ω') t) =
        (fun p : (ℕ → S) × (ℕ → ℝ) ↦ fun t : ℝ≥0 ↦ clockPath α p.1 p.2 t) ∘
          (fun ω' : Ω' ↦ (fun k ↦ Y k ω', fun k ↦ γ k ω')) := rfl
    rw [hcomp, ← Measure.map_map hclock_meas hpair_meas, hpair]
  calc
    (Q x).map Subtype.val
        = P'.map (fun ω' t ↦ (π ω').1 t) := hraw_left.symm
    _ = P'.map (fun ω' t ↦ clockPath α (fun k ↦ Y k ω') (fun k ↦ γ k ω') t) :=
          Measure.map_congr hpath_eq
    _ = (chainClockLaw α (Measure.dirac x)).map
          (fun p : (ℕ → S) × (ℕ → ℝ) ↦ fun t ↦ clockPath α p.1 p.2 t) := hclockpush

/-- [kallenberg2021], Theorem 13.3 (uniqueness): the rate kernel determines the transition kernels.
-/
theorem HasRateKernel_semigroup_unique {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    {μ μ' : ℝ≥0 → Kernel S S} {α : Kernel S S} (hα : HasRateKernel μ α)
    (hα' : HasRateKernel μ' α) : μ = μ' := by
  obtain ⟨Q, hQ, hαeq⟩ := hα
  obtain ⟨Q', hQ', hαeq'⟩ := hα'
  have hα : HasRateKernel μ α := ⟨Q, hQ, hαeq⟩
  have hα' : HasRateKernel μ' α := ⟨Q', hQ', hαeq'⟩
  have hpath (x : S) : (Q x).map Subtype.val = (Q' x).map Subtype.val := by
    rw [raw_path_law_determined hα hQ x, raw_path_law_determined hα' hQ' x]
  have hQeq : Q = Q' := by
    refine Kernel.ext fun x ↦ map_subtype_val_injective ?_
    exact hpath x
  funext t
  refine Kernel.ext fun x ↦ Measure.ext fun B hB ↦ ?_
  have hlaw : IsPathLaw (fun s t' ↦ μ (t' - s)) (Measure.dirac x)
      ((Q x).map Subtype.val) := hQ.isPathLaw x
  have hlaw' : IsPathLaw (fun s t' ↦ μ' (t' - s)) (Measure.dirac x)
      ((Q' x).map Subtype.val) := hQ'.isPathLaw x
  have _ : IsProbabilityMeasure ((Q' x).map Subtype.val) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2
      ((isMarkovKernel_of_isPureJumpFamily hQ').isProbabilityMeasure x)
  rw [hpath x] at hlaw
  have hXμ := hlaw.hasTransitionKernels
  have hXμ' := hlaw'.hasTransitionKernels
  have h0 : ((Q' x).map Subtype.val).map (fun w : ℝ≥0 → S ↦ w 0) = Measure.dirac x :=
    hlaw'.map_bot
  have hm1 := Kallenberg.Internal.Markov.map_eq_bind_initial hXμ t
  have hm2 := Kallenberg.Internal.Markov.map_eq_bind_initial hXμ' t
  rw [h0] at hm1 hm2
  calc μ t x B = (((Q' x).map Subtype.val).map (fun w : ℝ≥0 → S ↦ w t)) B := by
        rw [hm1, Measure.dirac_bind (Kernel.measurable (μ t))]
    _ = μ' t x B := by
        rw [hm2, Measure.dirac_bind (Kernel.measurable (μ' t))]

end Kallenberg.Internal.JumpProcess