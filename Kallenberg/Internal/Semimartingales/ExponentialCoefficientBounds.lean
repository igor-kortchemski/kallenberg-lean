/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Semimartingales.ExponentCoefficient
public import Kallenberg.Internal.Semimartingales.SequenceQuadraticSums

/-! # Real inequalities: the coefficients f and g, and a pathwise Davis inequality

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.NormComparison`. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology BigOperators

namespace Kallenberg.Internal.Semimartingales

/-- [kallenberg2021], Lemma 20.19: `optionalExponentCoeff` and `predictableExponentCoeff` are
continuous (at `0` too) and at least `1 / 2`; `exp (x - optionalExponentCoeff c * x ^ 2) ≤ 1 + x`
for `|x| ≤ c < 1`, and `exp x ≤ 1 + x + predictableExponentCoeff c * x ^ 2` for `|x| ≤ c`. -/
theorem continuousOn_exponentCoeff_and_exp_le :
    ContinuousOn optionalExponentCoeff (Set.Ico 0 1) ∧ ContinuousOn predictableExponentCoeff (Set.Ici 0) ∧
      (∀ c x : ℝ, c < 1 → |x| ≤ c → 1 / 2 ≤ optionalExponentCoeff c ∧ Real.exp (x - optionalExponentCoeff c * x ^ 2) ≤ 1 + x) ∧
      ∀ c x : ℝ, |x| ≤ c → 1 / 2 ≤ predictableExponentCoeff c ∧ Real.exp x ≤ 1 + x + predictableExponentCoeff c * x ^ 2 := by
  refine ⟨continuousOn_optionalExponentCoeff, continuousOn_predictableExponentCoeff, ?_, ?_⟩
  · intro c x hc hx
    have hc0 : 0 ≤ c := le_trans (abs_nonneg x) hx
    constructor
    · have hmono : optionalExponentCoeff 0 ≤ optionalExponentCoeff c :=
        monotoneOn_optionalExponentCoeff (by norm_num) hc hc0
      simpa [optionalExponentCoeff] using hmono
    · by_cases hx0 : x = 0
      · subst x
        simp
      · have hx1 : -c ≤ x := (abs_le.mp hx).1
        have hx2 : x ≤ c := (abs_le.mp hx).2
        have hnegx_lt : -x < 1 := by linarith
        have hnegx_le : -x ≤ c := by linarith
        have hval : optionalExponentCoeff (-x) = (x - Real.log (1 + x)) / x ^ 2 := by
          have hne : -x ≠ 0 := neg_ne_zero.mpr hx0
          simp only [optionalExponentCoeff, hne, ↓reduceIte]
          have h1 : 1 - -x = 1 + x := by ring
          simp only [h1, neg_sq]
          ring
        have hmono : optionalExponentCoeff (-x) ≤ optionalExponentCoeff c :=
          monotoneOn_optionalExponentCoeff hnegx_lt hc hnegx_le
        rw [hval] at hmono
        have hx2pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
        have hineq : x - Real.log (1 + x) ≤ optionalExponentCoeff c * x ^ 2 :=
          (div_le_iff₀ hx2pos).mp hmono
        have hpos1x : 0 < 1 + x := by linarith
        have hlog : x - optionalExponentCoeff c * x ^ 2 ≤ Real.log (1 + x) := by linarith
        calc Real.exp (x - optionalExponentCoeff c * x ^ 2)
            ≤ Real.exp (Real.log (1 + x)) := Real.exp_le_exp.mpr hlog
          _ = 1 + x := Real.exp_log hpos1x
  · intro c x hx
    have hc0 : 0 ≤ c := le_trans (abs_nonneg x) hx
    constructor
    · have hmono : predictableExponentCoeff 0 ≤ predictableExponentCoeff c :=
        monotone_predictableExponentCoeff hc0
      simpa [predictableExponentCoeff] using hmono
    · by_cases hx0 : x = 0
      · subst x
        simp
      · have hxc : x ≤ c := le_trans (le_abs_self x) hx
        have hmono : predictableExponentCoeff x ≤ predictableExponentCoeff c :=
          monotone_predictableExponentCoeff hxc
        have hval : predictableExponentCoeff x = (Real.exp x - 1 - x) / x ^ 2 := by
          simp [predictableExponentCoeff, hx0]
        rw [hval] at hmono
        have hx2pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
        have hineq : Real.exp x - 1 - x ≤ predictableExponentCoeff c * x ^ 2 :=
          (div_le_iff₀ hx2pos).mp hmono
        linarith

/-! ### The pathwise Davis inequality for real sequences -/

namespace PathwiseDavis

private noncomputable def pathSmallG (x : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range N).filter (fun n => ¬ 4 * pathTotal x n < pathTotal x (n + 1)),
    x (n + 1) ^ 2 * (1 / pathTotal x n - 1 / pathTotal x (n + 1))

private lemma pathSmallG_succ (x : ℕ → ℝ) (n : ℕ) :
    pathSmallG x (n + 1) = pathSmallG x n +
      (if ¬ 4 * pathTotal x n < pathTotal x (n + 1) then
        x (n + 1) ^ 2 * (1 / pathTotal x n - 1 / pathTotal x (n + 1)) else 0) := by
  classical
  simp [pathSmallG, Finset.sum_filter, Finset.sum_range_succ]

private lemma pathSmallG_term_nonneg (x : ℕ → ℝ) {n : ℕ}
    (hsmall : ¬ 4 * pathTotal x n < pathTotal x (n + 1)) :
    0 ≤ x (n + 1) ^ 2 * (1 / pathTotal x n - 1 / pathTotal x (n + 1)) := by
  have hDmono : pathTotal x n ≤ pathTotal x (n + 1) := pathTotal_le_succ x n
  have hD0 := pathTotal_nonneg x n
  have hD0' := pathTotal_nonneg x (n + 1)
  by_cases hz : pathTotal x n = 0
  · have hD' : pathTotal x (n + 1) = 0 := by
      have h1 : pathTotal x (n + 1) ≤ 4 * pathTotal x n := le_of_not_gt hsmall
      rw [hz] at h1
      linarith
    simp [hz, hD']
  · have hpos : 0 < pathTotal x n := lt_of_le_of_ne hD0 (Ne.symm hz)
    have hD'pos : 0 < pathTotal x (n + 1) := lt_of_lt_of_le hpos hDmono
    have hdiff : 1 / pathTotal x n - 1 / pathTotal x (n + 1) =
        (pathTotal x (n + 1) - pathTotal x n) /
          (pathTotal x n * pathTotal x (n + 1)) := by
      field_simp
    rw [hdiff]
    exact mul_nonneg (sq_nonneg _) (div_nonneg (sub_nonneg.mpr hDmono) (mul_nonneg hD0 hD0'))

private lemma pathSmallG_mono (x : ℕ → ℝ) (n : ℕ) :
    pathSmallG x n ≤ pathSmallG x (n + 1) := by
  rw [pathSmallG_succ]
  by_cases hsmall : ¬ 4 * pathTotal x n < pathTotal x (n + 1)
  · rw [ite_eq_left hsmall]
    have := pathSmallG_term_nonneg x hsmall
    linarith
  · rw [ite_eq_right hsmall]
    linarith

private lemma pathSmall_of_record (x : ℕ → ℝ) {N n : ℕ} (hnN : n < N)
    (hR : Real.sqrt (pathQuadSum x N) ≤ pathMax x n)
    (hrec : pathMax x n < pathMax x (n + 1)) :
    ¬ 4 * pathTotal x n < pathTotal x (n + 1) := by
  have hR0 : 0 ≤ Real.sqrt (pathQuadSum x N) := Real.sqrt_nonneg _
  have hq_le_N : pathQuadSum x (n + 1) ≤ pathQuadSum x N :=
    pathQuadSum_mono (Nat.succ_le_of_lt hnN)
  have hq_le : pathQuadSum x (n + 1) ≤ (Real.sqrt (pathQuadSum x N)) ^ 2 := by
    rw [Real.sq_sqrt (pathQuadSum_nonneg x N)]
    exact hq_le_N
  have hd_le : |pathIncrement x n| ≤ Real.sqrt (pathQuadSum x N) := by
    refine le_trans (abs_pathIncrement_le_sqrt_pathQuadSum_succ x n) ?_
    exact Real.sqrt_le_sqrt hq_le_N
  have hm_succ_le : pathMax x (n + 1) ≤ 2 * pathMax x n := by
    have := pathMax_succ_le x n
    linarith
  have hm_sq : (pathMax x (n + 1)) ^ 2 ≤ 4 * (pathMax x n) ^ 2 := by
    have hsub : 0 ≤ 2 * pathMax x n - pathMax x (n + 1) := by linarith
    have hsum : 0 ≤ 2 * pathMax x n + pathMax x (n + 1) := by
      linarith [pathMax_nonneg x n, pathMax_nonneg x (n + 1)]
    have h := mul_nonneg hsub hsum
    nlinarith
  have hD'2 : (pathTotal x (n + 1)) ^ 2 ≤ 5 * (pathTotal x n) ^ 2 := by
    rw [pathTotal_sq, pathTotal_sq]
    have hq0 := pathQuadSum_nonneg x n
    have hq_le2 : pathQuadSum x (n + 1) ≤ (pathMax x n) ^ 2 :=
      le_trans hq_le (pow_le_pow_left₀ hR0 hR 2)
    nlinarith
  have hsq : (pathTotal x (n + 1)) ^ 2 ≤ (4 * pathTotal x n) ^ 2 := by
    have hD2 := sq_nonneg (pathTotal x n)
    nlinarith
  have hD_le : pathTotal x (n + 1) ≤ 4 * pathTotal x n := by
    have h := sq_le_sq.mp hsq
    have hD'0 : 0 ≤ pathTotal x (n + 1) := pathTotal_nonneg x (n + 1)
    have hD0 : 0 ≤ 4 * pathTotal x n := mul_nonneg (by norm_num) (pathTotal_nonneg x n)
    rw [abs_of_nonneg hD'0, abs_of_nonneg hD0] at h
    exact h
  exact not_lt.mpr hD_le

private lemma pathSmallG_term_ge_of_record (x : ℕ → ℝ) {N n : ℕ} (hnN : n < N)
    (hR : Real.sqrt (pathQuadSum x N) ≤ pathMax x n)
    (hrec : pathMax x n < pathMax x (n + 1)) :
    (pathMax x (n + 1) - pathMax x n) / 32 ≤
      x (n + 1) ^ 2 * (1 / pathTotal x n - 1 / pathTotal x (n + 1)) := by
  let R := Real.sqrt (pathQuadSum x N)
  let m := pathMax x n
  let m' := pathMax x (n + 1)
  let D := pathTotal x n
  let D' := pathTotal x (n + 1)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hm0 : 0 ≤ m := pathMax_nonneg x n
  have hm'0 : 0 ≤ m' := pathMax_nonneg x (n + 1)
  have hD0 : 0 ≤ D := pathTotal_nonneg x n
  have hD'0 : 0 ≤ D' := pathTotal_nonneg x (n + 1)
  have hsmall : ¬ 4 * D < D' := pathSmall_of_record x hnN hR hrec
  have hD'le4D : D' ≤ 4 * D := le_of_not_gt hsmall
  have hDmono : D ≤ D' := pathTotal_le_succ x n
  have hm'_eq : m' = |x (n + 1)| := pathMax_succ_eq_abs_of_lt hrec
  have hm'_pos : 0 < m' := by linarith
  have hD'pos : 0 < D' := lt_of_lt_of_le hm'_pos (pathMax_le_pathTotal x (n + 1))
  have hDpos : 0 < D := by linarith
  have hd_le : |pathIncrement x n| ≤ R := by
    refine le_trans (abs_pathIncrement_le_sqrt_pathQuadSum_succ x n) ?_
    exact Real.sqrt_le_sqrt (pathQuadSum_mono (Nat.succ_le_of_lt hnN))
  have hm'_le_2m : m' ≤ 2 * m := by
    have := pathMax_succ_le x n
    linarith
  have hx_sq : x (n + 1) ^ 2 = m' ^ 2 := by
    have := congrArg (· ^ 2) hm'_eq
    simpa [sq_abs] using this.symm
  have hq_le_N : pathQuadSum x (n + 1) ≤ pathQuadSum x N :=
    pathQuadSum_mono (Nat.succ_le_of_lt hnN)
  have hD'_sq_le : D' ^ 2 ≤ (2 * m') ^ 2 := by
    rw [pathTotal_sq]
    have hq := hq_le_N
    have hR2 : R ^ 2 = pathQuadSum x N := Real.sq_sqrt (pathQuadSum_nonneg x N)
    have hmR : m ^ 2 ≤ m' ^ 2 := pow_le_pow_left₀ hm0 hrec.le 2
    nlinarith
  have hD_sq_le : D ^ 2 ≤ (2 * m') ^ 2 := by
    rw [pathTotal_sq]
    have hR2 : R ^ 2 = pathQuadSum x N := Real.sq_sqrt (pathQuadSum_nonneg x N)
    have hqN : pathQuadSum x n ≤ pathQuadSum x N :=
      pathQuadSum_mono (Nat.le_of_lt hnN)
    have hmR : m ^ 2 ≤ m' ^ 2 := pow_le_pow_left₀ hm0 hrec.le 2
    nlinarith
  have hD'_le : D' ≤ 2 * m' := by
    have h := sq_le_sq.mp hD'_sq_le
    simpa [abs_of_nonneg hD'0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * m')] using h
  have hD_le : D ≤ 2 * m' := by
    have h := sq_le_sq.mp hD_sq_le
    simpa [abs_of_nonneg hD0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * m')] using h
  have hden_le : D * D' ≤ 4 * m' ^ 2 := by
    have h := mul_le_mul hD_le hD'_le hD'0 (by positivity : (0 : ℝ) ≤ 2 * m')
    nlinarith
  have hDdiff_nn : 0 ≤ D' - D := sub_nonneg.mpr hDmono
  have hqdiff : 0 ≤ pathQuadSum x (n + 1) - pathQuadSum x n := by
    have := pathQuadSum_le_succ x n
    linarith
  have hD2diff : D' ^ 2 - D ^ 2 =
      (pathQuadSum x (n + 1) - pathQuadSum x n) + (m' ^ 2 - m ^ 2) := by
    rw [pathTotal_sq, pathTotal_sq]
    ring
  have hm_sqdiff : (3 / 2 : ℝ) * m' * (m' - m) ≤ m' ^ 2 - m ^ 2 := by
    nlinarith [hm'_le_2m, hrec, hm'_pos]
  have hsum_le : D' + D ≤ 4 * m' := by linarith
  have hsum_pos : 0 < D' + D := by linarith
  have hprod : (D' - D) * (D' + D) = D' ^ 2 - D ^ 2 := by ring
  have hge : (3 / 2 : ℝ) * m' * (m' - m) ≤ (D' - D) * (D' + D) := by
    rw [hprod, hD2diff]
    linarith
  have h1 : (3 / 2 : ℝ) * m' * (m' - m) ≤ (D' - D) * (4 * m') := by
    have := mul_le_mul_of_nonneg_left hsum_le hDdiff_nn
    nlinarith [hge]
  have hDdiff : (m' - m) / 8 ≤ D' - D := by
    nlinarith [h1, hm'_pos]
  have hdiff_inv : 1 / D - 1 / D' = (D' - D) / (D * D') := by
    field_simp
  have hden_pos : 0 < D * D' := mul_pos hDpos hD'pos
  have hfrac1 : (m' - m) / (32 * m' ^ 2) ≤ (D' - D) / (D * D') := by
    have hnn : 0 ≤ (m' - m) / 8 := by linarith
    have hsqpos : 0 < 4 * m' ^ 2 := by positivity
    calc (m' - m) / (32 * m' ^ 2)
        = ((m' - m) / 8) / (4 * m' ^ 2) := by ring
      _ ≤ (D' - D) / (4 * m' ^ 2) :=
          div_le_div_of_nonneg_right hDdiff hsqpos.le
      _ ≤ (D' - D) / (D * D') :=
          div_le_div_of_nonneg_left hDdiff_nn hden_pos hden_le
  have hm2pos : 0 < m' ^ 2 := sq_pos_of_pos hm'_pos
  rw [hx_sq, hdiff_inv]
  calc (m' - m) / 32 = m' ^ 2 * ((m' - m) / (32 * m' ^ 2)) := by field_simp
    _ ≤ m' ^ 2 * ((D' - D) / (D * D')) := mul_le_mul_of_nonneg_left hfrac1 (sq_nonneg m')
    _ = m' ^ 2 * ((D' - D) / (D * D')) := rfl

private lemma pathSmallG_nonneg (x : ℕ → ℝ) (n : ℕ) : 0 ≤ pathSmallG x n := by
  induction n with
  | zero => simp [pathSmallG]
  | succ n ih =>
    rw [pathSmallG_succ]
    by_cases hsmall : ¬ 4 * pathTotal x n < pathTotal x (n + 1)
    · rw [ite_eq_left hsmall]
      exact add_nonneg ih (pathSmallG_term_nonneg x hsmall)
    · rw [ite_eq_right hsmall]
      simpa using ih

private lemma pathMax_le_two_mul_sqrt_add_smallG (x : ℕ → ℝ) (N : ℕ) :
    pathMax x N ≤ 2 * Real.sqrt (pathQuadSum x N) + 32 * pathSmallG x N := by
  let R := Real.sqrt (pathQuadSum x N)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have h : ∀ n ≤ N, pathMax x n ≤ 2 * R + 32 * pathSmallG x n := by
    intro n
    induction n with
    | zero =>
      intro _
      have hx0_sq : x 0 ^ 2 ≤ pathQuadSum x N := by
        unfold pathQuadSum
        have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, (x (k + 1) - x k) ^ 2 :=
          Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        linarith
      have hx0 : |x 0| ≤ R := Real.abs_le_sqrt hx0_sq
      have hG0 : pathSmallG x 0 = 0 := by simp [pathSmallG]
      rw [pathMax_zero, hG0]
      linarith
    | succ n ih =>
      intro hn
      have hnN : n < N := Nat.lt_of_succ_le hn
      have hnle : n ≤ N := Nat.le_of_succ_le hn
      have ih' := ih hnle
      by_cases hcase : pathMax x (n + 1) ≤ 2 * R
      · have hGnn := pathSmallG_nonneg x (n + 1)
        linarith
      · have hm'_gt : 2 * R < pathMax x (n + 1) := lt_of_not_ge hcase
        by_cases hrec : pathMax x n < pathMax x (n + 1)
        · have hR_le_m : R ≤ pathMax x n := by
            by_contra hnot
            have hm_lt_R : pathMax x n < R := lt_of_not_ge hnot
            have hd_le_R : |pathIncrement x n| ≤ R := by
              refine le_trans (abs_pathIncrement_le_sqrt_pathQuadSum_succ x n) ?_
              exact Real.sqrt_le_sqrt (pathQuadSum_mono (Nat.succ_le_of_lt hnN))
            have hm' := pathMax_succ_le x n
            linarith
          have hsmall := pathSmall_of_record x hnN hR_le_m hrec
          have hterm := pathSmallG_term_ge_of_record x hnN hR_le_m hrec
          rw [pathSmallG_succ, ite_eq_left hsmall]
          linarith
        · have hle : pathMax x (n + 1) ≤ pathMax x n := le_of_not_gt hrec
          have hmono := pathSmallG_mono x n
          linarith
  exact h N le_rfl

private lemma pathWeight_mul_increment_eq (x : ℕ → ℝ) (n : ℕ) :
    pathWeight x n * pathIncrement x n =
      (x (n + 1) ^ 2 - x n ^ 2 - (pathIncrement x n) ^ 2) / (2 * pathTotal x n) := by
  unfold pathWeight pathIncrement
  by_cases hD : pathTotal x n = 0
  · simp [hD]
  · rw [ite_eq_right hD]
    field_simp
    ring

private lemma pathWeight_mul_increment_eq_half (x : ℕ → ℝ) (n : ℕ) :
    pathWeight x n * pathIncrement x n =
      (1 / 2) * ((x (n + 1) ^ 2 - x n ^ 2) / pathTotal x n) -
        (1 / 2) * ((pathIncrement x n) ^ 2 / pathTotal x n) := by
  rw [pathWeight_mul_increment_eq]
  by_cases hD : pathTotal x n = 0
  · simp [hD]
  · field_simp [hD]

private lemma div_pathQuad_eq_split (x : ℕ → ℝ) (n : ℕ) :
    (x (n + 1) ^ 2 - x n ^ 2) / pathTotal x n =
      (x (n + 1) ^ 2 / pathTotal x (n + 1) - x n ^ 2 / pathTotal x n) +
        x (n + 1) ^ 2 * (1 / pathTotal x n - 1 / pathTotal x (n + 1)) := by
  by_cases hD : pathTotal x n = 0
  · by_cases hD' : pathTotal x (n + 1) = 0
    · simp [hD, hD']
    · rw [hD]
      simp only [div_zero, sub_zero, zero_sub]
      field_simp [hD']
      ring
  · by_cases hD' : pathTotal x (n + 1) = 0
    · rw [hD']
      simp only [div_zero, sub_zero, zero_sub]
      field_simp [hD]
      ring
    · field_simp [hD, hD']
      ring

private lemma pathTotal_sub_add_weight_le {x : ℕ → ℝ} {n : ℕ}
    (hsmall : ¬ 4 * pathTotal x n < pathTotal x (n + 1)) :
    (pathTotal x (n + 1) - pathTotal x n) + pathWeight x n * pathIncrement x n ≤
      ((x (n + 1) ^ 2 + pathMax x (n + 1) ^ 2) - (x n ^ 2 + pathMax x n ^ 2)) /
        (2 * pathTotal x n) := by
  have hDmono := pathTotal_le_succ x n
  have hD0 := pathTotal_nonneg x n
  have hD0' := pathTotal_nonneg x (n + 1)
  by_cases hzero : pathTotal x n = 0
  · have hD' : pathTotal x (n + 1) = 0 := by
      have h1 : pathTotal x (n + 1) ≤ 4 * pathTotal x n := le_of_not_gt hsmall
      rw [hzero] at h1
      linarith
    simp [pathWeight, hzero, hD']
  · have hDpos : 0 < pathTotal x n := lt_of_le_of_ne hD0 (Ne.symm hzero)
    have hD'pos : 0 < pathTotal x (n + 1) := lt_of_lt_of_le hDpos hDmono
    have hdiff_le : pathTotal x (n + 1) - pathTotal x n ≤
        ((x (n + 1) - x n) ^ 2 + (pathMax x (n + 1) ^ 2 - pathMax x n ^ 2)) /
          (2 * pathTotal x n) := by
      have hsq : (pathTotal x (n + 1)) ^ 2 - (pathTotal x n) ^ 2 =
          (pathQuadSum x (n + 1) - pathQuadSum x n) +
            (pathMax x (n + 1) ^ 2 - pathMax x n ^ 2) := by
        rw [pathTotal_sq, pathTotal_sq]
        ring
      have hq : pathQuadSum x (n + 1) - pathQuadSum x n = (x (n + 1) - x n) ^ 2 := by
        rw [pathQuadSum_succ]
        ring
      have hnonneg : 0 ≤ (x (n + 1) - x n) ^ 2 +
          (pathMax x (n + 1) ^ 2 - pathMax x n ^ 2) := by
        have hmmono := pathMax_le_succ x n
        nlinarith [sq_nonneg (x (n + 1) - x n)]
      have hsum : 2 * pathTotal x n ≤ pathTotal x (n + 1) + pathTotal x n := by linarith
      have hsum_pos : 0 < pathTotal x (n + 1) + pathTotal x n := by linarith
      have h1 : pathTotal x (n + 1) - pathTotal x n =
          ((pathQuadSum x (n + 1) - pathQuadSum x n) +
            (pathMax x (n + 1) ^ 2 - pathMax x n ^ 2)) /
            (pathTotal x (n + 1) + pathTotal x n) := by
        rw [← hsq]
        field_simp
        ring
      rw [h1, hq]
      exact div_le_div_of_nonneg_left hnonneg (by linarith : 0 < 2 * pathTotal x n) hsum
    have hw := pathWeight_mul_increment_eq x n
    have hw' : pathWeight x n * pathIncrement x n =
        ((x (n + 1) ^ 2 - x n ^ 2) - (x (n + 1) - x n) ^ 2) / (2 * pathTotal x n) := by
      simpa [pathIncrement] using hw
    calc (pathTotal x (n + 1) - pathTotal x n) + pathWeight x n * pathIncrement x n
        ≤ ((x (n + 1) - x n) ^ 2 + (pathMax x (n + 1) ^ 2 - pathMax x n ^ 2)) /
            (2 * pathTotal x n) +
          ((x (n + 1) ^ 2 - x n ^ 2) - (x (n + 1) - x n) ^ 2) / (2 * pathTotal x n) :=
            add_le_add hdiff_le (le_of_eq hw')
      _ = ((x (n + 1) ^ 2 + pathMax x (n + 1) ^ 2) - (x n ^ 2 + pathMax x n ^ 2)) /
            (2 * pathTotal x n) := by
            rw [← add_div]
            congr 1
            ring

private lemma pathTotal_sub_add_weight_le_big (x : ℕ → ℝ) (n : ℕ) :
    (pathTotal x (n + 1) - pathTotal x n) + pathWeight x n * pathIncrement x n ≤
      pathTotal x (n + 1) + |pathIncrement x n| := by
  have hD0 := pathTotal_nonneg x n
  have hw := abs_pathWeight_le_one x n
  have h1 : pathWeight x n * pathIncrement x n ≤ |pathIncrement x n| := by
    calc pathWeight x n * pathIncrement x n
        ≤ |pathWeight x n * pathIncrement x n| := le_abs_self _
      _ = |pathWeight x n| * |pathIncrement x n| := abs_mul _ _
      _ ≤ 1 * |pathIncrement x n| := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
      _ = |pathIncrement x n| := one_mul _
  linarith

private lemma pathTotal_zero_le_two_mul_pathMax (x : ℕ → ℝ) (N : ℕ) :
    pathTotal x 0 ≤ 2 * pathMax x N := by
  have hx0 : |x 0| ≤ pathMax x N := abs_le_pathMax (Nat.zero_le N)
  have hm0 : pathMax x 0 = |x 0| := pathMax_zero x
  have hq0 : pathQuadSum x 0 = x 0 ^ 2 := by simp [pathQuadSum]
  have hx_sq : x 0 ^ 2 ≤ (pathMax x N) ^ 2 := by
    have h := mul_le_mul hx0 hx0 (abs_nonneg (x 0)) (pathMax_nonneg x N)
    nlinarith [sq_abs (x 0)]
  have hsq : (pathTotal x 0) ^ 2 ≤ (2 * pathMax x N) ^ 2 := by
    rw [pathTotal_sq, hq0, hm0]
    nlinarith [sq_abs (x 0), pathMax_nonneg x N]
  have h := sq_le_sq.mp hsq
  have h0 := pathTotal_nonneg x 0
  have h2 : 0 ≤ 2 * pathMax x N := by linarith [pathMax_nonneg x N]
  rwa [abs_of_nonneg h0, abs_of_nonneg h2] at h

private lemma x0_sq_div_pathTotal_zero_le_sqrt (x : ℕ → ℝ) (N : ℕ) :
    x 0 ^ 2 / pathTotal x 0 ≤ Real.sqrt (pathQuadSum x N) := by
  have hx0le : |x 0| ≤ Real.sqrt (pathQuadSum x N) := by
    apply Real.abs_le_sqrt
    unfold pathQuadSum
    have hsum : 0 ≤ ∑ k ∈ Finset.range N, (x (k + 1) - x k) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith
  by_cases hx : x 0 = 0
  · simp [hx]
  · have hxabs_pos : 0 < |x 0| := abs_pos.mpr hx
    have hDge : |x 0| ≤ pathTotal x 0 := by
      rw [← pathMax_zero x]
      exact pathMax_le_pathTotal x 0
    have hDpos : 0 < pathTotal x 0 := lt_of_lt_of_le hxabs_pos hDge
    have hdiv_le : x 0 ^ 2 / pathTotal x 0 ≤ |x 0| := by
      rw [← sq_abs (x 0)]
      rw [div_le_iff₀ hDpos]
      nlinarith [sq_nonneg (x 0)]
    linarith

private lemma sq_div_pathTotal_le (x : ℕ → ℝ) (n : ℕ) :
    x n ^ 2 / pathTotal x n ≤ pathTotal x n := by
  by_cases hD : pathTotal x n = 0
  · have hm : pathMax x n = 0 := by
      have h := pathMax_le_pathTotal x n
      rw [hD] at h
      linarith [pathMax_nonneg x n]
    have hx : |x n| ≤ pathMax x n := abs_le_pathMax (le_refl n)
    have hx0 : x n = 0 := by
      have h0 : |x n| = 0 := le_antisymm (by simpa [hm] using hx) (abs_nonneg _)
      exact abs_eq_zero.mp h0
    simp [hD, hx0]
  · have hDpos : 0 < pathTotal x n := lt_of_le_of_ne (pathTotal_nonneg x n) (Ne.symm hD)
    have hxle : |x n| ≤ pathMax x n := abs_le_pathMax (le_refl n)
    have hmle : pathMax x n ≤ pathTotal x n := pathMax_le_pathTotal x n
    have hx_sq : x n ^ 2 ≤ (pathTotal x n) ^ 2 := by
      have h := mul_le_mul hxle hxle (abs_nonneg (x n)) (pathMax_nonneg x n)
      have h2 : (pathMax x n) ^ 2 ≤ (pathTotal x n) ^ 2 :=
        pow_le_pow_left₀ (pathMax_nonneg x n) hmle 2
      nlinarith [sq_abs (x n)]
    rw [div_le_iff₀ hDpos]
    nlinarith

private lemma sqrt_pathQuadSum_le_pathMax_sub_weightedSum (x : ℕ → ℝ) (N : ℕ) :
    Real.sqrt (pathQuadSum x N) ≤ 1000 * pathMax x N - pathWeightedSum x N := by
  classical
  let R : ℝ := pathMax x N
  let D : ℕ → ℝ := pathTotal x
  let h : ℕ → ℝ := pathWeight x
  let d : ℕ → ℝ := pathIncrement x
  let u : ℕ → ℝ := fun n => x n ^ 2 + (pathMax x n) ^ 2
  let smallSet := (Finset.range N).filter (fun n => ¬ 4 * D n < D (n + 1))
  let bigSet := (Finset.range N).filter (fun n => 4 * D n < D (n + 1))
  have hR0 : 0 ≤ R := pathMax_nonneg x N
  have hDsplit : D N = D 0 + ∑ n ∈ Finset.range N, (D (n + 1) - D n) := by
    have hsub := Finset.sum_range_sub D N
    linarith
  have hsum_split : ∑ n ∈ Finset.range N, (D (n + 1) - D n) =
      (∑ n ∈ smallSet, (D (n + 1) - D n)) + (∑ n ∈ bigSet, (D (n + 1) - D n)) := by
    have hs := Finset.sum_filter_add_sum_filter_not (Finset.range N)
      (fun n => 4 * D n < D (n + 1)) (fun n => D (n + 1) - D n)
    dsimp [smallSet, bigSet]
    linarith
  have hH_split : pathWeightedSum x N =
      (∑ n ∈ smallSet, h n * d n) + (∑ n ∈ bigSet, h n * d n) := by
    unfold pathWeightedSum
    have hs := Finset.sum_filter_add_sum_filter_not (Finset.range N)
      (fun n => 4 * D n < D (n + 1)) (fun n => h n * d n)
    dsimp [smallSet, bigSet, h, d]
    linarith
  have hmain : D N + pathWeightedSum x N =
      D 0 +
        (∑ n ∈ smallSet, ((D (n + 1) - D n) + h n * d n)) +
        (∑ n ∈ bigSet, ((D (n + 1) - D n) + h n * d n)) := by
    rw [hDsplit, hsum_split, hH_split]
    simp only [Finset.sum_add_distrib]
    ring
  have hsum_small : ∑ n ∈ smallSet, (u (n + 1) - u n) / D n ≤
      66 * R + 2 * ∑ n ∈ bigSet, (D (n + 1) + D n) := by
    have h := sum_filter_not_four_mul_lt_sub_div_le (D := D) (u := u) (R := R) (N := N)
      hR0
      (fun n _ => pathTotal_nonneg x n)
      (fun n _ => pathTotal_le_succ x n)
      (pathMax_le_pathTotal x N)
      (fun n _ => add_nonneg (sq_nonneg (x n)) (sq_nonneg (pathMax x n)))
      (by
        intro n hn
        have hxn : |x n| ≤ pathMax x n := abs_le_pathMax (le_refl n)
        have hmn : pathMax x n ≤ R := pathMax_mono hn
        have hDn : pathMax x n ≤ D n := pathMax_le_pathTotal x n
        have hxn_sq : (x n) ^ 2 ≤ (pathMax x n) ^ 2 := by
          have hmul := mul_le_mul hxn hxn (abs_nonneg (x n)) (pathMax_nonneg x n)
          nlinarith [sq_abs (x n)]
        have hmin : (pathMax x n) ^ 2 ≤ min (R ^ 2) (D n ^ 2) := by
          apply le_min
          · exact pow_le_pow_left₀ (pathMax_nonneg x n) hmn 2
          · exact pow_le_pow_left₀ (pathMax_nonneg x n) hDn 2
        dsimp [u]
        nlinarith)
    simpa [smallSet, bigSet] using h
  have hdiff_small : ∀ n ∈ smallSet,
      ((D (n + 1) - D n) + h n * d n) ≤ (u (n + 1) - u n) / (2 * D n) := by
    intro n hn
    have hnsmall : ¬ 4 * D n < D (n + 1) := (Finset.mem_filter.mp hn).2
    have hle := pathTotal_sub_add_weight_le (x := x) (n := n) hnsmall
    dsimp [D, h, d, u]
    exact hle
  have hsmall_bound : ∑ n ∈ smallSet, ((D (n + 1) - D n) + h n * d n) ≤
      33 * R + ∑ n ∈ bigSet, (D (n + 1) + D n) := by
    calc ∑ n ∈ smallSet, ((D (n + 1) - D n) + h n * d n)
        ≤ ∑ n ∈ smallSet, (u (n + 1) - u n) / (2 * D n) := Finset.sum_le_sum hdiff_small
      _ = (1 / 2) * ∑ n ∈ smallSet, (u (n + 1) - u n) / D n := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n _
          ring
      _ ≤ (1 / 2) * (66 * R + 2 * ∑ n ∈ bigSet, (D (n + 1) + D n)) := by
          nlinarith
      _ = 33 * R + ∑ n ∈ bigSet, (D (n + 1) + D n) := by ring
  have hbig_bound : ∑ n ∈ bigSet, ((D (n + 1) - D n) + h n * d n) ≤ (32 / 3) * R := by
    have hterm : ∀ n ∈ bigSet, ((D (n + 1) - D n) + h n * d n) ≤ 2 * D (n + 1) := by
      intro n _
      have hle := pathTotal_sub_add_weight_le_big (x := x) n
      have hd : |d n| ≤ D (n + 1) := by
        dsimp [d, D]
        exact abs_pathIncrement_le_pathTotal_succ x n
      dsimp [D, h, d] at hle ⊢
      linarith
    have hsumD : ∑ n ∈ bigSet, D (n + 1) ≤ (16 / 3) * R := by
      have h := (sum_filter_four_mul_lt_pathTotal_le x N).2.1
      simpa [bigSet, D, R] using h
    calc ∑ n ∈ bigSet, ((D (n + 1) - D n) + h n * d n)
        ≤ ∑ n ∈ bigSet, 2 * D (n + 1) := Finset.sum_le_sum hterm
      _ = 2 * ∑ n ∈ bigSet, D (n + 1) := by rw [Finset.mul_sum]
      _ ≤ 2 * ((16 / 3) * R) := by nlinarith
      _ = (32 / 3) * R := by ring
  have hSbig : ∑ n ∈ bigSet, (D (n + 1) + D n) ≤ (32 / 3) * R := by
    have hterm : ∀ n ∈ bigSet, D (n + 1) + D n ≤ 2 * D (n + 1) := by
      intro n _
      have := pathTotal_le_succ x n
      dsimp [D]
      linarith
    have hsumD : ∑ n ∈ bigSet, D (n + 1) ≤ (16 / 3) * R := by
      have h := (sum_filter_four_mul_lt_pathTotal_le x N).2.1
      simpa [bigSet, D, R] using h
    calc ∑ n ∈ bigSet, (D (n + 1) + D n)
        ≤ ∑ n ∈ bigSet, 2 * D (n + 1) := Finset.sum_le_sum hterm
      _ = 2 * ∑ n ∈ bigSet, D (n + 1) := by rw [Finset.mul_sum]
      _ ≤ 2 * ((16 / 3) * R) := by nlinarith
      _ = (32 / 3) * R := by ring
  have hD0_le : D 0 ≤ 2 * R := pathTotal_zero_le_two_mul_pathMax x N
  have hDplus : D N + pathWeightedSum x N ≤ 60 * R := by
    have hbound := hmain
    have hb := hbig_bound
    have hs := hsmall_bound
    have hS := hSbig
    linarith
  calc Real.sqrt (pathQuadSum x N)
      ≤ D N := sqrt_pathQuadSum_le_pathTotal x N
    _ = (D N + pathWeightedSum x N) - pathWeightedSum x N := by ring
    _ ≤ 60 * R - pathWeightedSum x N := by linarith
    _ ≤ 1000 * R - pathWeightedSum x N := by nlinarith

private lemma pathMax_le_sqrt_pathQuadSum_add_weightedSum (x : ℕ → ℝ) (N : ℕ) :
    pathMax x N ≤ 4000 * Real.sqrt (pathQuadSum x N) + 64 * pathWeightedSum x N := by
  classical
  let R : ℝ := Real.sqrt (pathQuadSum x N)
  let D : ℕ → ℝ := pathTotal x
  let q : ℕ → ℝ := pathQuadSum x
  let h : ℕ → ℝ := pathWeight x
  let d : ℕ → ℝ := pathIncrement x
  let smallSet := (Finset.range N).filter (fun n => ¬ 4 * D n < D (n + 1))
  let bigSet := (Finset.range N).filter (fun n => 4 * D n < D (n + 1))
  let G : ℝ := pathSmallG x N
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hG_def : G = ∑ n ∈ smallSet, x (n + 1) ^ 2 * (1 / D n - 1 / D (n + 1)) := by
    dsimp [G, pathSmallG, smallSet, D]
  have hH_split : pathWeightedSum x N =
      (∑ n ∈ smallSet, h n * d n) + (∑ n ∈ bigSet, h n * d n) := by
    unfold pathWeightedSum
    have hs := Finset.sum_filter_add_sum_filter_not (Finset.range N)
      (fun n => 4 * D n < D (n + 1)) (fun n => h n * d n)
    dsimp [smallSet, bigSet, h, d]
    linarith
  have hqdiff : ∀ n : ℕ, q (n + 1) - q n = (d n) ^ 2 := by
    intro n
    dsimp [q, d, pathIncrement]
    rw [pathQuadSum_succ]
    ring
  have hB_le : ∑ n ∈ smallSet, (d n) ^ 2 / D n ≤
      66 * R + 2 * ∑ n ∈ bigSet, (D (n + 1) + D n) := by
    have h := sum_filter_not_four_mul_lt_sub_div_le (D := D) (u := q) (R := R) (N := N)
      hR0
      (fun n _ => pathTotal_nonneg x n)
      (fun n _ => pathTotal_le_succ x n)
      (sqrt_pathQuadSum_le_pathTotal x N)
      (fun n _ => pathQuadSum_nonneg x n)
      (by
        intro n hn
        have hqn : q n ≤ q N := pathQuadSum_mono hn
        have hqR : q n ≤ R ^ 2 := by
          have hR2 : R ^ 2 = q N := Real.sq_sqrt (pathQuadSum_nonneg x N)
          linarith
        have hDn2 : q n ≤ (D n) ^ 2 := by
          have hD2 := pathTotal_sq x n
          dsimp [D, q]
          nlinarith [sq_nonneg (pathMax x n)]
        have hmin : q n ≤ min (R ^ 2) ((D n) ^ 2) := le_min hqR hDn2
        have hmin0 : 0 ≤ min (R ^ 2) ((D n) ^ 2) :=
          le_min (sq_nonneg R) (sq_nonneg (D n))
        linarith)
    calc ∑ n ∈ smallSet, (d n) ^ 2 / D n
        = ∑ n ∈ smallSet, (q (n + 1) - q n) / D n := by
            apply Finset.sum_congr rfl
            intro n _
            rw [hqdiff n]
      _ ≤ 66 * R + 2 * ∑ n ∈ bigSet, (D (n + 1) + D n) := by
            simpa [smallSet, bigSet] using h
  have hsumD_le : ∑ n ∈ bigSet, D (n + 1) ≤ 4 * R := by
    have h := (sum_filter_four_mul_lt_pathTotal_le x N).2.2
    simpa [bigSet, D, R] using h
  have hSbig_le : ∑ n ∈ bigSet, (D (n + 1) + D n) ≤ 8 * R := by
    have hterm : ∀ n ∈ bigSet, D (n + 1) + D n ≤ 2 * D (n + 1) := by
      intro n _
      have := pathTotal_le_succ x n
      dsimp [D]
      linarith
    calc ∑ n ∈ bigSet, (D (n + 1) + D n)
        ≤ ∑ n ∈ bigSet, 2 * D (n + 1) := Finset.sum_le_sum hterm
      _ = 2 * ∑ n ∈ bigSet, D (n + 1) := by rw [Finset.mul_sum]
      _ ≤ 2 * (4 * R) := by nlinarith
      _ = 8 * R := by ring
  have hA_split : ∑ n ∈ smallSet, (x (n + 1) ^ 2 - x n ^ 2) / D n =
      (∑ n ∈ smallSet, (x (n + 1) ^ 2 / D (n + 1) - x n ^ 2 / D n)) + G := by
    rw [hG_def]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [D]
    exact div_pathQuad_eq_split x n
  have hA_total : ∑ n ∈ Finset.range N,
      (x (n + 1) ^ 2 / D (n + 1) - x n ^ 2 / D n) =
      x N ^ 2 / D N - x 0 ^ 2 / D 0 := by
    have := Finset.sum_range_sub (fun n => x n ^ 2 / D n) N
    dsimp [D]
    exact this
  have hA_big_le : ∑ n ∈ bigSet, (x (n + 1) ^ 2 / D (n + 1) - x n ^ 2 / D n) ≤ 4 * R := by
    have hterm : ∀ n ∈ bigSet,
        x (n + 1) ^ 2 / D (n + 1) - x n ^ 2 / D n ≤ D (n + 1) := by
      intro n _
      have h1 : x (n + 1) ^ 2 / D (n + 1) ≤ D (n + 1) := by
        dsimp [D]
        exact sq_div_pathTotal_le x (n + 1)
      have h2 : 0 ≤ x n ^ 2 / D n := div_nonneg (sq_nonneg _) (pathTotal_nonneg x n)
      linarith
    calc ∑ n ∈ bigSet, (x (n + 1) ^ 2 / D (n + 1) - x n ^ 2 / D n)
        ≤ ∑ n ∈ bigSet, D (n + 1) := Finset.sum_le_sum hterm
      _ ≤ 4 * R := hsumD_le
  have hA_lower : -5 * R + G ≤ ∑ n ∈ smallSet, (x (n + 1) ^ 2 - x n ^ 2) / D n := by
    have htotal_split : ∑ n ∈ Finset.range N,
        (x (n + 1) ^ 2 / D (n + 1) - x n ^ 2 / D n) =
        (∑ n ∈ smallSet, (x (n + 1) ^ 2 / D (n + 1) - x n ^ 2 / D n)) +
          (∑ n ∈ bigSet, (x (n + 1) ^ 2 / D (n + 1) - x n ^ 2 / D n)) := by
      have hs := Finset.sum_filter_add_sum_filter_not (Finset.range N)
        (fun n => 4 * D n < D (n + 1)) (fun n => x (n + 1) ^ 2 / D (n + 1) - x n ^ 2 / D n)
      dsimp [smallSet, bigSet]
      linarith
    have hxN : 0 ≤ x N ^ 2 / D N := div_nonneg (sq_nonneg _) (pathTotal_nonneg x N)
    have hx0 : x 0 ^ 2 / D 0 ≤ R := by
      dsimp [D, R]
      exact x0_sq_div_pathTotal_zero_le_sqrt x N
    have hbig := hA_big_le
    rw [hA_split]
    linarith
  have hsmallWeight_ge :
      -(35.5 : ℝ) * R - ∑ n ∈ bigSet, (D (n + 1) + D n) + G / 2 ≤
        ∑ n ∈ smallSet, h n * d n := by
    have hhalf : ∑ n ∈ smallSet, h n * d n =
        (1 / 2) * (∑ n ∈ smallSet, (x (n + 1) ^ 2 - x n ^ 2) / D n) -
          (1 / 2) * (∑ n ∈ smallSet, (d n) ^ 2 / D n) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n _
      dsimp [h, d, D]
      exact pathWeight_mul_increment_eq_half x n
    have hB := hB_le
    have hA := hA_lower
    rw [hhalf]
    linarith
  have hbigWeight_ge : -(4 * R) ≤ ∑ n ∈ bigSet, h n * d n := by
    have hterm : ∀ n ∈ bigSet, -|d n| ≤ h n * d n := by
      intro n _
      have hw := abs_pathWeight_le_one x n
      have hmul : |h n * d n| ≤ |d n| := by
        rw [abs_mul]
        calc |h n| * |d n| ≤ 1 * |d n| :=
              mul_le_mul_of_nonneg_right hw (abs_nonneg _)
          _ = |d n| := one_mul _
      linarith [neg_abs_le (h n * d n)]
    have hsum : ∑ n ∈ bigSet, |d n| ≤ 4 * R := by
      calc ∑ n ∈ bigSet, |d n|
          ≤ ∑ n ∈ bigSet, D (n + 1) := by
            apply Finset.sum_le_sum
            intro n _
            dsimp [d, D]
            exact abs_pathIncrement_le_pathTotal_succ x n
        _ ≤ 4 * R := hsumD_le
    calc -(4 * R) ≤ -∑ n ∈ bigSet, |d n| := by linarith [hsum]
      _ = ∑ n ∈ bigSet, -|d n| := by rw [Finset.sum_neg_distrib]
      _ ≤ ∑ n ∈ bigSet, h n * d n := Finset.sum_le_sum hterm
  have hH_lower : -(50 * R) + G / 2 ≤ pathWeightedSum x N := by
    rw [hH_split]
    have hsmall := hsmallWeight_ge
    have hbig := hbigWeight_ge
    have hS := hSbig_le
    linarith
  have hG_lower : (pathMax x N - 2 * R) / 32 ≤ G := by
    have h := pathMax_le_two_mul_sqrt_add_smallG x N
    dsimp [G, R]
    linarith
  have hH_lower2 : pathMax x N / 64 - (51 : ℝ) * R ≤ pathWeightedSum x N := by
    have h1 := hH_lower
    have h2 := hG_lower
    linarith
  have hmain : pathMax x N ≤ 4000 * R + 64 * pathWeightedSum x N := by
    have h := hH_lower2
    nlinarith
  simpa [R] using hmain

/-- Pathwise Davis inequality (used in the proof of `[kallenberg2021], Theorem 20.12`): for a real
sequence `x_0, ..., x_N`, with `d_n = x_{n+1} - x_n`, `q_n = x_0^2 + Σ_{k<n} d_k^2`,
`m_n = max_{k≤n} |x_k|`, `D_n = √(q_n + m_n^2)`, `h_n = x_n / D_n` (and `h_n = 0` if `D_n = 0`) and
`H = Σ_{n<N} h_n d_n`, one has `|h_n| ≤ 1`, `√q_N ≤ C m_N - H` and `m_N ≤ C √q_N + D H` for two
positive constants `C, D`. -/
theorem exists_pathwise_davis_inequality :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ (x : ℕ → ℝ) (N : ℕ),
      (∀ n : ℕ, |pathWeight x n| ≤ 1) ∧
      Real.sqrt (pathQuadSum x N) ≤ C * pathMax x N - pathWeightedSum x N ∧
      pathMax x N ≤ C * Real.sqrt (pathQuadSum x N) + D * pathWeightedSum x N := by
  refine ⟨4000, 64, by norm_num, by norm_num, ?_⟩
  intro x N
  refine ⟨abs_pathWeight_le_one x, ?_, ?_⟩
  · have h := sqrt_pathQuadSum_le_pathMax_sub_weightedSum x N
    have hm : 0 ≤ pathMax x N := pathMax_nonneg x N
    linarith
  · exact pathMax_le_sqrt_pathQuadSum_add_weightedSum x N

end PathwiseDavis

end Kallenberg.Internal.Semimartingales
