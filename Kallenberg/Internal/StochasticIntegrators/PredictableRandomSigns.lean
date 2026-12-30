/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticIntegrators.Definitions
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Independence.Integration

/-! # Random signs and random selections of the terms of a finite sum

* `measure_lt_sum_sq_le_of_sign_bounds`: a bound for all the signed sums of finitely many random
  variables gives a bound for the sum of their squares. For uniform signs, the second and fourth
  moments of a signed sum show that its square is at least half of its mean for a positive fraction
  of the signs.
* `lintegral_ofReal_sq_sum_centeredIndicator`: the variance of a sum of terms selected independently
  with probabilities `h j`.
* `measure_lt_abs_le_inv_sq_mul_lintegral`: Chebyshev's inequality. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The time interval `[0, 1]`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.StochasticIntegrators

/-! ### Signed sums -/

/-- The sign `1` or `-1` of a Boolean. -/
noncomputable def signOfBool (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def signedSum {N : ℕ} (d : Fin N → ℝ) (e : Fin N → Bool) : ℝ :=
  ∑ j, signOfBool (e j) * d j

private lemma signedSum_cons {N : ℕ} (d : Fin (N+1) → ℝ) (b : Bool) (e' : Fin N → Bool) :
    signedSum d (Fin.cons b e') = signOfBool b * d 0 + signedSum (fun j : Fin N ↦ d j.succ) e' := by
  simp [signedSum, Fin.sum_univ_succ]

private lemma bool_sum_sq_real (x a : ℝ) :
    ∑ b : Bool, (x + signOfBool b * a) ^ 2 = 2 * x ^ 2 + 2 * a ^ 2 := by
  rw [Fintype.sum_bool]
  simp [signOfBool]
  ring

private lemma bool_sum_pow_four_real (x a : ℝ) :
    ∑ b : Bool, (x + signOfBool b * a) ^ 4 = 2 * (x ^ 4 + 6 * x ^ 2 * a ^ 2 + a ^ 4) := by
  rw [Fintype.sum_bool]
  simp [signOfBool]
  ring

private lemma sum_signedSum_sq {N : ℕ} (d : Fin N → ℝ) :
    ∑ e : Fin N → Bool, (signedSum d e) ^ 2 = (2 : ℝ) ^ N * ∑ j, d j ^ 2 := by
  induction N with
  | zero =>
      simp [signedSum]
  | succ N ih =>
      have h1 : (∑ e : Fin (N+1) → Bool, (signedSum d e) ^ 2)
          = ∑ x : Bool × (Fin N → Bool),
              (signOfBool x.1 * d 0 + signedSum (fun j : Fin N ↦ d j.succ) x.2) ^ 2 := by
        refine (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (N+1) ↦ Bool))
          (fun x : Bool × (Fin N → Bool) ↦
            (signOfBool x.1 * d 0 + signedSum (fun j : Fin N ↦ d j.succ) x.2) ^ 2)
          (fun e : Fin (N+1) → Bool ↦ (signedSum d e) ^ 2) (fun x ↦ ?_)).symm
        dsimp [Fin.consEquiv]
        rw [signedSum_cons]
      rw [h1, Fintype.sum_prod_type]
      dsimp only
      have h2 : ∀ e' : Fin N → Bool,
          ∑ b : Bool, (signOfBool b * d 0 + signedSum (fun j : Fin N ↦ d j.succ) e') ^ 2
            = 2 * (signedSum (fun j : Fin N ↦ d j.succ) e') ^ 2 + 2 * (d 0) ^ 2 := by
        intro e'
        have := bool_sum_sq_real (signedSum (fun j : Fin N ↦ d j.succ) e') (d 0)
        rw [← this]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      have h2' := Finset.sum_congr rfl fun e' (_ : e' ∈ Finset.univ) ↦ h2 e'
      rw [Finset.sum_comm, h2']
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih (fun j : Fin N ↦ d j.succ),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat]
      rw [Fin.sum_univ_succ (fun j : Fin (N+1) ↦ d j ^ 2)]
      rw [pow_succ]
      ring

private lemma sum_signedSum_pow_four_le {N : ℕ} (d : Fin N → ℝ) :
    ∑ e : Fin N → Bool, (signedSum d e) ^ 4 ≤ 3 * (2 : ℝ) ^ N * (∑ j, d j ^ 2) ^ 2 := by
  induction N with
  | zero =>
      simp [signedSum]
  | succ N ih =>
      have h1 : (∑ e : Fin (N+1) → Bool, (signedSum d e) ^ 4)
          = ∑ x : Bool × (Fin N → Bool),
              (signOfBool x.1 * d 0 + signedSum (fun j : Fin N ↦ d j.succ) x.2) ^ 4 := by
        refine (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (N+1) ↦ Bool))
          (fun x : Bool × (Fin N → Bool) ↦
            (signOfBool x.1 * d 0 + signedSum (fun j : Fin N ↦ d j.succ) x.2) ^ 4)
          (fun e : Fin (N+1) → Bool ↦ (signedSum d e) ^ 4) (fun x ↦ ?_)).symm
        dsimp [Fin.consEquiv]
        rw [signedSum_cons]
      rw [h1, Fintype.sum_prod_type]
      dsimp only
      have h2 : ∀ e' : Fin N → Bool,
          ∑ b : Bool, (signOfBool b * d 0 + signedSum (fun j : Fin N ↦ d j.succ) e') ^ 4
            = 2 * ((signedSum (fun j : Fin N ↦ d j.succ) e') ^ 4 +
                6 * (signedSum (fun j : Fin N ↦ d j.succ) e') ^ 2 * (d 0) ^ 2 + (d 0) ^ 4) := by
        intro e'
        have := bool_sum_pow_four_real (signedSum (fun j : Fin N ↦ d j.succ) e') (d 0)
        rw [← this]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      have h2' := Finset.sum_congr rfl fun e' (_ : e' ∈ Finset.univ) ↦ h2 e'
      rw [Finset.sum_comm, h2']
      have hsimp : ∀ e' : Fin N → Bool,
          2 * ((signedSum (fun j : Fin N ↦ d j.succ) e') ^ 4 +
            6 * (signedSum (fun j : Fin N ↦ d j.succ) e') ^ 2 * (d 0) ^ 2 + (d 0) ^ 4)
            = 2 * (signedSum (fun j : Fin N ↦ d j.succ) e') ^ 4 +
              12 * (d 0) ^ 2 * (signedSum (fun j : Fin N ↦ d j.succ) e') ^ 2 +
              2 * (d 0) ^ 4 := by
        intro e'; ring
      have hsimp' := Finset.sum_congr rfl fun e' (_ : e' ∈ Finset.univ) ↦ hsimp e'
      rw [hsimp']
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat]
      have h4 := ih (fun j : Fin N ↦ d j.succ)
      have h2sq := sum_signedSum_sq (fun j : Fin N ↦ d j.succ)
      have hpos : (0 : ℝ) ≤ (d 0) ^ 4 := by positivity
      have hQ : (∑ j : Fin (N+1), d j ^ 2) = (∑ j : Fin N, (d j.succ) ^ 2) + (d 0) ^ 2 := by
        rw [Fin.sum_univ_succ (fun j : Fin (N+1) ↦ d j ^ 2)]
        ring
      rw [hQ]
      calc
        2 * ∑ e' : Fin N → Bool, (signedSum (fun j : Fin N ↦ d j.succ) e') ^ 4 +
            12 * (d 0) ^ 2 * ∑ e' : Fin N → Bool, (signedSum (fun j : Fin N ↦ d j.succ) e') ^ 2 +
            2 ^ N * (2 * (d 0) ^ 4)
            ≤ 2 * (3 * 2 ^ N * (∑ j : Fin N, (d j.succ) ^ 2) ^ 2) +
              12 * (d 0) ^ 2 * (2 ^ N * ∑ j : Fin N, (d j.succ) ^ 2) +
              2 ^ N * (2 * (d 0) ^ 4) := by
              refine add_le_add (add_le_add ?_ ?_) le_rfl
              · exact mul_le_mul_of_nonneg_left h4 (by norm_num)
              · exact mul_le_mul_of_nonneg_left h2sq.le (by positivity)
        _ = 3 * 2 ^ (N + 1) * ((∑ j : Fin N, (d j.succ) ^ 2) + (d 0) ^ 2) ^ 2
              - 2 ^ (N + 1) * (2 * (d 0) ^ 4) := by
              rw [pow_succ]; ring
        _ ≤ 3 * 2 ^ (N + 1) * ((∑ j : Fin N, (d j.succ) ^ 2) + (d 0) ^ 2) ^ 2 := by
              have hnn : 0 ≤ 2 ^ (N + 1) * (2 * (d 0) ^ 4) := by positivity
              linarith

private lemma card_signedSum_sq_ge {N : ℕ} (d : Fin N → ℝ) :
    ((1 / 12 : ℝ) * (2 : ℝ) ^ N) ≤
      ((Finset.univ.filter fun e : Fin N → Bool ↦ (∑ j, d j ^ 2) / 2 ≤ (signedSum d e) ^ 2).card : ℝ) := by
  classical
  set q : ℝ := ∑ j, d j ^ 2 with hqdef
  set A : Finset (Fin N → Bool) :=
    Finset.univ.filter fun e : Fin N → Bool ↦ q / 2 ≤ (signedSum d e) ^ 2 with hAdef
  set M : ℝ := (Fintype.card (Fin N → Bool) : ℝ) with hMdef
  set a : ℝ := (A.card : ℝ) with hadef
  have hM : M = 2 ^ N := by rw [hMdef]; simp
  have hMpos : 0 < M := by rw [hM]; positivity
  have ha0 : 0 ≤ a := by positivity
  by_cases hq : q = 0
  · have hfilter : A = Finset.univ := by
      ext e
      simp only [hAdef, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hq, zero_div]
      exact iff_true_intro (sq_nonneg (signedSum d e))
    have hcardA : a = M := by
      rw [hadef, hMdef, hfilter]
      simp
    rw [hcardA, hM]
    nlinarith [show (0 : ℝ) ≤ 2 ^ N by positivity]
  · have hqpos : 0 < q := lt_of_le_of_ne (by
      rw [hqdef]; exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Ne.symm hq)
    have hsum_split := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N → Bool))
      (fun e : Fin N → Bool ↦ q / 2 ≤ (signedSum d e) ^ 2) (fun e ↦ (signedSum d e) ^ 2)
    rw [← hAdef] at hsum_split
    have hcompl : (Finset.univ.filter fun e : Fin N → Bool ↦ ¬ (q / 2 ≤ (signedSum d e) ^ 2)) = Aᶜ := by
      ext e
      simp [hAdef]
    rw [hcompl] at hsum_split
    have hM2 := sum_signedSum_sq d
    have hsumA_ge : (M + a) * q / 2 ≤ ∑ e ∈ A, (signedSum d e) ^ 2 := by
      have hsumAc_le : ∑ e ∈ Aᶜ, (signedSum d e) ^ 2 ≤ ((Aᶜ.card : ℕ) : ℝ) * (q / 2) := by
        calc
          ∑ e ∈ Aᶜ, (signedSum d e) ^ 2 ≤ ∑ _e ∈ Aᶜ, (q / 2) := by
            refine Finset.sum_le_sum fun e he ↦ ?_
            have heA : e ∉ A := Finset.mem_compl.mp he
            have hlt : (signedSum d e) ^ 2 < q / 2 := by
              by_contra h
              exact heA (by simp [hAdef, not_lt.mp h])
            exact hlt.le
          _ = ((Aᶜ.card : ℕ) : ℝ) * (q / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (A.card : ℝ) + (Aᶜ.card : ℝ) = M := by
        have hcNat : A.card + Aᶜ.card = Fintype.card (Fin N → Bool) := by
          rw [Finset.card_compl, add_comm, Nat.sub_add_cancel (Finset.card_le_univ A)]
        rw [hMdef]
        exact_mod_cast hcNat
      have hsum_total : M * q = ∑ e ∈ A, (signedSum d e) ^ 2 + ∑ e ∈ Aᶜ, (signedSum d e) ^ 2 := by
        rw [hsum_split]
        calc
          M * q = (2 : ℝ) ^ N * q := by rw [← hM]
          _ = ∑ e : Fin N → Bool, (signedSum d e) ^ 2 := by rw [hqdef, hM2]
          _ = _ := rfl
      have hAc_card : ((Aᶜ.card : ℕ) : ℝ) = M - a := by
        linarith
      rw [hAc_card] at hsumAc_le
      nlinarith
    have hcs := sq_sum_le_card_mul_sum_sq (s := A) (f := fun e ↦ (signedSum d e) ^ 2)
    have hA4_le : ∑ e ∈ A, ((signedSum d e) ^ 2) ^ 2 ≤ 3 * M * q ^ 2 := by
      have hsubset : ∑ e ∈ A, ((signedSum d e) ^ 2) ^ 2 ≤ ∑ e : Fin N → Bool, (signedSum d e) ^ 4 := by
        calc
          ∑ e ∈ A, ((signedSum d e) ^ 2) ^ 2 = ∑ e ∈ A, (signedSum d e) ^ 4 := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            ring
          _ ≤ ∑ e : Fin N → Bool, (signedSum d e) ^ 4 :=
            Finset.sum_le_univ_sum_of_nonneg (fun e ↦ by positivity)
      calc
        ∑ e ∈ A, ((signedSum d e) ^ 2) ^ 2 ≤ ∑ e : Fin N → Bool, (signedSum d e) ^ 4 := hsubset
        _ ≤ 3 * (2 : ℝ) ^ N * q ^ 2 := by
          rw [hqdef]
          exact sum_signedSum_pow_four_le d
        _ = 3 * M * q ^ 2 := by rw [hM]
    have hcs' : (∑ e ∈ A, (signedSum d e) ^ 2) ^ 2 ≤ a * (3 * M * q ^ 2) := by
      calc
        (∑ e ∈ A, (signedSum d e) ^ 2) ^ 2 ≤ (A.card : ℝ) * ∑ e ∈ A, ((signedSum d e) ^ 2) ^ 2 := hcs
        _ ≤ (A.card : ℝ) * (3 * M * q ^ 2) :=
          mul_le_mul_of_nonneg_left hA4_le (by positivity)
        _ = a * (3 * M * q ^ 2) := by rw [← hadef]
    have hsumA_nonneg : 0 ≤ ∑ e ∈ A, (signedSum d e) ^ 2 :=
      Finset.sum_nonneg fun e _ ↦ sq_nonneg _
    have hbase_nonneg : 0 ≤ (M + a) * q / 2 := by positivity
    have hsq := pow_le_pow_left₀ hbase_nonneg hsumA_ge 2
    have hmain : ((M + a) * q / 2) ^ 2 ≤ a * (3 * M * q ^ 2) := le_trans hsq hcs'
    have hquad : (M + a) ^ 2 ≤ 12 * a * M := by
      rw [sq] at hmain
      have hq2pos : 0 < q ^ 2 := by positivity
      have h1 : ((M + a) * q / 2) * ((M + a) * q / 2) = ((M + a) ^ 2 / 4) * q ^ 2 := by ring
      have h2 : a * (3 * M * q ^ 2) = (3 * a * M) * q ^ 2 := by ring
      rw [h1, h2] at hmain
      have := (mul_le_mul_iff_of_pos_right hq2pos).mp hmain
      linarith
    by_contra hlt
    push Not at hlt
    have hlt2 : 12 * a * M < M ^ 2 := by nlinarith
    have hgt : M ^ 2 < (M + a) ^ 2 := by nlinarith
    linarith

private lemma ofReal_inv_two_pow_mul_two_pow (N : ℕ) :
    ENNReal.ofReal (1 / (2 : ℝ) ^ N) * ((2 : ENNReal) ^ N) = 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_one,
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ (2 : ℝ))]
  norm_num only [ENNReal.ofReal_ofNat]
  rw [ENNReal.div_eq_inv_mul]
  simp only [mul_one, ENNReal.inv_mul_cancel (by simp : (2 : ENNReal) ^ N ≠ 0)
    (by simp : (2 : ENNReal) ^ N ≠ ⊤)]

/-- If every signed sum of the variables `D j` is larger than `2 r` with probability at most `2 φ`,
then the sum of their squares is larger than `8 r ^ 2` with probability at most `24 φ`. -/
theorem measure_lt_sum_sq_le_of_sign_bounds {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {N : ℕ} {D : Fin N → Ω → ℝ}
    (hD : ∀ j, Measurable (D j)) {r : ℝ} (hr : 0 < r) {φ : ℝ≥0∞}
    (hsign : ∀ e : Fin N → Bool,
      P {ω | 2 * r < |∑ j : Fin N, signOfBool (e j) * D j ω|} ≤ 2 * φ) :
    P {ω | 8 * r ^ 2 < ∑ j : Fin N, (D j ω) ^ 2} ≤ 24 * φ := by
  classical
  let Q : Ω → ℝ := fun ω ↦ ∑ j : Fin N, (D j ω) ^ 2
  let S : (Fin N → Bool) → Ω → ℝ := fun e ω ↦ ∑ j : Fin N, signOfBool (e j) * D j ω
  have hQmeas : Measurable Q := Finset.measurable_sum _ fun j _ ↦ (hD j).pow_const 2
  have hSmeas : ∀ e : Fin N → Bool, Measurable (S e) := fun e ↦
    Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hD j)
  have hpoint : ∀ ω, (1 / 12 : ℝ) * (if 8 * r ^ 2 < Q ω then 1 else 0) ≤
      (1 / (2 : ℝ) ^ N) * ∑ e : Fin N → Bool, (if 2 * r < |S e ω| then 1 else 0) := by
    intro ω
    by_cases hω : 8 * r ^ 2 < Q ω
    · simp only [hω, ite_true, mul_one]
      let d : Fin N → ℝ := fun j ↦ D j ω
      let A : Finset (Fin N → Bool) :=
        Finset.univ.filter fun e ↦ (∑ j, d j ^ 2) / 2 ≤ (signedSum d e) ^ 2
      let B : Finset (Fin N → Bool) := Finset.univ.filter fun e ↦ 2 * r < |S e ω|
      have hcardA : ((1 / 12 : ℝ) * (2 : ℝ) ^ N) ≤ (A.card : ℝ) := card_signedSum_sq_ge d
      have hsub : A ⊆ B := by
        intro e he
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        have hQeq : Q ω = ∑ j, d j ^ 2 := rfl
        have hSeq : S e ω = signedSum d e := rfl
        have hsqlt : (2 * r) ^ 2 < (S e ω) ^ 2 := by
          have h1 : (2 * r) ^ 2 < (∑ j, d j ^ 2) / 2 := by
            have h2 : 4 * r ^ 2 < (∑ j, d j ^ 2) / 2 := by
              rw [← hQeq]
              nlinarith
            nlinarith
          rw [hSeq]
          linarith
        have hnorm : |2 * r| < |S e ω| := by
          rw [← sq_lt_sq]
          simpa [sq_abs] using hsqlt
        rwa [abs_of_pos (by positivity : 0 < 2 * r)] at hnorm
      have hcardB : ((1 / 12 : ℝ) * (2 : ℝ) ^ N) ≤ (B.card : ℝ) :=
        hcardA.trans (by exact_mod_cast Finset.card_le_card hsub)
      have hsum_eq : (∑ e : Fin N → Bool, (if 2 * r < |S e ω| then (1 : ℝ) else 0)) = (B.card : ℝ) := by
        simp [B, Finset.sum_boole]
      rw [hsum_eq]
      have h2pos : 0 < (2 : ℝ) ^ N := by positivity
      calc
        (1 / 12 : ℝ) = (1 / 12 : ℝ) * ((2 : ℝ) ^ N / (2 : ℝ) ^ N) := by field_simp
        _ = ((1 / 12 : ℝ) * (2 : ℝ) ^ N) / (2 : ℝ) ^ N := by ring
        _ ≤ (B.card : ℝ) / (2 : ℝ) ^ N := by gcongr
        _ = (1 / (2 : ℝ) ^ N) * (B.card : ℝ) := by ring
    · simp only [hω, ite_false, mul_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ ↦ by split_ifs <;> norm_num)
  have hpoint_enn : ∀ ω, ENNReal.ofReal (1 / 12) * (if 8 * r ^ 2 < Q ω then (1 : ENNReal) else 0) ≤
      ENNReal.ofReal (1 / (2 : ℝ) ^ N) *
        ∑ e : Fin N → Bool, (if 2 * r < |S e ω| then (1 : ENNReal) else 0) := by
    intro ω
    have hL : ENNReal.ofReal ((1 / 12 : ℝ) * (if 8 * r ^ 2 < Q ω then (1 : ℝ) else 0)) =
        ENNReal.ofReal (1 / 12) * (if 8 * r ^ 2 < Q ω then (1 : ENNReal) else 0) := by
      rw [ENNReal.ofReal_mul (by norm_num)]
      by_cases hω : 8 * r ^ 2 < Q ω
      · simp [hω]
      · simp [hω]
    have hR : ENNReal.ofReal ((1 / (2 : ℝ) ^ N) *
        ∑ e : Fin N → Bool, (if 2 * r < |S e ω| then (1 : ℝ) else 0)) =
        ENNReal.ofReal (1 / (2 : ℝ) ^ N) *
          ∑ e : Fin N → Bool, (if 2 * r < |S e ω| then (1 : ENNReal) else 0) := by
      rw [ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ by split_ifs <;> norm_num)]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> simp
    have h := ENNReal.ofReal_le_ofReal (hpoint ω)
    rwa [hL, hR] at h
  have hint_le : ∫⁻ ω, ENNReal.ofReal (1 / 12) * (if 8 * r ^ 2 < Q ω then (1 : ENNReal) else 0) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (1 / (2 : ℝ) ^ N) *
          ∑ e : Fin N → Bool, (if 2 * r < |S e ω| then (1 : ENNReal) else 0) ∂P :=
    lintegral_mono hpoint_enn
  have hsetQ : MeasurableSet {ω | 8 * r ^ 2 < Q ω} :=
    measurableSet_lt measurable_const hQmeas
  have hLlin : ∫⁻ ω, ENNReal.ofReal (1 / 12) * (if 8 * r ^ 2 < Q ω then (1 : ENNReal) else 0) ∂P
      = ENNReal.ofReal (1 / 12) * P {ω | 8 * r ^ 2 < Q ω} := by
    have hmeas_ind : Measurable (fun ω : Ω ↦ if 8 * r ^ 2 < Q ω then (1 : ENNReal) else 0) :=
      Measurable.ite hsetQ measurable_const measurable_const
    rw [lintegral_const_mul (ENNReal.ofReal (1 / 12)) hmeas_ind]
    congr 1
    rw [show (fun ω : Ω ↦ if 8 * r ^ 2 < Q ω then (1 : ENNReal) else 0) =
        {ω | 8 * r ^ 2 < Q ω}.indicator (1 : Ω → ENNReal) by
      funext ω
      by_cases hω : 8 * r ^ 2 < Q ω
      · simp [hω]
      · simp [hω]]
    exact lintegral_indicator_one hsetQ
  have hRmeas : Measurable (fun ω : Ω ↦
      ∑ e : Fin N → Bool, (if 2 * r < |S e ω| then (1 : ENNReal) else 0)) := by
    refine Finset.measurable_sum _ fun e _ ↦ ?_
    exact Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hSmeas e))) measurable_const measurable_const
  have hRlin : ∫⁻ ω, ENNReal.ofReal (1 / (2 : ℝ) ^ N) *
        ∑ e : Fin N → Bool, (if 2 * r < |S e ω| then (1 : ENNReal) else 0) ∂P
      = ENNReal.ofReal (1 / (2 : ℝ) ^ N) *
        ∑ e : Fin N → Bool, P {ω | 2 * r < |S e ω|} := by
    rw [lintegral_const_mul (ENNReal.ofReal (1 / (2 : ℝ) ^ N)) hRmeas]
    congr 1
    rw [lintegral_finsetSum Finset.univ]
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [show (fun ω ↦ if 2 * r < |S e ω| then (1 : ENNReal) else 0) =
          {ω | 2 * r < |S e ω|}.indicator (1 : Ω → ENNReal) by
        funext ω; by_cases hω : 2 * r < |S e ω| <;> simp [hω]]
      exact lintegral_indicator_one (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hSmeas e)))
    · intro e _
      exact Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hSmeas e))) measurable_const measurable_const
  rw [hLlin, hRlin] at hint_le
  have hsum_bound : (∑ e : Fin N → Bool, P {ω | 2 * r < |S e ω|}) ≤
      (2 : ENNReal) ^ N * (2 * φ) := by
    calc
      (∑ e : Fin N → Bool, P {ω | 2 * r < |S e ω|})
          ≤ ∑ _e : Fin N → Bool, (2 * φ) := Finset.sum_le_sum fun e _ ↦ hsign e
      _ = (Fintype.card (Fin N → Bool) : ENNReal) * (2 * φ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (2 : ENNReal) ^ N * (2 * φ) := by simp
  have hmul := mul_le_mul_of_nonneg_left hsum_bound (by positivity : (0 : ENNReal) ≤ ENNReal.ofReal (1 / (2 : ℝ) ^ N))
  rw [← mul_assoc, ofReal_inv_two_pow_mul_two_pow, one_mul] at hmul
  have hfinal : ENNReal.ofReal (1 / 12) * P {ω | 8 * r ^ 2 < Q ω} ≤ 2 * φ := hint_le.trans hmul
  have hmul12 := mul_le_mul_of_nonneg_left hfinal (by positivity : (0 : ENNReal) ≤ 12)
  rw [← mul_assoc] at hmul12
  have h12 : (12 : ENNReal) * ENNReal.ofReal (1 / 12) = 1 := by
    rw [show (12 : ENNReal) = ENNReal.ofReal (12 : ℝ) by norm_num]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 12)]
    norm_num
  rw [h12, one_mul] at hmul12
  have hmul12' : P {ω | 8 * r ^ 2 < Q ω} ≤ 12 * (2 * φ) := hmul12
  have hfin : (12 : ENNReal) * (2 * φ) = 24 * φ := by ring
  rw [hfin] at hmul12'
  simpa only [Q] using hmul12'

/-! ### Independent selections -/

private lemma integral_indicator_lt_unitInterval {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ∫ t : I, (if (t : ℝ) < h then (1 : ℝ) else 0) ∂volume = h := by
  let hI : I := ⟨h, h0, h1⟩
  have hset : {t : I | (t : ℝ) < h} = Set.Iio hI := rfl
  have hmeas : MeasurableSet {t : I | (t : ℝ) < h} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  have hfun : (fun t : I ↦ if (t : ℝ) < h then (1 : ℝ) else 0) =
      {t : I | (t : ℝ) < h}.indicator (1 : I → ℝ) := by
    funext t
    by_cases ht : (t : ℝ) < h <;> simp [ht]
  rw [hfun, integral_indicator_one hmeas, Measure.real, hset, unitInterval.volume_Iio hI]
  simp [hI, h0]

private lemma integral_sq_indicator_sub_unitInterval {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ∫ t : I, ((if (t : ℝ) < h then (1 : ℝ) else 0) - h) ^ 2 ∂volume = h * (1 - h) := by
  have hmeas : MeasurableSet {t : I | (t : ℝ) < h} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  have hpt : (fun t : I ↦ ((if (t : ℝ) < h then (1 : ℝ) else 0) - h) ^ 2) =
      fun t : I ↦ (1 - 2 * h) * (if (t : ℝ) < h then (1 : ℝ) else 0) + h ^ 2 := by
    funext t
    by_cases ht : (t : ℝ) < h
    · simp only [ht, ite_true]; ring
    · simp only [ht, ite_false]; ring
  rw [hpt]
  have hint1 : Integrable (fun t : I ↦ (if (t : ℝ) < h then (1 : ℝ) else 0)) volume := by
    rw [show (fun t : I ↦ if (t : ℝ) < h then (1 : ℝ) else 0) =
        {t : I | (t : ℝ) < h}.indicator (1 : I → ℝ) by
      funext t; by_cases ht : (t : ℝ) < h <;> simp [ht]]
    exact (integrable_const (1 : ℝ)).indicator hmeas
  rw [integral_add ((hint1.const_mul (1 - 2 * h))) (integrable_const _)]
  rw [integral_const_mul, integral_indicator_lt_unitInterval h0 h1]
  rw [integral_const]
  simp [Measure.real]
  ring

/-- The indicator of `{t < h}` minus `h`, on `[0, 1]`. For `h ∈ [0, 1]` it is centered under
Lebesgue measure. -/
noncomputable def centeredIndicator (h : ℝ) (t : I) : ℝ :=
  (if (t : ℝ) < h then (1 : ℝ) else 0) - h

private lemma measurable_centeredIndicator (h : ℝ) : Measurable (centeredIndicator h) := by
  unfold centeredIndicator
  exact (Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
    measurable_const measurable_const).sub measurable_const

private lemma integral_centeredIndicator {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ∫ t : I, centeredIndicator h t ∂volume = 0 := by
  let hI : I := ⟨h, h0, h1⟩
  have hset : {t : I | (t : ℝ) < h} = Set.Iio hI := rfl
  have hmeas : MeasurableSet {t : I | (t : ℝ) < h} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  have hfun : (fun t : I ↦ centeredIndicator h t) =
      fun t : I ↦ {t : I | (t : ℝ) < h}.indicator (1 : I → ℝ) t - h := by
    funext t
    by_cases ht : (t : ℝ) < h <;> simp [centeredIndicator, ht]
  rw [hfun, integral_sub]
  · rw [integral_indicator_one hmeas, Measure.real, hset, unitInterval.volume_Iio hI]
    rw [integral_const, Measure.real]
    simp only [measure_univ, ENNReal.toReal_one]
    rw [show (hI : ℝ) = h from rfl, ENNReal.toReal_ofReal h0]
    ring
  · exact (integrable_const (1 : ℝ)).indicator hmeas
  · exact integrable_const h

private lemma integral_centeredIndicator_sq {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ∫ t : I, centeredIndicator h t * centeredIndicator h t ∂volume = h * (1 - h) := by
  simpa [centeredIndicator, sq] using integral_sq_indicator_sub_unitInterval h0 h1

private lemma abs_centeredIndicator_le_one {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (t : I) :
    |centeredIndicator h t| ≤ 1 := by
  unfold centeredIndicator
  by_cases ht : (t : ℝ) < h
  · simp only [ht, ite_true]
    rw [abs_le]
    constructor <;> linarith
  · simp only [ht, ite_false]
    rw [abs_le]
    constructor <;> linarith

private lemma integrable_centeredIndicator_mul_comp {N : ℕ} {h0 h1 : ℝ} (j k : Fin N)
    (h00 : 0 ≤ h0) (h01 : h0 ≤ 1) (h10 : 0 ≤ h1) (h11 : h1 ≤ 1) :
    Integrable (fun u : Fin N → I ↦
      centeredIndicator h0 (u j) * centeredIndicator h1 (u k))
      (Measure.pi fun _ : Fin N ↦ (volume : Measure I)) := by
  refine Integrable.of_bound ?_ 1 (.of_forall fun u ↦ ?_)
  · exact (((measurable_centeredIndicator h0).comp (measurable_pi_apply j)).mul
      ((measurable_centeredIndicator h1).comp (measurable_pi_apply k))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    have hj := abs_centeredIndicator_le_one h00 h01 (u j)
    have hk := abs_centeredIndicator_le_one h10 h11 (u k)
    have hj0 : 0 ≤ |centeredIndicator h0 (u j)| := abs_nonneg _
    have hk0 : 0 ≤ |centeredIndicator h1 (u k)| := abs_nonneg _
    nlinarith

private lemma integral_offdiag_eq_zero {N : ℕ} {j k : Fin N} (hjk : j ≠ k) {h1 h2 : ℝ}
    (h10 : 0 ≤ h1) (h11 : h1 ≤ 1) (h20 : 0 ≤ h2) (h21 : h2 ≤ 1) :
    ∫ u : Fin N → I, centeredIndicator h1 (u j) * centeredIndicator h2 (u k) ∂
      (Measure.pi fun _ : Fin N ↦ (volume : Measure I)) = 0 := by
  let ν : Measure (Fin N → I) := Measure.pi fun _ : Fin N ↦ (volume : Measure I)
  have hIndep : iIndepFun (fun (j : Fin N) (u : Fin N → I) ↦ u j) ν :=
    iIndepFun_pi (μ := fun _ : Fin N ↦ (volume : Measure I))
      (X := fun _ : Fin N ↦ (id : I → I)) (fun _ ↦ aemeasurable_id)
  have hIndep2 : IndepFun (fun u : Fin N → I ↦ u j) (fun u : Fin N → I ↦ u k) ν :=
    hIndep.indepFun hjk
  have hcomp : IndepFun (fun u : Fin N → I ↦ centeredIndicator h1 (u j))
      (fun u : Fin N → I ↦ centeredIndicator h2 (u k)) ν :=
    hIndep2.comp (measurable_centeredIndicator h1) (measurable_centeredIndicator h2)
  have hint := hcomp.integral_mul_eq_mul_integral
    ((measurable_centeredIndicator h1).comp (measurable_pi_apply j)).aestronglyMeasurable
    ((measurable_centeredIndicator h2).comp (measurable_pi_apply k)).aestronglyMeasurable
  change ∫ u : Fin N → I, centeredIndicator h1 (u j) * centeredIndicator h2 (u k) ∂ν = 0
  simp only [Pi.mul_apply] at hint
  rw [hint]
  have h1z : ∫ u : Fin N → I, centeredIndicator h1 (u j) ∂ν = 0 :=
    (integral_comp_eval (μ := fun _ : Fin N ↦ (volume : Measure I)) (i := j)
      (measurable_centeredIndicator h1).aestronglyMeasurable).trans (integral_centeredIndicator h10 h11)
  have h2z : ∫ u : Fin N → I, centeredIndicator h2 (u k) ∂ν = 0 :=
    (integral_comp_eval (μ := fun _ : Fin N ↦ (volume : Measure I)) (i := k)
      (measurable_centeredIndicator h2).aestronglyMeasurable).trans (integral_centeredIndicator h20 h21)
  rw [h1z, h2z, mul_zero]

private lemma integral_sq_sum_centeredIndicator {N : ℕ} {h d : Fin N → ℝ}
    (h0 : ∀ j, 0 ≤ h j) (h1 : ∀ j, h j ≤ 1) :
    ∫ u : Fin N → I, (∑ j, centeredIndicator (h j) (u j) * d j) ^ 2 ∂
      (Measure.pi fun _ : Fin N ↦ (volume : Measure I)) =
      ∑ j, (h j * (1 - h j)) * (d j) ^ 2 := by
  let ν : Measure (Fin N → I) := Measure.pi fun _ : Fin N ↦ (volume : Measure I)
  have hsq : (fun u : Fin N → I ↦ (∑ j, centeredIndicator (h j) (u j) * d j) ^ 2)
      = fun u : Fin N → I ↦ ∑ j : Fin N, ∑ k : Fin N,
          (centeredIndicator (h j) (u j) * centeredIndicator (h k) (u k)) * (d j * d k) := by
    funext u
    rw [sq, Finset.sum_mul_sum Finset.univ Finset.univ]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hint : ∀ j k : Fin N, Integrable (fun u : Fin N → I ↦
      (centeredIndicator (h j) (u j) * centeredIndicator (h k) (u k)) * (d j * d k)) ν := by
    intro j k
    exact (integrable_centeredIndicator_mul_comp j k (h0 j) (h1 j) (h0 k) (h1 k)).mul_const (d j * d k)
  have hinner_int : ∀ j : Fin N, Integrable (fun u : Fin N → I ↦
      ∑ k : Fin N, (centeredIndicator (h j) (u j) * centeredIndicator (h k) (u k)) * (d j * d k)) ν := by
    intro j
    exact integrable_finsetSum Finset.univ fun k _ ↦ hint j k
  rw [hsq]
  rw [integral_finsetSum Finset.univ (fun j _ ↦ hinner_int j)]
  have hpair : ∀ j k : Fin N,
      ∫ u : Fin N → I,
        (centeredIndicator (h j) (u j) * centeredIndicator (h k) (u k)) * (d j * d k) ∂ν
        = if j = k then (h j * (1 - h j)) * (d j) ^ 2 else 0 := by
    intro j k
    rw [integral_mul_const]
    by_cases hjk : j = k
    · subst hjk
      simp only [ite_true]
      have hcomp : (fun u : Fin N → I ↦
          centeredIndicator (h j) (u j) * centeredIndicator (h j) (u j))
          = fun u : Fin N → I ↦
            (fun t : I ↦ centeredIndicator (h j) t * centeredIndicator (h j) t) (u j) := rfl
      have hν : ν = Measure.pi fun _ : Fin N ↦ (volume : Measure I) := rfl
      rw [hν, hcomp]
      have hval : (∫ u : Fin N → I,
          (fun t : I ↦ centeredIndicator (h j) t * centeredIndicator (h j) t) (u j)
          ∂(Measure.pi fun _ : Fin N ↦ (volume : Measure I))) = h j * (1 - h j) := by
        have heval := integral_comp_eval (μ := fun _ : Fin N ↦ (volume : Measure I)) (i := j)
          (f := fun t : I ↦ centeredIndicator (h j) t * centeredIndicator (h j) t)
          ((measurable_centeredIndicator (h j)).mul (measurable_centeredIndicator (h j))).aestronglyMeasurable
        rw [heval, integral_centeredIndicator_sq (h0 j) (h1 j)]
      rw [hval]
      ring
    · simp only [hjk, ite_false]
      rw [integral_offdiag_eq_zero hjk (h0 j) (h1 j) (h0 k) (h1 k)]
      ring
  have hstep : ∀ j : Fin N,
      ∫ u : Fin N → I, ∑ k : Fin N,
        (centeredIndicator (h j) (u j) * centeredIndicator (h k) (u k)) * (d j * d k) ∂ν
        = ∑ k : Fin N, (if j = k then (h j * (1 - h j)) * (d j) ^ 2 else 0) := by
    intro j
    rw [integral_finsetSum Finset.univ (fun k _ ↦ hint j k)]
    exact Finset.sum_congr rfl fun k _ ↦ hpair j k
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hstep j]
  rw [Finset.sum_ite_eq]
  simp

/-- Chebyshev's inequality for a real function, with the second moment written as a Lebesgue
integral. -/
theorem measure_lt_abs_le_inv_sq_mul_lintegral {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {f : α → ℝ} (hf : Measurable f) {r : ℝ} (hr : 0 < r) :
    μ {x | r < |f x|} ≤ ENNReal.ofReal (1 / r ^ 2) *
      ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂μ := by
  have hsub : {x | r < |f x|} ⊆ {x | ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal ((f x) ^ 2)} := fun x hx ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs (f x)]
    exact pow_le_pow_left₀ hr.le (le_of_lt hx) 2
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div (hf.pow_const 2).ennreal_ofReal.aemeasurable
    (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).trans_eq ?_)
  rw [ENNReal.div_eq_inv_mul, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]

private lemma integrable_sq_sum_centeredIndicator {N : ℕ} {h d : Fin N → ℝ}
    (h0 : ∀ j, 0 ≤ h j) (h1 : ∀ j, h j ≤ 1) :
    Integrable (fun u : Fin N → I ↦ (∑ j, centeredIndicator (h j) (u j) * d j) ^ 2)
      (Measure.pi fun _ : Fin N ↦ (volume : Measure I)) := by
  refine Integrable.of_bound ?_ ((∑ j, |d j|) ^ 2) (.of_forall fun u ↦ ?_)
  · exact ((Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_centeredIndicator (h j)).comp (measurable_pi_apply j)).mul_const (d j)).pow_const 2).aestronglyMeasurable
  · have hsum_abs : |∑ j, centeredIndicator (h j) (u j) * d j| ≤ ∑ j, |d j| := by
      calc
        |∑ j, centeredIndicator (h j) (u j) * d j| ≤ ∑ j, |centeredIndicator (h j) (u j) * d j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |centeredIndicator (h j) (u j)| * |d j| := by
          refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        _ ≤ ∑ j, 1 * |d j| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          gcongr
          exact abs_centeredIndicator_le_one (h0 j) (h1 j) (u j)
        _ = ∑ j, |d j| := by simp
    calc
      ‖(∑ j, centeredIndicator (h j) (u j) * d j) ^ 2‖
          = |∑ j, centeredIndicator (h j) (u j) * d j| ^ 2 := by
            rw [Real.norm_eq_abs, abs_pow]
      _ ≤ (∑ j, |d j|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2

/-- The second moment of a linear combination of the independent centered variables
`centeredIndicator (h j) (u j)`. -/
theorem lintegral_ofReal_sq_sum_centeredIndicator {N : ℕ} {h d : Fin N → ℝ}
    (h0 : ∀ j, 0 ≤ h j) (h1 : ∀ j, h j ≤ 1) :
    ∫⁻ u : Fin N → I, ENNReal.ofReal ((∑ j, centeredIndicator (h j) (u j) * d j) ^ 2)
        ∂(Measure.pi fun _ : Fin N ↦ (volume : Measure I))
      = ENNReal.ofReal (∑ j, (h j * (1 - h j)) * (d j) ^ 2) := by
  have hint := integrable_sq_sum_centeredIndicator (h := h) (d := d) h0 h1
  have hnn : 0 ≤ᵐ[Measure.pi fun _ : Fin N ↦ (volume : Measure I)]
      (fun u : Fin N → I ↦ (∑ j, centeredIndicator (h j) (u j) * d j) ^ 2) :=
    .of_forall fun u ↦ sq_nonneg _
  have hlin := (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
  rw [hlin, integral_sq_sum_centeredIndicator (h := h) (d := d) h0 h1]

end Kallenberg.Internal.StochasticIntegrators
