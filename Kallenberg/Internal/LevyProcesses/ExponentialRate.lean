/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LevyProcesses.NonnegativeOrthant
public import Kallenberg.Internal.LevyProcesses.RationalTimes

/-! # Multiplicative functions on the half-line

`exists_rate_of_multiplicative_continuous`: a function `g ≤ 1` on `[0, ∞)` with
`g (s + t) = g s * g t` which tends to `1` at `0` is `t ↦ exp (-q t)` for some `q ≥ 0`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.LevyProcesses

section Exponential

/-- A function `g ≤ 1` on `[0, ∞)` with `g 0 = 1` and `g (s + t) = g s * g t` for `s, t > 0`, which
tends to `1` at `0`, is `t ↦ exp (-q t)` for some `q ≥ 0`. -/
lemma exists_rate_of_multiplicative_continuous
    (g : ℝ≥0 → ℝ) (hg0 : g 0 = 1) (hgle : ∀ t, g t ≤ 1)
    (hmul : ∀ s t : ℝ≥0, 0 < s → 0 < t → g (s + t) = g s * g t)
    (hcont : Tendsto g (𝓝[>] 0) (𝓝 1)) :
    ∃ q : ℝ≥0, ∀ t : ℝ≥0, 0 < t → g t = Real.exp (-(q : ℝ) * (t : ℝ)) := by
  have hsmall : ∀ᶠ s in (𝓝[>] (0 : ℝ≥0)), (1 / 2 : ℝ) < g s :=
    (tendsto_order.1 hcont).1 (1 / 2) (by norm_num)
  obtain ⟨δ, hδ, hδsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hsmall
  have hδpos : 0 < δ := hδ
  have hδg : ∀ s : ℝ≥0, 0 < s → s < δ → (1 / 2 : ℝ) < g s :=
    fun s hs hlt => hδsub ⟨hs, hlt⟩
  have hpos : ∀ t : ℝ≥0, 0 < t → 0 < g t := by
    intro t ht
    have harch : ∃ n : ℕ, 0 < n ∧ t < (n : ℝ≥0) * δ := by
      obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / (δ : ℝ))
      have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδpos
      have hN' : (t : ℝ) < ((N + 1 : ℕ) : ℝ) * (δ : ℝ) := by
        have h1 : (t : ℝ) / (δ : ℝ) < ((N + 1 : ℕ) : ℝ) := by
          push_cast
          linarith
        rw [div_lt_iff₀ hδR] at h1
        linarith
      refine ⟨N + 1, Nat.succ_pos N, ?_⟩
      exact_mod_cast hN'
    obtain ⟨n, hnpos, htn⟩ := harch
    let s : ℝ≥0 := t * (n : ℝ≥0)⁻¹
    have hn0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hnpos
    have hns : (n : ℝ≥0) * s = t := by
      simp only [s]
      rw [mul_left_comm, mul_inv_cancel₀ hn0, mul_one]
    have hnslt : (n : ℝ≥0) * s < (n : ℝ≥0) * δ := by rw [hns]; exact htn
    have hnpos' : (0 : ℝ≥0) < (n : ℝ≥0) := by exact_mod_cast hnpos
    have hsδ : s < δ := lt_of_mul_lt_mul_left hnslt hnpos'.le
    have hs0 : 0 < s := by
      have : 0 < (n : ℝ≥0) * s := by rw [hns]; exact ht
      exact pos_of_mul_pos_right this zero_le
    have hpow : ∀ (k : ℕ) (s : ℝ≥0), 0 < s → g ((k : ℝ≥0) * s) = (g s) ^ k := by
      intro k
      induction k with
      | zero => intro s _; simp [hg0]
      | succ k ih =>
          intro s hs
          cases k with
          | zero => simp
          | succ m =>
              have h1 : (0 : ℝ≥0) < ((m + 1 : ℕ) : ℝ≥0) * s :=
                mul_pos (by exact_mod_cast Nat.succ_pos m) hs
              have hcast : (((m + 2 : ℕ) : ℝ≥0) * s) = (((m + 1 : ℕ) : ℝ≥0) * s) + s := by
                push_cast; ring
              rw [hcast, hmul _ _ h1 hs, ih s hs]
              ring
    have hgs : 0 < g s := by linarith [hδg s hs0 hsδ]
    calc g t = g ((n : ℝ≥0) * s) := by rw [hns]
      _ = (g s) ^ n := hpow n s hs0
      _ > 0 := pow_pos hgs n
  let h : ℝ≥0 → ℝ := fun t => -Real.log (g t)
  have h0 : h 0 = 0 := by simp [h, hg0]
  have hnonneg : ∀ t : ℝ≥0, 0 < t → 0 ≤ h t := by
    intro t ht
    have hlog : Real.log (g t) ≤ 0 := Real.log_nonpos (hpos t ht).le (hgle t)
    exact neg_nonneg.mpr hlog
  have hadd : ∀ s t : ℝ≥0, 0 < s → 0 < t → h (s + t) = h s + h t := by
    intro s t hs ht
    have h1 := hpos s hs
    have h2 := hpos t ht
    simp only [h, hmul s t hs ht, Real.log_mul (ne_of_gt h1) (ne_of_gt h2)]
    ring
  have hmono : ∀ s t : ℝ≥0, 0 < s → s ≤ t → h s ≤ h t := by
    intro s t hs hst
    rcases lt_or_eq_of_le hst with hlt | rfl
    · have hts : 0 < t - s := tsub_pos_iff_lt.mpr hlt
      have ht' : t = s + (t - s) := (add_tsub_cancel_of_le hst).symm
      rw [ht', hadd s (t - s) hs hts]
      linarith [hnonneg (t - s) hts]
    · exact le_rfl
  have hnat : ∀ (n : ℕ) (s : ℝ≥0), 0 < s → h ((n : ℝ≥0) * s) = (n : ℝ) * h s := by
    intro n
    induction n with
    | zero => intro s _; simp [h0]
    | succ n ih =>
        intro s hs
        cases n with
        | zero => simp
        | succ m =>
            have h1 : (0 : ℝ≥0) < ((m + 1 : ℕ) : ℝ≥0) * s :=
              mul_pos (by exact_mod_cast Nat.succ_pos m) hs
            have hcast : (((m + 2 : ℕ) : ℝ≥0) * s) = (((m + 1 : ℕ) : ℝ≥0) * s) + s := by
              push_cast; ring
            rw [hcast, hadd _ _ h1 hs, ih s hs]
            push_cast; ring
  have hrat : ∀ q : ℚ≥0, h (q : ℝ≥0) = (q : ℝ) * h 1 := by
    intro q
    rcases eq_or_lt_of_le (zero_le : (0 : ℚ≥0) ≤ q) with hq0 | hqpos
    · have hq : (q : ℝ≥0) = 0 := by exact_mod_cast hq0.symm
      have hqR : (q : ℝ) = 0 := by exact_mod_cast hq0.symm
      rw [hq, h0, hqR, zero_mul]
    · have hnumpos : 0 < q.num := by
        rcases Nat.eq_zero_or_pos q.num with hnum | hnum
        · exfalso
          have hqz : q = 0 := by
            rw [← q.num_divNat_den, hnum]
            have h0d : NNRat.divNat 0 q.den = NNRat.divNat 0 1 := by
              rw [NNRat.divNat_inj q.den_ne_zero Nat.one_ne_zero]; simp
            rw [h0d, ← NNRat.natCast_eq_divNat 0]
            simp
          exact ne_of_gt hqpos hqz
        · exact hnum
      have hdenpos : 0 < q.den := NNRat.den_pos q
      have hden0 : (q.den : ℝ≥0) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hdenpos
      have hinv_pos : 0 < (q.den : ℝ≥0)⁻¹ := inv_pos.mpr (by exact_mod_cast hdenpos)
      have hinv : h ((q.den : ℝ≥0)⁻¹) = h 1 / (q.den : ℝ) := by
        have hrec : h 1 = (q.den : ℝ) * h ((q.den : ℝ≥0)⁻¹) := by
          have h1 := hnat q.den ((q.den : ℝ≥0)⁻¹) hinv_pos
          rw [mul_inv_cancel₀ hden0] at h1
          exact h1
        rw [hrec]
        field_simp
      have hsplit : (q : ℝ≥0) = (q.num : ℝ≥0) * (q.den : ℝ≥0)⁻¹ := nnratCast_eq_mul_inv q
      have hsplitR : (q : ℝ) = (q.num : ℝ) * (q.den : ℝ)⁻¹ := by
        rw [NNRat.cast_def, div_eq_mul_inv]
      rw [hsplit, hnat q.num _ hinv_pos, hinv, hsplitR]
      ring
  have hq_nonneg : 0 ≤ h 1 := hnonneg 1 (by norm_num)
  have hlin : ∀ t : ℝ≥0, 0 < t → h t = (t : ℝ) * h 1 := by
    intro t ht
    have approx : ∀ ε : ℝ, 0 < ε → ∃ aq bq : ℚ≥0,
        (t : ℝ) - ε < (aq : ℝ) ∧ (aq : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (bq : ℝ) ∧
          (bq : ℝ) < (t : ℝ) + ε := by
      intro ε hε
      obtain ⟨r1, hr1a, hr1b⟩ := exists_rat_btwn (show (t : ℝ) - ε < (t : ℝ) by linarith)
      obtain ⟨r2, hr2a, hr2b⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + ε by linarith)
      have hr2pos : (0 : ℝ) < (r2 : ℝ) := by
        have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
        have : (t : ℝ) < (r2 : ℝ) := by exact_mod_cast hr2a
        linarith
      let aq : ℚ≥0 := ⟨max r1 0, le_max_right r1 0⟩
      let bq : ℚ≥0 := ⟨max r2 0, le_max_right r2 0⟩
      have haqR : (aq : ℝ) = max (r1 : ℝ) 0 := by
        rw [show (aq : ℝ) = ((max r1 0 : ℚ) : ℝ) by simp [aq]]
        rw [Rat.cast_max (K := ℝ) r1 0]
        simp
      have hbqR : (bq : ℝ) = max (r2 : ℝ) 0 := by
        rw [show (bq : ℝ) = ((max r2 0 : ℚ) : ℝ) by simp [bq]]
        rw [Rat.cast_max (K := ℝ) r2 0]
        simp
      refine ⟨aq, bq, ?_, ?_, ?_, ?_⟩
      · rw [haqR]
        have h1 : (r1 : ℝ) < (t : ℝ) := by exact_mod_cast hr1b
        have h2 : (t : ℝ) - ε < (r1 : ℝ) := by exact_mod_cast hr1a
        rcases le_total (0 : ℝ) (r1 : ℝ) with h | h
        · rw [max_eq_left h]; linarith
        · rw [max_eq_right h]; linarith [ht]
      · rw [haqR, max_le_iff]
        have h1 : (r1 : ℝ) < (t : ℝ) := by exact_mod_cast hr1b
        exact ⟨h1.le, ht.le⟩
      · rw [hbqR, max_eq_left hr2pos.le]
        have h1 : (t : ℝ) ≤ (r2 : ℝ) := by exact_mod_cast hr2a.le
        exact h1
      · rw [hbqR, max_eq_left hr2pos.le]
        have h1 : (r2 : ℝ) < (t : ℝ) + ε := by exact_mod_cast hr2b
        exact h1
    have hbnd : ∀ ε : ℝ, 0 < ε → (t : ℝ) * h 1 - ε * h 1 ≤ h t ∧
        h t ≤ (t : ℝ) * h 1 + ε * h 1 := by
      intro ε hε
      obtain ⟨aq, bq, ha1, ha2, hb1, hb2⟩ := approx ε hε
      have hh_a : h (aq : ℝ≥0) = (aq : ℝ) * h 1 := hrat aq
      have hh_b : h (bq : ℝ≥0) = (bq : ℝ) * h 1 := hrat bq
      have h_le_a : h (aq : ℝ≥0) ≤ h t := by
        rcases eq_or_lt_of_le (zero_le : (0 : ℚ≥0) ≤ aq) with hq0 | hqpos
        · have haq : (aq : ℝ≥0) = 0 := by exact_mod_cast hq0.symm
          rw [haq, h0]
          exact hnonneg t ht
        · exact hmono (aq : ℝ≥0) t (by exact_mod_cast hqpos) (by exact_mod_cast ha2)
      have h_le_b : h t ≤ h (bq : ℝ≥0) := by
        have hbpos : (0 : ℝ≥0) < (bq : ℝ≥0) := by
          have : (0 : ℝ) < (bq : ℝ) := lt_of_lt_of_le ht hb1
          exact_mod_cast this
        exact hmono t (bq : ℝ≥0) ht (by exact_mod_cast hb1)
      constructor
      · calc (t : ℝ) * h 1 - ε * h 1 = ((t : ℝ) - ε) * h 1 := by ring
          _ ≤ (aq : ℝ) * h 1 :=
              mul_le_mul_of_nonneg_right ha1.le hq_nonneg
          _ = h (aq : ℝ≥0) := hh_a.symm
          _ ≤ h t := h_le_a
      · calc h t ≤ h (bq : ℝ≥0) := h_le_b
          _ = (bq : ℝ) * h 1 := hh_b
          _ ≤ ((t : ℝ) + ε) * h 1 :=
              mul_le_mul_of_nonneg_right hb2.le hq_nonneg
          _ = (t : ℝ) * h 1 + ε * h 1 := by ring
    rcases eq_or_lt_of_le hq_nonneg with hq0 | hqpos
    · have hq0' : h 1 = 0 := hq0.symm
      have hupper : h t ≤ 0 := by
        have hb := (hbnd 1 one_pos).2
        simpa [hq0'] using hb
      have hlower : 0 ≤ h t := hnonneg t ht
      rw [hq0', mul_zero]
      exact le_antisymm hupper hlower
    · apply le_antisymm
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        have hδ : 0 < ε / h 1 := div_pos hε hqpos
        have hb := (hbnd (ε / h 1) hδ).2
        have hcalc : (t : ℝ) * h 1 + (ε / h 1) * h 1 = (t : ℝ) * h 1 + ε := by
          field_simp
        linarith [hb, hcalc]
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        have hδ : 0 < ε / h 1 := div_pos hε hqpos
        have ha := (hbnd (ε / h 1) hδ).1
        have hcalc : (t : ℝ) * h 1 - (ε / h 1) * h 1 = (t : ℝ) * h 1 - ε := by
          field_simp
        linarith [ha, hcalc]
  let q : ℝ≥0 := ⟨h 1, hq_nonneg⟩
  refine ⟨q, fun t ht => ?_⟩
  have hlin_t := hlin t ht
  have hlog : Real.log (g t) = - (t : ℝ) * h 1 := by
    have : h t = -Real.log (g t) := rfl
    linarith
  have hgt : 0 < g t := hpos t ht
  have hexp : g t = Real.exp (Real.log (g t)) := (Real.exp_log hgt).symm
  rw [hexp, hlog]
  congr 1
  have hqval : (q : ℝ) = h 1 := rfl
  rw [hqval]
  ring

end Exponential

end Kallenberg.Internal.LevyProcesses
