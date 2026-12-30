/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.PositiveOperatorLp

/-! # Auxiliary results ([kallenberg2021], 26.6: the filling operator)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.RatioErgodic`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

section FillingOperator

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S} {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}

/-- [kallenberg2021], Lemma 26.6: for `h` in `L¹` and `n ≥ 1`, `F^{n-1} h ≥ 0` almost everywhere on
the set where `M_n h > 0`, where `F` is the filling operator. Only the positivity of `T` is needed.
-/
theorem ae_fillingOperator_iterate_nonneg (hT : ∀ f, 0 ≤ f → 0 ≤ T f) (h : Lp ℝ 1 μ) (n : ℕ) :
    ∀ᵐ s ∂μ, 0 < maximalPartialSum T n h s → 0 ≤ ((fillingOperator T)^[n - 1] h : Lp ℝ 1 μ) s := by
  let F := fillingOperator T
  let x : ℕ → Lp ℝ 1 μ := fun j => F^[j] h
  let a : ℕ → Lp ℝ 1 μ := fun j => (x j)⁺
  let b : ℕ → Lp ℝ 1 μ := fun j => (x j)⁻
  have hx_succ : ∀ j : ℕ, x (j + 1) = T (a j) - b j := by
    intro j
    change F^[j + 1] h = T ((F^[j] h)⁺) - (F^[j] h)⁻
    rw [Function.iterate_succ_apply']
    rfl
  have hx_decomp : ∀ j : ℕ, x j = a j - b j := fun j => (posPart_sub_negPart (x j)).symm
  have hTa : ∀ j : ℕ, T (a j) = a (j + 1) - b (j + 1) + b j := by
    intro j
    have h1 : x (j + 1) = T (a j) - b j := hx_succ j
    have h2 : x (j + 1) = a (j + 1) - b (j + 1) := hx_decomp (j + 1)
    rw [h2] at h1
    rw [h1]
    abel
  have hT_mono : Monotone T := (monotone_iff_map_nonneg T).2 hT
  have hS_bound : ∀ k : ℕ, birkhoffSum T id (k + 1) h ≤
      (∑ j ∈ Finset.range (k + 1), a j) - b k := by
    intro k
    induction k with
    | zero =>
        have h0 : h = a 0 - b 0 := by
          simpa [x, F] using hx_decomp 0
        rw [birkhoffSum_one_apply, h0, Finset.sum_range_one]
        exact le_rfl
    | succ k ih =>
        have hS_succ : birkhoffSum T id (k + 2) h =
            h + T (birkhoffSum T id (k + 1) h) := birkhoffSum_succ_eq_add_map h (k + 1)
        have hsum_Ta :
            (∑ j ∈ Finset.range (k + 1), T (a j)) =
              (∑ j ∈ Finset.range (k + 1), a (j + 1)) + (b 0 - b (k + 1)) := by
          calc
            ∑ j ∈ Finset.range (k + 1), T (a j)
                = ∑ j ∈ Finset.range (k + 1), (a (j + 1) - b (j + 1) + b j) := by
                  exact Finset.sum_congr rfl (fun j _ => hTa j)
            _ = ∑ j ∈ Finset.range (k + 1), (a (j + 1) + (b j - b (j + 1))) := by
                  exact Finset.sum_congr rfl (fun j _ => by abel)
            _ = (∑ j ∈ Finset.range (k + 1), a (j + 1)) +
                  ∑ j ∈ Finset.range (k + 1), (b j - b (j + 1)) := by
                  rw [Finset.sum_add_distrib]
            _ = (∑ j ∈ Finset.range (k + 1), a (j + 1)) + (b 0 - b (k + 1)) := by
                  rw [Finset.sum_range_sub']
        have hstep : T (birkhoffSum T id (k + 1) h) ≤
            T (∑ j ∈ Finset.range (k + 1), a j) := by
          apply hT_mono
          exact ih.trans (sub_le_self (∑ j ∈ Finset.range (k + 1), a j) (negPart_nonneg (x k)))
        calc
          birkhoffSum T id (k + 2) h
              = h + T (birkhoffSum T id (k + 1) h) := hS_succ
          _ ≤ h + T (∑ j ∈ Finset.range (k + 1), a j) := add_le_add_right hstep h
          _ = h + ∑ j ∈ Finset.range (k + 1), T (a j) := by rw [map_sum]
          _ = h + ((∑ j ∈ Finset.range (k + 1), a (j + 1)) + (b 0 - b (k + 1))) := by
                rw [hsum_Ta]
          _ = (∑ j ∈ Finset.range (k + 2), a j) - b (k + 1) := by
                have h0 : h = a 0 - b 0 := by
                  simpa [x, F] using hx_decomp 0
                calc
                  h + ((∑ j ∈ Finset.range (k + 1), a (j + 1)) + (b 0 - b (k + 1)))
                      = (a 0 - b 0) +
                          ((∑ j ∈ Finset.range (k + 1), a (j + 1)) + (b 0 - b (k + 1))) := by
                        rw [h0]
                  _ = ((∑ j ∈ Finset.range (k + 1), a (j + 1)) + a 0) - b (k + 1) := by
                        abel
                  _ = (∑ j ∈ Finset.range (k + 2), a j) - b (k + 1) := by
                        rw [← Finset.sum_range_succ' a (k + 1)]
  have hb_succ : ∀ j : ℕ, b (j + 1) ≤ b j := by
    intro j
    have hle : -b j ≤ x (j + 1) := by
      rw [hx_succ j]
      simpa using sub_le_sub_right (hT (a j) (posPart_nonneg (x j))) (b j)
    calc
      b (j + 1) = (x (j + 1))⁻ := rfl
      _ ≤ (-b j)⁻ := negPart_anti hle
      _ = (b j)⁺ := negPart_neg (b j)
      _ = b j := posPart_eq_self.mpr (negPart_nonneg (x j))
  have ha_formula : ∀ j : ℕ, ∀ᵐ s ∂μ, (a j) s = max ((x j) s) 0 := by
    intro j
    have haj_def : a j = x j ⊔ (0 : Lp ℝ 1 μ) := posPart_def (x j)
    filter_upwards [Lp.coeFn_sup (x j) (0 : Lp ℝ 1 μ),
      Lp.coeFn_zero (E := ℝ) (p := 1) (μ := μ)] with s hsup hzero
    rw [haj_def, hsup, Pi.sup_apply, hzero]
    rfl
  have hb_formula : ∀ j : ℕ, ∀ᵐ s ∂μ, (b j) s = max (-(x j) s) 0 := by
    intro j
    have hbj_def : b j = -(x j) ⊔ (0 : Lp ℝ 1 μ) := negPart_def (x j)
    filter_upwards [Lp.coeFn_sup (-(x j)) (0 : Lp ℝ 1 μ),
      Lp.coeFn_neg (x j), Lp.coeFn_zero (E := ℝ) (p := 1) (μ := μ)] with s hsup hneg hzero
    rw [hbj_def, hsup, Pi.sup_apply, hneg, Pi.neg_apply, hzero]
    rfl
  have hS_point : ∀ k : ℕ, ∀ᵐ s ∂μ,
      (birkhoffSum T id (k + 1) h) s ≤
        (∑ j ∈ Finset.range (k + 1), (a j) s) - (b k) s := by
    intro k
    filter_upwards [(Lp.coeFn_le (birkhoffSum T id (k + 1) h)
        ((∑ j ∈ Finset.range (k + 1), a j) - b k)).mpr (hS_bound k),
      Lp.coeFn_sub (∑ j ∈ Finset.range (k + 1), a j) (b k),
      Lp.coeFn_finsetSum (Finset.range (k + 1)) a] with s hle hsub hsum
    rw [hsub] at hle
    simp only [Pi.sub_apply] at hle
    rw [hsum] at hle
    simpa [Finset.sum_apply] using hle
  have hb_point : ∀ j : ℕ, ∀ᵐ s ∂μ, (b (j + 1)) s ≤ (b j) s := by
    intro j
    exact (Lp.coeFn_le (b (j + 1)) (b j)).mpr (hb_succ j)
  have ha_all : ∀ᵐ s ∂μ, ∀ j : ℕ, (a j) s = max ((x j) s) 0 := ae_all_iff.mpr ha_formula
  have hb_all : ∀ᵐ s ∂μ, ∀ j : ℕ, (b j) s = max (-(x j) s) 0 := ae_all_iff.mpr hb_formula
  have hS_all : ∀ᵐ s ∂μ, ∀ k : ℕ,
      (birkhoffSum T id (k + 1) h) s ≤
        (∑ j ∈ Finset.range (k + 1), (a j) s) - (b k) s := ae_all_iff.mpr hS_point
  have hb_anti_all : ∀ᵐ s ∂μ, ∀ j : ℕ, (b (j + 1)) s ≤ (b j) s := ae_all_iff.mpr hb_point
  filter_upwards [ha_all, hb_all, hS_all, hb_anti_all] with s ha_s hb_s hS_s hb_anti_s
  intro hM
  have hk_exists : ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ 0 < (birkhoffSum T id k h) s := by
    unfold maximalPartialSum at hM
    rw [lt_biSup_iff] at hM
    obtain ⟨k, hk, hkpos⟩ := hM
    exact ⟨k, hk.1, hk.2, EReal.coe_pos.mp hkpos⟩
  obtain ⟨k, hk1, hkn, hSk_pos⟩ := hk_exists
  have hS_k_le := hS_s (k - 1)
  rw [Nat.sub_add_cancel hk1] at hS_k_le
  have hb_k1_nonneg : 0 ≤ (b (k - 1)) s := by
    rw [hb_s (k - 1)]
    exact le_max_right _ _
  have hle_sum : (birkhoffSum T id k h) s ≤ ∑ j ∈ Finset.range k, (a j) s :=
    hS_k_le.trans (sub_le_self _ hb_k1_nonneg)
  have hsum_pos : 0 < ∑ j ∈ Finset.range k, (a j) s := lt_of_lt_of_le hSk_pos hle_sum
  have ha_nonneg : ∀ j : ℕ, 0 ≤ (a j) s := by
    intro j
    rw [ha_s j]
    exact le_max_right _ _
  obtain ⟨j, hj_mem, haj_pos⟩ :=
    (Finset.sum_pos_iff_of_nonneg (fun j _ => ha_nonneg j)).mp hsum_pos
  have hjk : j < k := Finset.mem_range.mp hj_mem
  have hjn : j ≤ n - 1 := by
    have hn1 : 1 ≤ n := le_trans hk1 hkn
    omega
  have hxj_pos : 0 < (x j) s := by
    have h := haj_pos
    rw [ha_s j] at h
    rcases lt_max_iff.mp h with hpos | hpos
    · exact hpos
    · exact absurd hpos (lt_irrefl 0)
  have hbj_zero : (b j) s = 0 := by
    rw [hb_s j]
    have hneg : -(x j) s ≤ 0 := by linarith
    exact max_eq_right hneg
  have hb_anti_val : Antitone (fun m : ℕ => (b m) s) :=
    antitone_nat_of_succ_le fun m => hb_anti_s m
  have hbn_le_zero : (b (n - 1)) s ≤ 0 :=
    (hb_anti_val hjn).trans (le_of_eq hbj_zero)
  have hbn_nonneg : 0 ≤ (b (n - 1)) s := by
    rw [hb_s (n - 1)]
    exact le_max_right _ _
  have hbn_zero : (b (n - 1)) s = 0 := le_antisymm hbn_le_zero hbn_nonneg
  have hx_nonneg : 0 ≤ (x (n - 1)) s := by
    have hmax : max (-(x (n - 1)) s) 0 = 0 := by
      rw [← hb_s (n - 1)]
      exact hbn_zero
    have hle : -(x (n - 1)) s ≤ 0 := by
      have := le_max_left (-(x (n - 1)) s) 0
      rwa [hmax] at this
    linarith
  change 0 ≤ (x (n - 1)) s
  exact hx_nonneg

end FillingOperator
