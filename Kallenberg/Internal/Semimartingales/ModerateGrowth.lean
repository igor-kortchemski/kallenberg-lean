/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsTangential

/-! # Auxiliary results: Scaling and examples

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.LocalCharacteristics`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

/-- Check of `NNReal.monotoneExtension`: it is `φ` on `ℝ₊` if `φ` is non-decreasing, and if `φ` is
also continuous, then `φ (X*) = sup_t φ (|X_t|)`, even where `X* = ∞`. -/
theorem monotoneExtension_coe_and_totalSup {φ : ℝ≥0 → ℝ≥0} (hφ : Monotone φ) :
    (∀ r : ℝ≥0, NNReal.monotoneExtension φ r = φ r) ∧
      (Continuous φ → ∀ {Ω E : Type*} [NormedAddCommGroup E] (X : ℝ≥0 → Ω → E) (ω : Ω),
        NNReal.monotoneExtension φ (totalSup X ω) = ⨆ t, (φ ‖X t ω‖₊ : ℝ≥0∞)) := by
  constructor
  · intro r
    apply le_antisymm
    · unfold NNReal.monotoneExtension
      refine iSup_le fun s => iSup_le fun hs => ?_
      exact ENNReal.coe_le_coe.mpr (hφ (ENNReal.coe_le_coe.mp hs))
    · unfold NNReal.monotoneExtension
      exact le_iSup₂_of_le r le_rfl le_rfl
  · intro hcont Ω E _ X ω
    let R : ℝ≥0∞ := ⨆ t : ℝ≥0, (φ ‖X t ω‖₊ : ℝ≥0∞)
    change NNReal.monotoneExtension φ (totalSup X ω) = R
    apply le_antisymm
    · unfold NNReal.monotoneExtension
      refine iSup_le fun r => iSup_le fun hr => ?_
      have htotal : totalSup X ω = ⨆ t : ℝ≥0, (‖X t ω‖₊ : ℝ≥0∞) := rfl
      rw [htotal] at hr
      by_cases hr0 : r = 0
      · subst r
        by_cases hex : ∃ t : ℝ≥0, 0 < ‖X t ω‖₊
        · obtain ⟨t, ht⟩ := hex
          exact le_trans (ENNReal.coe_le_coe.mpr (hφ zero_le))
            (le_iSup (fun t : ℝ≥0 => (φ ‖X t ω‖₊ : ℝ≥0∞)) t)
        · have hzero : ∀ t : ℝ≥0, ‖X t ω‖₊ = 0 := fun t =>
            le_antisymm (not_lt.mp ((not_exists.mp hex) t)) zero_le
          have hR : R = (φ 0 : ℝ≥0∞) := by
            simp [R, hzero]
          change (φ 0 : ℝ≥0∞) ≤ R
          rw [hR]
      · have hrpos : 0 < r := pos_iff_ne_zero.mpr hr0
        have hle : ∀ s : ℝ≥0, s < r → (φ s : ℝ≥0∞) ≤ R := by
          intro s hs
          have hsr : (s : ℝ≥0∞) < (r : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr hs
          have hlt : (s : ℝ≥0∞) < ⨆ t : ℝ≥0, (‖X t ω‖₊ : ℝ≥0∞) :=
            lt_of_lt_of_le hsr hr
          obtain ⟨t, ht⟩ := lt_iSup_iff.mp hlt
          have hst : s < ‖X t ω‖₊ := ENNReal.coe_lt_coe.mp ht
          exact le_trans (ENNReal.coe_le_coe.mpr (hφ hst.le))
            (le_iSup (fun t : ℝ≥0 => (φ ‖X t ω‖₊ : ℝ≥0∞)) t)
        have hlim : Tendsto (fun s : ℝ≥0 => (φ s : ℝ≥0∞)) (𝓝[<] r) (𝓝 (φ r : ℝ≥0∞)) :=
          ((ENNReal.continuous_coe.comp hcont).tendsto r).mono_left nhdsWithin_le_nhds
        have hne : NeBot (𝓝[<] r) := nhdsLT_neBot_of_exists_lt ⟨0, hrpos⟩
        exact le_of_tendsto hlim (by
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact hle s hs)
    · dsimp only [R]
      unfold NNReal.monotoneExtension
      refine iSup_le fun t => ?_
      exact le_iSup₂_of_le (‖X t ω‖₊)
        (le_iSup (fun t : ℝ≥0 => (‖X t ω‖₊ : ℝ≥0∞)) t) le_rfl

/-- [kallenberg2021], before Theorem 16.22: if `φ` has moderate growth, then `φ (r x) ≤ h (r) φ (x)`
for a function `h > 0` on `(0, ∞)`. The function `h` depends on the constant `c` only. -/
theorem exists_forall_hasModerateGrowth_map_mul_le (c : ℝ≥0) :
    ∃ h : ℝ≥0 → ℝ≥0, (∀ r, 0 < r → 0 < h r) ∧ ∀ φ, NNReal.HasModerateGrowth φ c → ∀ r x, φ (r * x) ≤ h r * φ x := by
  classical
  let C : ℝ≥0 := max c 1
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
  have hCge : c ≤ C := le_max_left c 1
  let nfun : ℝ≥0 → ℕ := fun r =>
    Classical.choose (pow_unbounded_of_one_lt r (by norm_num : (1 : ℝ≥0) < 2))
  have hnfun : ∀ r : ℝ≥0, r < (2 : ℝ≥0) ^ nfun r := fun r =>
    Classical.choose_spec (pow_unbounded_of_one_lt r (by norm_num : (1 : ℝ≥0) < 2))
  refine ⟨fun r => if 0 < r then C ^ nfun r else 1, ?_, ?_⟩
  · intro r hr
    simp only [hr, ↓reduceIte]
    exact pow_pos hCpos _
  · intro φ hφ r x
    by_cases hr : 0 < r
    · simp only [hr, ↓reduceIte]
      have hiter : ∀ k : ℕ, φ (((2 : ℝ≥0) ^ k) * x) ≤ C ^ k * φ x := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hstep : φ (2 * (((2 : ℝ≥0) ^ k) * x)) ≤ c * φ (((2 : ℝ≥0) ^ k) * x) :=
            hφ.map_two_mul_le _
          calc
            φ (((2 : ℝ≥0) ^ (k + 1)) * x)
                = φ (2 * (((2 : ℝ≥0) ^ k) * x)) := by ring_nf
            _ ≤ c * φ (((2 : ℝ≥0) ^ k) * x) := hstep
            _ ≤ C * φ (((2 : ℝ≥0) ^ k) * x) := by gcongr
            _ ≤ C * (C ^ k * φ x) := by gcongr
            _ = C ^ (k + 1) * φ x := by ring
      calc
        φ (r * x) ≤ φ (((2 : ℝ≥0) ^ nfun r) * x) :=
          hφ.monotone (mul_le_mul_left (hnfun r).le x)
        _ ≤ C ^ nfun r * φ x := hiter (nfun r)
    · have hr0 : r = 0 := le_antisymm (not_lt.mp hr) zero_le
      subst r
      simp [hφ.zero]

/-- [kallenberg2021], before Theorem 16.22: the functions `x ^ p`, for `p > 0`, `x ∧ 1` and
`1 - e^{-x}` have moderate growth. -/
theorem hasModerateGrowth_rpow_and_min_and_one_sub_exp :
    (∀ p : ℝ, 0 < p → NNReal.HasModerateGrowth (fun x ↦ x ^ p) (2 ^ p)) ∧ NNReal.HasModerateGrowth (fun x ↦ min x 1) 2 ∧
      NNReal.HasModerateGrowth (fun x ↦ (1 - Real.exp (-x)).toNNReal) 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    refine ⟨NNReal.rpow_pos zero_lt_two, NNReal.monotone_rpow_of_nonneg (le_of_lt hp),
      NNReal.continuous_rpow_const (le_of_lt hp), NNReal.zero_rpow (ne_of_gt hp), ?_⟩
    intro x
    rw [NNReal.mul_rpow]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · norm_num
    · intro x y hxy
      exact min_le_min_right 1 hxy
    · exact continuous_id.min continuous_const
    · simp
    · intro x
      by_cases hx : x ≤ 1
      · rw [min_eq_left hx]
        calc
          min (2 * x) 1 ≤ 2 * x := min_le_left _ _
          _ = 2 * x := rfl
      · rw [min_eq_right (le_of_lt (not_le.mp hx))]
        calc
          min (2 * x) 1 ≤ 1 := min_le_right _ _
          _ ≤ 2 * 1 := by norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · norm_num
    · intro x y hxy
      apply Real.toNNReal_mono
      have h : Real.exp (-(y : ℝ)) ≤ Real.exp (-(x : ℝ)) :=
        Real.exp_le_exp.mpr (neg_le_neg (NNReal.coe_le_coe.mpr hxy))
      linarith
    · exact continuous_real_toNNReal.comp
        (continuous_const.sub (Real.continuous_exp.comp (continuous_neg.comp NNReal.continuous_coe)))
    · simp
    · intro x
      have hx_nonneg : (0 : ℝ) ≤ (x : ℝ) := x.2
      have hA_nonneg : 0 ≤ 1 - Real.exp (-(x : ℝ)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx_nonneg))
      have hB_nonneg : 0 ≤ 1 - Real.exp (-((2 * x : ℝ≥0) : ℝ)) := by
        refine sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_)
        have hx2 : (0 : ℝ) ≤ ((2 * x : ℝ≥0) : ℝ) := (2 * x).2
        linarith
      rw [← NNReal.coe_le_coe]
      rw [Real.coe_toNNReal _ hB_nonneg]
      simp only [NNReal.coe_mul, NNReal.coe_ofNat]
      rw [Real.coe_toNNReal _ hA_nonneg]
      let u : ℝ := Real.exp (-(x : ℝ))
      change 1 - Real.exp (-(2 * (x : ℝ))) ≤ 2 * (1 - u)
      have hu1 : u ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx_nonneg)
      have hexp2 : Real.exp (-(2 * (x : ℝ))) = u ^ 2 := by
        have h2 : -(2 * (x : ℝ)) = ((2 : ℕ) : ℝ) * (-(x : ℝ)) := by ring
        rw [h2, Real.exp_nat_mul]
      rw [hexp2]
      have h1 : 0 ≤ 1 - u := sub_nonneg.mpr hu1
      have h2 : 1 + u ≤ 2 := by
        have hu0 : 0 ≤ u := (Real.exp_pos _).le
        linarith
      calc
        1 - u ^ 2 = (1 - u) * (1 + u) := by ring
        _ ≤ (1 - u) * 2 := mul_le_mul_of_nonneg_left h2 h1
        _ = 2 * (1 - u) := by ring

end Kallenberg.Internal.Semimartingales
