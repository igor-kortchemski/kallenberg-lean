/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.CylinderCalculus
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.Compact

/-! # Auxiliary results: A quantitative midpoint inequality

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`. -/

@[expose] public section

namespace Kallenberg.Internal.MalliavinCalculus

namespace MidpointGap

private lemma midpoint_average_le {s a b : ℝ} (hs : 1 < s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a + b) / 2) ^ s ≤ (a ^ s + b ^ s) / 2 := by
  by_cases h : a = b
  · subst b
    ring_nf
    exact le_rfl
  · have hmid := (strictConvexOn_rpow hs).2 ha hb h
      (show 0 < (1 / 2 : ℝ) by norm_num) (show 0 < (1 / 2 : ℝ) by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    norm_num [smul_eq_mul] at hmid
    have hmid' : ((a + b) / 2) ^ s < (a ^ s + b ^ s) / 2 := by
      convert hmid using 1 <;> ring_nf
    exact hmid'.le

private lemma midpoint_defect_nonneg {s a b d : ℝ} (hs : 1 < s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hd1 : 2 * d ≤ a + b) :
    0 ≤ (a ^ s + b ^ s) / 2 - d ^ s := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs.le
  have hda : d ≤ (a + b) / 2 := by linarith
  have hpow : d ^ s ≤ ((a + b) / 2) ^ s := Real.rpow_le_rpow hd hda hs0
  linarith [midpoint_average_le hs ha hb]

private lemma midpoint_defect_eq_zero {s a b c d : ℝ} (hs : 1 < s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hd1 : 2 * d ≤ a + b)
    (hquad : c ^ 2 + 4 * d ^ 2 = 2 * (a ^ 2 + b ^ 2))
    (hzero : (a ^ s + b ^ s) / 2 - d ^ s = 0) : c = 0 := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs.le
  have hda : d ≤ (a + b) / 2 := by linarith
  have hpow : d ^ s ≤ ((a + b) / 2) ^ s := Real.rpow_le_rpow hd hda hs0
  have hab : a = b := by
    by_contra h
    have hstrict : ((a + b) / 2) ^ s < (a ^ s + b ^ s) / 2 := by
      have hmid := (strictConvexOn_rpow hs).2 ha hb h
        (show 0 < (1 / 2 : ℝ) by norm_num) (show 0 < (1 / 2 : ℝ) by norm_num)
        (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
      norm_num [smul_eq_mul] at hmid
      convert hmid using 1 <;> ring_nf
    linarith
  subst b
  have had : d = a := by
    apply (Real.rpow_left_inj hd ha (zero_lt_one.trans hs).ne').mp
    linarith
  subst d
  nlinarith [sq_nonneg c]

private lemma total_power_pos {s a b : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) : 0 < a ^ s + b ^ s := by
  rcases ha.eq_or_lt with ha0 | ha0
  · have hb0 : 0 < b := by simpa [← ha0] using hab
    simpa [← ha0, Real.zero_rpow hs.ne'] using Real.rpow_pos_of_pos hb0 s
  · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos ha0 s) (Real.rpow_nonneg hb s)

private abbrev Quad := ℝ × ℝ × ℝ × ℝ

private def feasible (s ε : ℝ) : Set Quad :=
  Set.Icc (0, 0, 0, 0) (1, 1, 1, 1) ∩
    {z | z.1 + z.2.1 = 1 ∧ 2 * z.2.2.2 ≤ 1 ∧
      z.2.2.1 ^ 2 + 4 * z.2.2.2 ^ 2 = 2 * (z.1 ^ 2 + z.2.1 ^ 2) ∧
      ε * (z.1 ^ s + z.2.1 ^ s) ≤ z.2.2.1 ^ s}

private noncomputable def defect (s : ℝ) (z : Quad) : ℝ :=
  (z.1 ^ s + z.2.1 ^ s) / 2 - z.2.2.2 ^ s

private lemma mem_feasible_iff {s ε a b c d : ℝ} :
    (a, b, c, d) ∈ feasible s ε ↔
      ((0 ≤ a ∧ a ≤ 1) ∧ (0 ≤ b ∧ b ≤ 1) ∧ (0 ≤ c ∧ c ≤ 1) ∧ (0 ≤ d ∧ d ≤ 1)) ∧
        a + b = 1 ∧ 2 * d ≤ 1 ∧ c ^ 2 + 4 * d ^ 2 = 2 * (a ^ 2 + b ^ 2) ∧
          ε * (a ^ s + b ^ s) ≤ c ^ s := by
  simp only [feasible, Set.mem_inter_iff, Set.mem_Icc, Prod.le_def, Set.mem_ofPred_eq]
  tauto

private lemma isCompact_feasible {s ε : ℝ} (hs : 0 ≤ s) : IsCompact (feasible s ε) := by
  apply isCompact_Icc.inter_right
  have h₁ : IsClosed {z : Quad | z.1 + z.2.1 = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have h₂ : IsClosed {z : Quad | 2 * z.2.2.2 ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  have h₃ : IsClosed {z : Quad |
      z.2.2.1 ^ 2 + 4 * z.2.2.2 ^ 2 = 2 * (z.1 ^ 2 + z.2.1 ^ 2)} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have h₄ : IsClosed {z : Quad | ε * (z.1 ^ s + z.2.1 ^ s) ≤ z.2.2.1 ^ s} := by
    apply isClosed_le
    · exact continuous_const.mul (((Real.continuous_rpow_const hs).comp continuous_fst).add
        ((Real.continuous_rpow_const hs).comp (continuous_fst.comp continuous_snd)))
    · exact (Real.continuous_rpow_const hs).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))
  exact h₁.inter (h₂.inter (h₃.inter h₄))

private lemma continuous_defect {s : ℝ} (hs : 0 ≤ s) : Continuous (defect s) := by
  unfold defect
  exact ((((Real.continuous_rpow_const hs).comp continuous_fst).add
    ((Real.continuous_rpow_const hs).comp (continuous_fst.comp continuous_snd))).div_const 2).sub
    ((Real.continuous_rpow_const hs).comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))

private lemma exists_scalar_constant {s ε : ℝ} (hs : 1 < s) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {a b c d : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → c ≤ 1 → 0 ≤ d →
      a + b = 1 → 2 * d ≤ 1 → c ^ 2 + 4 * d ^ 2 = 2 * (a ^ 2 + b ^ 2) →
      c ^ s ≤ ε * (a ^ s + b ^ s) + K * ((a ^ s + b ^ s) / 2 - d ^ s) := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs.le
  have hspos : 0 < s := zero_lt_one.trans hs
  classical
  by_cases hne : (feasible s ε).Nonempty
  · obtain ⟨z, hz, hmin⟩ := (isCompact_feasible (ε := ε) hs0).exists_isMinOn hne
      (continuous_defect hs0).continuousOn
    rcases mem_feasible_iff.mp hz with
      ⟨⟨⟨hza, hza1⟩, ⟨hzb, hzb1⟩, ⟨hzc, hzc1⟩, ⟨hzd, hzd1⟩⟩,
        hzab, hzd_bound, hzquad, hzlarge⟩
    let δ := defect s z
    have hzsum : 0 < z.1 ^ s + z.2.1 ^ s :=
      total_power_pos hspos hza hzb (by linarith)
    have hzdefect : 0 ≤ δ := by
      exact midpoint_defect_nonneg hs hza hzb hzd (by linarith)
    have hδ : 0 < δ := by
      by_contra hnot
      have hzero : δ = 0 := le_antisymm (le_of_not_gt hnot) hzdefect
      have hzero' : (z.1 ^ s + z.2.1 ^ s) / 2 - z.2.2.2 ^ s = 0 := by
        simpa [δ, defect] using hzero
      have hzc0 : z.2.2.1 = 0 :=
        midpoint_defect_eq_zero hs hza hzb hzd (by linarith) hzquad hzero'
      have hzpow : z.2.2.1 ^ s = 0 := by rw [hzc0, Real.zero_rpow hspos.ne']
      have hpos : 0 < ε * (z.1 ^ s + z.2.1 ^ s) := mul_pos he hzsum
      linarith
    refine ⟨δ⁻¹, (inv_pos.2 hδ).le, ?_⟩
    intro a b c d ha hb hc hc1 hd hab hd1 hquad
    have ha1 : a ≤ 1 := by linarith
    have hb1 : b ≤ 1 := by linarith
    have hd_upper : d ≤ 1 := by linarith
    have hsum : 0 ≤ a ^ s + b ^ s :=
      add_nonneg (Real.rpow_nonneg ha s) (Real.rpow_nonneg hb s)
    have hdefect : 0 ≤ (a ^ s + b ^ s) / 2 - d ^ s :=
      midpoint_defect_nonneg hs ha hb hd (by linarith)
    by_cases hlarge : ε * (a ^ s + b ^ s) ≤ c ^ s
    · have hmem : (a, b, c, d) ∈ feasible s ε := mem_feasible_iff.mpr
        ⟨⟨⟨ha, ha1⟩, ⟨hb, hb1⟩, ⟨hc, hc1⟩, ⟨hd, hd_upper⟩⟩, hab, hd1, hquad, hlarge⟩
      have hδG : δ ≤ (a ^ s + b ^ s) / 2 - d ^ s := hmin hmem
      have hc_pow : c ^ s ≤ 1 := by
        simpa using Real.rpow_le_rpow hc hc1 hs0
      have hKG : 1 ≤ δ⁻¹ * ((a ^ s + b ^ s) / 2 - d ^ s) := by
        rw [inv_mul_eq_div, le_div_iff₀ hδ]
        simpa using hδG
      exact hc_pow.trans (hKG.trans (le_add_of_nonneg_left (mul_nonneg he.le hsum)))
    · have hlt : c ^ s < ε * (a ^ s + b ^ s) := lt_of_not_ge hlarge
      have hnonneg : 0 ≤ δ⁻¹ * ((a ^ s + b ^ s) / 2 - d ^ s) :=
        mul_nonneg (inv_nonneg.2 hδ.le) hdefect
      linarith
  · refine ⟨0, le_rfl, ?_⟩
    intro a b c d ha hb hc hc1 hd hab hd1 hquad
    have ha1 : a ≤ 1 := by linarith
    have hb1 : b ≤ 1 := by linarith
    have hd_upper : d ≤ 1 := by linarith
    have hlarge : ¬ ε * (a ^ s + b ^ s) ≤ c ^ s := by
      intro hlarge
      apply hne
      exact ⟨(a, b, c, d), mem_feasible_iff.mpr
        ⟨⟨⟨ha, ha1⟩, ⟨hb, hb1⟩, ⟨hc, hc1⟩, ⟨hd, hd_upper⟩⟩, hab, hd1, hquad, hlarge⟩⟩
    simpa using (lt_of_not_ge hlarge).le

/-- A quantitative midpoint inequality in an inner product space: the difference norm is controlled
by an arbitrarily small multiple of the endpoint powers plus a multiple of the strictly convex
midpoint defect. -/
theorem gap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {s ε : ℝ}
    (hs : 1 < s) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : H, ‖x - y‖ ^ s ≤
      ε * (‖x‖ ^ s + ‖y‖ ^ s) +
        K * ((‖x‖ ^ s + ‖y‖ ^ s) / 2 - ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ s) := by
  obtain ⟨K, hK, hscalar⟩ := exists_scalar_constant hs he
  refine ⟨K, hK, fun x y => ?_⟩
  have hspos : 0 < s := zero_lt_one.trans hs
  let R := ‖x‖ + ‖y‖
  by_cases hR0 : R = 0
  · have hxnorm : ‖x‖ = 0 := by
      dsimp [R] at hR0
      nlinarith [norm_nonneg x, norm_nonneg y]
    have hynorm : ‖y‖ = 0 := by
      dsimp [R] at hR0
      nlinarith [norm_nonneg x, norm_nonneg y]
    have hx : x = 0 := norm_eq_zero.mp hxnorm
    have hy : y = 0 := norm_eq_zero.mp hynorm
    subst x
    subst y
    simp [Real.zero_rpow hspos.ne']
  · have hR : 0 < R := lt_of_le_of_ne
      (add_nonneg (norm_nonneg x) (norm_nonneg y)) (Ne.symm hR0)
    let a := ‖x‖ / R
    let b := ‖y‖ / R
    let c := ‖x - y‖ / R
    let d := ‖(2 : ℝ)⁻¹ • (x + y)‖ / R
    have ha : 0 ≤ a := div_nonneg (norm_nonneg x) hR.le
    have hb : 0 ≤ b := div_nonneg (norm_nonneg y) hR.le
    have hc : 0 ≤ c := div_nonneg (norm_nonneg (x - y)) hR.le
    have hd : 0 ≤ d := div_nonneg (norm_nonneg ((2 : ℝ)⁻¹ • (x + y))) hR.le
    have hc1 : c ≤ 1 := by
      apply (div_le_one hR).2
      exact (norm_sub_le x y).trans_eq rfl
    have hab : a + b = 1 := by
      dsimp [a, b, R]
      rw [← add_div, div_self hR.ne']
    have hmid : ‖(2 : ℝ)⁻¹ • (x + y)‖ = ‖x + y‖ / 2 := by
      rw [norm_smul]
      norm_num
      ring
    have hmid' : ‖(1 / 2 : ℝ) • (x + y)‖ = ‖x + y‖ / 2 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      exact hmid
    have hd1 : 2 * d ≤ 1 := by
      calc
        2 * d = ‖x + y‖ / R := by dsimp [d]; rw [hmid]; ring
        _ ≤ 1 := (div_le_one hR).2 (norm_add_le x y)
    have hquad : c ^ 2 + 4 * d ^ 2 = 2 * (a ^ 2 + b ^ 2) := by
      have hpar := parallelogram_law_with_norm ℝ x y
      have hmid_sq : 4 * ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 = ‖x + y‖ ^ 2 := by
        rw [hmid']
        ring
      dsimp [a, b, c, d]
      field_simp [hR.ne']
      nlinarith [hpar, hmid_sq]
    have h := hscalar ha hb hc hc1 hd hab hd1 hquad
    dsimp [a, b, c, d] at h
    simp only [Real.div_rpow (norm_nonneg _) hR.le s] at h
    have hRp : 0 < R ^ s := Real.rpow_pos_of_pos hR s
    have hscaled := mul_le_mul_of_nonneg_right h hRp.le
    convert hscaled using 1 <;> field_simp [hRp.ne']

end MidpointGap

end Kallenberg.Internal.MalliavinCalculus
