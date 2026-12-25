/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LimitTheorems.CharacteristicFunctions
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Independence.Integration

/-! # Auxiliary results ([kallenberg2021], 6.18, 6.19)

Lemmas for the proofs of the statements of `Kallenberg.LimitTheorems.Attraction`. -/

set_option linter.style.longFile 2500

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace Kallenberg.Internal.LimitTheorems

/-- Slow variation at infinity in the unfolded form used by [kallenberg2021], Theorem 6.18:
monotone, nonnegative, eventually positive, and asymptotically invariant under dilations. -/
def IsMonotoneSlowlyVarying (L : ℝ → ℝ) : Prop :=
  Monotone L ∧ (∀ x, 0 ≤ L x) ∧ (∀ᶠ x in atTop, 0 < L x) ∧
    ∀ c : ℝ, 0 < c → Asymptotics.IsEquivalent atTop (fun x ↦ L (c * x)) L

/-- The ratio formulation of slow variation. -/
theorem IsMonotoneSlowlyVarying.tendsto_ratio {L : ℝ → ℝ} (hL : IsMonotoneSlowlyVarying L) {c : ℝ}
    (hc : 0 < c) : Tendsto (fun x ↦ L (c * x) / L x) atTop (𝓝 1) :=
  (Asymptotics.isEquivalent_iff_tendsto_one (hL.2.2.1.mono fun _ hx ↦ ne_of_gt hx)).mp
    (hL.2.2.2 c hc)

/-- A monotone, nonnegative, eventually positive function whose doubling ratio tends to one
varies slowly. -/
theorem isMonotoneSlowlyVarying_of_tendsto_two {L : ℝ → ℝ} (hmono : Monotone L)
    (hnn : ∀ x, 0 ≤ L x) (hpos : ∀ᶠ x in atTop, 0 < L x)
    (h2 : Tendsto (fun x ↦ L (2 * x) / L x) atTop (𝓝 1)) : IsMonotoneSlowlyVarying L := by
  have hmulTop : ∀ c : ℝ, 0 < c → Tendsto (fun x : ℝ ↦ c * x) atTop atTop :=
    fun _ hc ↦ Tendsto.const_mul_atTop hc tendsto_id
  have hpow : ∀ k : ℕ, Tendsto (fun x ↦ L (2 ^ k * x) / L x) atTop (𝓝 1) := by
    intro k
    induction k with
    | zero =>
      apply tendsto_const_nhds.congr'
      filter_upwards [hpos] with x hx
      simp [hx.ne']
    | succ k ih =>
      have h2k : Tendsto (fun x ↦ L (2 * (2 ^ k * x)) / L (2 ^ k * x)) atTop (𝓝 1) :=
        h2.comp (hmulTop (2 ^ k) (by positivity))
      have hprod := h2k.mul ih
      rw [one_mul] at hprod
      apply hprod.congr'
      filter_upwards [(hmulTop (2 ^ k) (by positivity)).eventually hpos] with x hx
      have he : (2 : ℝ) ^ (k + 1) * x = 2 * (2 ^ k * x) := by ring
      rw [he, div_mul_div_cancel₀ hx.ne']
  refine ⟨hmono, hnn, hpos, fun c hc ↦ Asymptotics.isEquivalent_of_tendsto_one ?_⟩
  rcases le_or_gt 1 c with hc1 | hc1
  · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt c (by norm_num : (1 : ℝ) < 2)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hpow k)
    · filter_upwards [hpos, eventually_ge_atTop 0] with x hx hx0
      show 1 ≤ L (c * x) / L x
      rw [le_div_iff₀ hx, one_mul]
      exact hmono (by nlinarith)
    · filter_upwards [hpos, eventually_ge_atTop 0] with x hx hx0
      show L (c * x) / L x ≤ L (2 ^ k * x) / L x
      exact div_le_div_of_nonneg_right (hmono (by nlinarith)) hx.le
  · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt c⁻¹ (by norm_num : (1 : ℝ) < 2)
    have hk' : 1 ≤ 2 ^ k * c := by
      have h := mul_lt_mul_of_pos_right hk hc
      rw [inv_mul_cancel₀ hc.ne'] at h
      exact h.le
    have hlow : Tendsto (fun x ↦ (L (2 ^ k * (c * x)) / L (c * x))⁻¹) atTop (𝓝 1) := by
      have h := ((hpow k).comp (hmulTop c hc)).inv₀ one_ne_zero
      rw [inv_one] at h
      exact h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    · filter_upwards [hpos, eventually_ge_atTop 0] with x hx hx0
      show (L (2 ^ k * (c * x)) / L (c * x))⁻¹ ≤ L (c * x) / L x
      rw [inv_div]
      exact div_le_div_of_nonneg_left (hnn _) hx (hmono (by nlinarith))
    · filter_upwards [hpos, eventually_ge_atTop 0] with x hx hx0
      show L (c * x) / L x ≤ 1
      rw [div_le_one hx]
      exact hmono (by nlinarith)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The extended truncated second moment `E[X²; |X| ≤ r]`. -/
noncomputable def sqMomentLE (P : Measure Ω) (X : Ω → ℝ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω in {ω | |X ω| ≤ r}, ENNReal.ofReal (X ω ^ 2) ∂P

/-- The extended second moment over a block, `E[X²; r < |X| ≤ s]`. -/
noncomputable def sqMomentBlock (P : Measure Ω) (X : Ω → ℝ) (r s : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω in {ω | r < |X ω| ∧ |X ω| ≤ s}, ENNReal.ofReal (X ω ^ 2) ∂P

/-- Measurability of the truncation set `{|X| ≤ r}`. -/
theorem measurableSet_abs_le {X : Ω → ℝ} (hX : Measurable X) (r : ℝ) :
    MeasurableSet {ω | |X ω| ≤ r} :=
  measurableSet_le (continuous_abs.measurable.comp hX) measurable_const

/-- Measurability of the tail set `{r < |X|}`. -/
theorem measurableSet_lt_abs {X : Ω → ℝ} (hX : Measurable X) (r : ℝ) :
    MeasurableSet {ω | r < |X ω|} :=
  measurableSet_lt measurable_const (continuous_abs.measurable.comp hX)

/-- The truncated second moment is bounded by `r² P(Ω)`. -/
theorem sqMomentLE_le (P : Measure Ω) (X : Ω → ℝ) (r : ℝ) :
    sqMomentLE P X r ≤ ENNReal.ofReal (r ^ 2) * P Set.univ := by
  unfold sqMomentLE
  calc ∫⁻ ω in {ω | |X ω| ≤ r}, ENNReal.ofReal (X ω ^ 2) ∂P
      ≤ ∫⁻ ω in {ω | |X ω| ≤ r}, ENNReal.ofReal (r ^ 2) ∂P := by
        apply setLIntegral_mono measurable_const
        intro ω hω
        apply ENNReal.ofReal_le_ofReal
        have h0 : 0 ≤ |X ω| := abs_nonneg _
        have h1 : |X ω| ≤ r := hω
        nlinarith [sq_abs (X ω)]
    _ = ENNReal.ofReal (r ^ 2) * P {ω | |X ω| ≤ r} := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (r ^ 2) * P Set.univ := by
        gcongr; exact Set.subset_univ _

/-- The truncated second moment of a finite measure is finite. -/
theorem sqMomentLE_lt_top (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) (r : ℝ) :
    sqMomentLE P X r < ∞ :=
  (sqMomentLE_le P X r).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

/-- The truncated second moment is monotone in the truncation level. -/
theorem sqMomentLE_mono (P : Measure Ω) (X : Ω → ℝ) : Monotone (sqMomentLE P X) := by
  intro r s hrs
  apply lintegral_mono_set
  intro ω hω
  exact (show |X ω| ≤ r from hω).trans hrs

/-- Splitting the truncated second moment at two levels. -/
theorem sqMomentLE_add {P : Measure Ω} {X : Ω → ℝ} (hX : Measurable X) {r s : ℝ} (hrs : r ≤ s) :
    sqMomentLE P X r + sqMomentBlock P X r s = sqMomentLE P X s := by
  unfold sqMomentLE sqMomentBlock
  have hB : MeasurableSet {ω | r < |X ω| ∧ |X ω| ≤ s} :=
    (measurableSet_lt_abs hX r).inter (measurableSet_abs_le hX s)
  rw [← lintegral_union hB]
  · congr 2
    ext ω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h)
      · exact h.trans hrs
      · exact h.2
    · intro h
      rcases le_or_gt (|X ω|) r with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h', h⟩
  · rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    exact absurd h2.1 (not_lt.mpr h1)

/-- Pointwise comparison used in the dyadic decomposition of [kallenberg2021], Lemma 6.19. -/
theorem rpow_mul_rpow_le_of_lt {p r x : ℝ} (hp2 : p ≤ 2) (hr : 0 < r) (n : ℕ)
    (hx : 2 ^ n * r < |x|) :
    r ^ (2 - p) * |x| ^ p ≤ ((2 : ℝ) ^ (p - 2)) ^ n * x ^ 2 := by
  have hn : 0 < (2 : ℝ) ^ n * r := by positivity
  have hxpos : 0 < |x| := hn.trans hx
  have h1 : |x| ^ p = |x| ^ (2 : ℝ) * |x| ^ (p - 2) := by
    rw [← Real.rpow_add hxpos]; congr 1; ring
  have h2 : |x| ^ (p - 2) ≤ ((2 : ℝ) ^ n * r) ^ (p - 2) :=
    Real.rpow_le_rpow_of_nonpos hn hx.le (by linarith)
  have h3 : ((2 : ℝ) ^ n * r) ^ (p - 2) = ((2 : ℝ) ^ (p - 2)) ^ n * r ^ (p - 2) := by
    rw [Real.mul_rpow (by positivity) hr.le, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (n : ℝ)]
  have h4 : r ^ (2 - p) * r ^ (p - 2) = 1 := by
    rw [← Real.rpow_add hr, show (2 - p + (p - 2)) = (0 : ℝ) by ring, Real.rpow_zero]
  have h5 : |x| ^ (2 : ℝ) = x ^ 2 := by
    rw [Real.rpow_two, sq_abs]
  calc r ^ (2 - p) * |x| ^ p = r ^ (2 - p) * x ^ 2 * |x| ^ (p - 2) := by
        rw [h1, h5]; ring
    _ ≤ r ^ (2 - p) * x ^ 2 * (((2 : ℝ) ^ (p - 2)) ^ n * r ^ (p - 2)) := by
        rw [← h3]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ((2 : ℝ) ^ (p - 2)) ^ n * x ^ 2 * (r ^ (2 - p) * r ^ (p - 2)) := by ring
    _ = ((2 : ℝ) ^ (p - 2)) ^ n * x ^ 2 := by rw [h4, mul_one]

/-- Every point of `(r, ∞)` lies in a dyadic block `(2ⁿ r, 2ⁿ⁺¹ r]`. -/
theorem exists_dyadic_block {r y : ℝ} (hr : 0 < r) (hy : r < y) :
    ∃ n : ℕ, 2 ^ n * r < y ∧ y ≤ 2 * (2 ^ n * r) := by
  classical
  have hex : ∃ n : ℕ, y ≤ 2 ^ n * r := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (y / r) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, ((div_lt_iff₀ hr).mp hn).le⟩
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    have hspec := Nat.find_spec hex
    rw [h, pow_zero, one_mul] at hspec
    linarith
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  refine ⟨k, ?_, ?_⟩
  · exact not_le.mp (Nat.find_min hex (show k < Nat.find hex by omega))
  · have hspec := Nat.find_spec hex
    rw [hk, pow_succ] at hspec
    linarith

/-- [kallenberg2021], Lemma 6.19, (6): for a slowly varying truncated second moment, the
rescaled tail moment of order `p < 2` is negligible with respect to it. -/
theorem tendsto_tail_moment_ratio {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) (hL : IsMonotoneSlowlyVarying (fun r ↦ (sqMomentLE P X r).toReal))
    {p : ℝ} (hp2 : p < 2) :
    Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ (2 - p)) *
      (∫⁻ ω in {ω | r < |X ω|}, ENNReal.ofReal (|X ω| ^ p) ∂P) / sqMomentLE P X r)
      atTop (𝓝 0) := by
  have hLfin : ∀ r, sqMomentLE P X r ≠ ∞ := fun r ↦ (sqMomentLE_lt_top P X r).ne
  have hρpos : 0 < (2 : ℝ) ^ (p - 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hρ1 : (2 : ℝ) ^ (p - 2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hratio : Tendsto (fun x ↦ (sqMomentLE P X (2 * x)).toReal / (sqMomentLE P X x).toReal)
      atTop (𝓝 1) := hL.tendsto_ratio (c := 2) (by norm_num)
  have hposL : ∀ᶠ x in atTop, 0 < (sqMomentLE P X x).toReal := hL.2.2.1
  -- the key estimate for a fixed small `ε`
  have key : ∀ ε : ℝ, 0 < ε → (2 : ℝ) ^ (p - 2) * (1 + ε) < 1 → ∀ᶠ r in atTop,
      ENNReal.ofReal (r ^ (2 - p)) * (∫⁻ ω in {ω | r < |X ω|}, ENNReal.ofReal (|X ω| ^ p) ∂P)
        / sqMomentLE P X r ≤
        ENNReal.ofReal ε * (1 - ENNReal.ofReal ((2 : ℝ) ^ (p - 2) * (1 + ε)))⁻¹ := by
    intro ε hε _
    have hev : ∀ᶠ x in atTop, (sqMomentLE P X (2 * x)).toReal / (sqMomentLE P X x).toReal <
        1 + ε ∧ 0 < (sqMomentLE P X x).toReal :=
      (hratio.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))).and hposL
    obtain ⟨y0, hy0⟩ := eventually_atTop.mp (hev.and (eventually_gt_atTop 0))
    -- doubling bound in `ℝ≥0∞`
    have hdouble : ∀ y, y0 ≤ y →
        sqMomentLE P X (2 * y) ≤ ENNReal.ofReal (1 + ε) * sqMomentLE P X y := by
      intro y hy
      obtain ⟨⟨h1, h2⟩, _⟩ := hy0 y hy
      rw [div_lt_iff₀ h2] at h1
      rw [← ENNReal.ofReal_toReal (hLfin (2 * y)), ← ENNReal.ofReal_toReal (hLfin y),
        ← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ 1 + ε)]
      exact ENNReal.ofReal_le_ofReal h1.le
    have hpowL : ∀ y, y0 ≤ y → ∀ n : ℕ,
        sqMomentLE P X (2 ^ n * y) ≤ ENNReal.ofReal (1 + ε) ^ n * sqMomentLE P X y := by
      intro y hy n
      have hy0' : 0 < y := (hy0 y hy).2
      induction n with
      | zero => simp
      | succ n ih =>
        have hge : y0 ≤ 2 ^ n * y := by
          have : y ≤ 2 ^ n * y := le_mul_of_one_le_left hy0'.le (one_le_pow₀ (by norm_num))
          linarith
        have he : (2 : ℝ) ^ (n + 1) * y = 2 * (2 ^ n * y) := by ring
        rw [he, pow_succ]
        calc sqMomentLE P X (2 * (2 ^ n * y))
            ≤ ENNReal.ofReal (1 + ε) * sqMomentLE P X (2 ^ n * y) := hdouble _ hge
          _ ≤ ENNReal.ofReal (1 + ε) * (ENNReal.ofReal (1 + ε) ^ n * sqMomentLE P X y) := by
            gcongr
          _ = ENNReal.ofReal (1 + ε) ^ n * ENNReal.ofReal (1 + ε) * sqMomentLE P X y := by ring
    -- the increment over a dyadic block
    have hD : ∀ y, y0 ≤ y → sqMomentBlock P X y (2 * y) ≤ ENNReal.ofReal ε * sqMomentLE P X y := by
      intro y hy
      have hy0' : 0 < y := (hy0 y hy).2
      have hsplit := sqMomentLE_add (P := P) hX (by linarith : y ≤ 2 * y)
      have h2 := hdouble y hy
      rw [← hsplit] at h2
      have h3 : sqMomentLE P X y + sqMomentBlock P X y (2 * y) ≤
          sqMomentLE P X y + ENNReal.ofReal ε * sqMomentLE P X y := by
        calc sqMomentLE P X y + sqMomentBlock P X y (2 * y)
            ≤ ENNReal.ofReal (1 + ε) * sqMomentLE P X y := h2
          _ = sqMomentLE P X y + ENNReal.ofReal ε * sqMomentLE P X y := by
            rw [ENNReal.ofReal_add zero_le_one hε.le, ENNReal.ofReal_one, add_mul, one_mul]
      exact (ENNReal.add_le_add_iff_left (hLfin y)).mp h3
    filter_upwards [eventually_ge_atTop y0] with r hr
    have hr0 : 0 < r := (hy0 r hr).2
    apply ENNReal.div_le_of_le_mul
    -- decompose the tail into dyadic blocks
    have hcover : {ω | r < |X ω|} ⊆
        ⋃ n : ℕ, {ω | 2 ^ n * r < |X ω| ∧ |X ω| ≤ 2 * (2 ^ n * r)} := by
      intro ω hω
      obtain ⟨n, hn⟩ := exists_dyadic_block hr0 hω
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
    have hblock : ∀ n : ℕ,
        ∫⁻ ω in {ω | 2 ^ n * r < |X ω| ∧ |X ω| ≤ 2 * (2 ^ n * r)},
          ENNReal.ofReal (r ^ (2 - p)) * ENNReal.ofReal (|X ω| ^ p) ∂P ≤
        ENNReal.ofReal ((2 : ℝ) ^ (p - 2)) ^ n *
          sqMomentBlock P X (2 ^ n * r) (2 * (2 ^ n * r)) := by
      intro n
      rw [sqMomentBlock, ← ENNReal.ofReal_pow hρpos.le,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono ?_ fun ω hω ↦ ?_
      · exact measurable_const.mul (hX.pow_const 2).ennreal_ofReal
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _),
        ← ENNReal.ofReal_mul (pow_nonneg hρpos.le n)]
      exact ENNReal.ofReal_le_ofReal (rpow_mul_rpow_le_of_lt hp2.le hr0 n hω.1)
    have hgeo : ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (p - 2)) ^ n *
          sqMomentBlock P X (2 ^ n * r) (2 * (2 ^ n * r)) ≤
        (1 - ENNReal.ofReal ((2 : ℝ) ^ (p - 2) * (1 + ε)))⁻¹ *
          (ENNReal.ofReal ε * sqMomentLE P X r) := by
      calc ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (p - 2)) ^ n *
            sqMomentBlock P X (2 ^ n * r) (2 * (2 ^ n * r))
          ≤ ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (p - 2) * (1 + ε)) ^ n *
              (ENNReal.ofReal ε * sqMomentLE P X r) := by
            apply ENNReal.tsum_le_tsum
            intro n
            have hge : r ≤ 2 ^ n * r := le_mul_of_one_le_left hr0.le (one_le_pow₀ (by norm_num))
            calc ENNReal.ofReal ((2 : ℝ) ^ (p - 2)) ^ n *
                  sqMomentBlock P X (2 ^ n * r) (2 * (2 ^ n * r))
                ≤ ENNReal.ofReal ((2 : ℝ) ^ (p - 2)) ^ n *
                    (ENNReal.ofReal ε * sqMomentLE P X (2 ^ n * r)) := by
                  gcongr; exact hD _ (hr.trans hge)
              _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (p - 2)) ^ n * (ENNReal.ofReal ε *
                    (ENNReal.ofReal (1 + ε) ^ n * sqMomentLE P X r)) := by
                  gcongr; exact hpowL r hr n
              _ = ENNReal.ofReal ((2 : ℝ) ^ (p - 2) * (1 + ε)) ^ n *
                    (ENNReal.ofReal ε * sqMomentLE P X r) := by
                  rw [ENNReal.ofReal_mul hρpos.le, mul_pow]; ring
        _ = (1 - ENNReal.ofReal ((2 : ℝ) ^ (p - 2) * (1 + ε)))⁻¹ *
              (ENNReal.ofReal ε * sqMomentLE P X r) := by
            rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    calc ENNReal.ofReal (r ^ (2 - p)) * ∫⁻ ω in {ω | r < |X ω|}, ENNReal.ofReal (|X ω| ^ p) ∂P
        = ∫⁻ ω in {ω | r < |X ω|}, ENNReal.ofReal (r ^ (2 - p)) * ENNReal.ofReal (|X ω| ^ p) ∂P :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ ω in ⋃ n : ℕ, {ω | 2 ^ n * r < |X ω| ∧ |X ω| ≤ 2 * (2 ^ n * r)},
            ENNReal.ofReal (r ^ (2 - p)) * ENNReal.ofReal (|X ω| ^ p) ∂P :=
          lintegral_mono_set hcover
      _ ≤ ∑' n : ℕ, ∫⁻ ω in {ω | 2 ^ n * r < |X ω| ∧ |X ω| ≤ 2 * (2 ^ n * r)},
            ENNReal.ofReal (r ^ (2 - p)) * ENNReal.ofReal (|X ω| ^ p) ∂P :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (p - 2)) ^ n *
            sqMomentBlock P X (2 ^ n * r) (2 * (2 ^ n * r)) := ENNReal.tsum_le_tsum hblock
      _ ≤ (1 - ENNReal.ofReal ((2 : ℝ) ^ (p - 2) * (1 + ε)))⁻¹ *
            (ENNReal.ofReal ε * sqMomentLE P X r) := hgeo
      _ = ENNReal.ofReal ε * (1 - ENNReal.ofReal ((2 : ℝ) ^ (p - 2) * (1 + ε)))⁻¹ *
            sqMomentLE P X r := by ring
  -- choose `ε` small
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨δ', hδ'0, hδ'⟩ : ∃ δ' : ℝ, 0 < δ' ∧ ENNReal.ofReal δ' ≤ δ := by
    rcases eq_or_ne δ ∞ with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · refine ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' h, ?_⟩
      rw [ENNReal.ofReal_toReal h]
  have hρ1' : 0 < 1 - (2 : ℝ) ^ (p - 2) := sub_pos.mpr hρ1
  obtain ⟨ε, hε1, hε2, hε⟩ : ∃ ε : ℝ, ε ≤ δ' * (1 - (2 : ℝ) ^ (p - 2)) / 2 ∧
      ε ≤ (1 - (2 : ℝ) ^ (p - 2)) / 2 ∧ 0 < ε :=
    ⟨min (δ' * (1 - (2 : ℝ) ^ (p - 2)) / 2) ((1 - (2 : ℝ) ^ (p - 2)) / 2),
      min_le_left _ _, min_le_right _ _,
      lt_min (by have := mul_pos hδ'0 hρ1'; linarith) (by linarith)⟩
  have hρε : (2 : ℝ) ^ (p - 2) * ε ≤ ε := by nlinarith
  have hq : (2 : ℝ) ^ (p - 2) * (1 + ε) ≤ (1 + (2 : ℝ) ^ (p - 2)) / 2 := by nlinarith
  filter_upwards [key ε hε (by linarith)] with r hr
  refine hr.trans (le_trans ?_ hδ')
  have hq1 : 0 < 1 - (2 : ℝ) ^ (p - 2) * (1 + ε) := by linarith
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (mul_nonneg hρpos.le (by linarith)),
    ← ENNReal.ofReal_inv_of_pos hq1, ← ENNReal.ofReal_mul hε.le]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_mul_inv, div_le_iff₀ hq1]
  have h1 : (1 - (2 : ℝ) ^ (p - 2)) / 2 ≤ 1 - (2 : ℝ) ^ (p - 2) * (1 + ε) := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hδ'0.le
  linarith

/-- The case `p = 0` of [kallenberg2021], Lemma 6.19, (6), in real form:
`x² P(|X| > x) = o(E[X²; |X| ≤ x])`. -/
theorem tendsto_sq_mul_tail_div {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) (hL : IsMonotoneSlowlyVarying (fun r ↦ (sqMomentLE P X r).toReal)) :
    Tendsto (fun x ↦ x ^ 2 * P.real {ω | x < |X ω|} / (sqMomentLE P X x).toReal)
      atTop (𝓝 0) := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_tail_moment_ratio hX hL (p := 0) (by norm_num))
  rw [ENNReal.toReal_zero] at h
  apply h.congr'
  filter_upwards with x
  have hI : ∫⁻ ω in {ω | x < |X ω|}, ENNReal.ofReal (|X ω| ^ (0 : ℝ)) ∂P =
      P {ω | x < |X ω|} := by
    simp only [Real.rpow_zero, ENNReal.ofReal_one]
    exact setLIntegral_one _
  simp only [Function.comp_apply, hI, sub_zero, Real.rpow_two]
  rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg x), measureReal_def]

/-- A variable that is not almost surely zero has an eventually positive truncated second
moment. -/
theorem eventually_pos_sqMomentLE {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hY : Measurable Y) (h : ¬ Y =ᵐ[P] 0) : ∀ᶠ r in atTop, 0 < (sqMomentLE P Y r).toReal := by
  have hex : ∃ n : ℕ, sqMomentLE P Y n ≠ 0 := by
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    apply h
    have hall : ∀ n : ℕ, ∀ᵐ ω ∂P, ω ∈ {ω | |Y ω| ≤ (n : ℝ)} → ENNReal.ofReal (Y ω ^ 2) = 0 :=
      fun n ↦ (setLIntegral_eq_zero_iff (measurableSet_abs_le hY n)
        (hY.pow_const 2).ennreal_ofReal).mp (hcon n)
    filter_upwards [ae_all_iff.mpr hall] with ω hω
    obtain ⟨n, hn⟩ := exists_nat_ge (|Y ω|)
    have h1 := hω n hn
    rw [ENNReal.ofReal_eq_zero] at h1
    have h2 : Y ω ^ 2 = 0 := le_antisymm h1 (sq_nonneg _)
    simpa using h2
  obtain ⟨n, hn⟩ := hex
  filter_upwards [eventually_ge_atTop (n : ℝ)] with r hr
  exact ENNReal.toReal_pos ((pos_iff_ne_zero.mpr hn).trans_le (sqMomentLE_mono P Y hr)).ne'
    (sqMomentLE_lt_top P Y r).ne

/-- The block second moment is bounded by the squared upper level times the tail. -/
theorem sqMomentBlock_le (P : Measure Ω) (Y : Ω → ℝ) (x s : ℝ) :
    sqMomentBlock P Y x s ≤ ENNReal.ofReal (s ^ 2) * P {ω | x < |Y ω|} := by
  unfold sqMomentBlock
  calc ∫⁻ ω in {ω | x < |Y ω| ∧ |Y ω| ≤ s}, ENNReal.ofReal (Y ω ^ 2) ∂P
      ≤ ∫⁻ ω in {ω | x < |Y ω| ∧ |Y ω| ≤ s}, ENNReal.ofReal (s ^ 2) ∂P := by
        apply setLIntegral_mono measurable_const
        intro ω hω
        apply ENNReal.ofReal_le_ofReal
        have h0 : 0 ≤ |Y ω| := abs_nonneg _
        have h1 : |Y ω| ≤ s := (show x < |Y ω| ∧ |Y ω| ≤ s from hω).2
        nlinarith [sq_abs (Y ω)]
    _ = ENNReal.ofReal (s ^ 2) * P {ω | x < |Y ω| ∧ |Y ω| ≤ s} := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (s ^ 2) * P {ω | x < |Y ω|} :=
        mul_le_mul_of_nonneg_left
          (measure_mono fun ω hω ↦ (show x < |Y ω| ∧ |Y ω| ≤ s from hω).1) zero_le

/-- The doubling increment of the truncated second moment is controlled by the tail. -/
theorem toReal_sqMomentLE_two_mul_le (P : Measure Ω) [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hY : Measurable Y) {x : ℝ} (hx : 0 ≤ x) :
    (sqMomentLE P Y (2 * x)).toReal ≤
      (sqMomentLE P Y x).toReal + 4 * x ^ 2 * P.real {ω | x < |Y ω|} := by
  have hsplit := sqMomentLE_add (P := P) hY (by linarith : x ≤ 2 * x)
  have hb := sqMomentBlock_le P Y x (2 * x)
  have hfin : ENNReal.ofReal ((2 * x) ^ 2) * P {ω | x < |Y ω|} ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _)
  rw [← hsplit, ENNReal.toReal_add (sqMomentLE_lt_top P Y x).ne (ne_top_of_le_ne_top hfin hb)]
  have h2 := ENNReal.toReal_mono hfin hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ← measureReal_def] at h2
  nlinarith [h2]

/-- Comparison of truncated second moments under a shift. -/
theorem toReal_sqMomentLE_le_shift (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) (m : ℝ) {x : ℝ} (hx : |m| ≤ x) :
    (sqMomentLE P X x).toReal ≤
      2 * (sqMomentLE P (fun ω ↦ X ω - m) (2 * x)).toReal + 2 * m ^ 2 := by
  have hsub : {ω | |X ω| ≤ x} ⊆ {ω | |X ω - m| ≤ 2 * x} := by
    intro ω hω
    have h1 : |X ω| ≤ x := hω
    show |X ω - m| ≤ 2 * x
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (X ω), le_abs_self (X ω), neg_abs_le m, le_abs_self m]
  have hle : sqMomentLE P X x ≤
      ENNReal.ofReal 2 * sqMomentLE P (fun ω ↦ X ω - m) (2 * x) + ENNReal.ofReal (2 * m ^ 2) := by
    unfold sqMomentLE
    calc ∫⁻ ω in {ω | |X ω| ≤ x}, ENNReal.ofReal (X ω ^ 2) ∂P
        ≤ ∫⁻ ω in {ω | |X ω| ≤ x}, (ENNReal.ofReal 2 * ENNReal.ofReal ((X ω - m) ^ 2) +
            ENNReal.ofReal (2 * m ^ 2)) ∂P := by
          refine setLIntegral_mono ?_ fun ω _ ↦ ?_
          · exact (measurable_const.mul ((hX.sub_const m).pow_const 2).ennreal_ofReal).add
              measurable_const
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ 2 * (X ω - m) ^ 2)
              (by positivity : (0 : ℝ) ≤ 2 * m ^ 2)]
          apply ENNReal.ofReal_le_ofReal
          nlinarith [sq_nonneg (X ω - 2 * m)]
      _ = ∫⁻ ω in {ω | |X ω| ≤ x}, ENNReal.ofReal 2 * ENNReal.ofReal ((X ω - m) ^ 2) ∂P +
            ∫⁻ _ in {ω | |X ω| ≤ x}, ENNReal.ofReal (2 * m ^ 2) ∂P :=
          lintegral_add_right _ measurable_const
      _ ≤ ENNReal.ofReal 2 *
            ∫⁻ ω in {ω | |X ω - m| ≤ 2 * x}, ENNReal.ofReal ((X ω - m) ^ 2) ∂P +
            ENNReal.ofReal (2 * m ^ 2) := by
          apply add_le_add
          · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact mul_le_mul_of_nonneg_left (lintegral_mono_set hsub) zero_le
          · rw [setLIntegral_const]
            calc ENNReal.ofReal (2 * m ^ 2) * P {ω | |X ω| ≤ x}
                ≤ ENNReal.ofReal (2 * m ^ 2) * 1 :=
                  mul_le_mul_of_nonneg_left prob_le_one zero_le
              _ = ENNReal.ofReal (2 * m ^ 2) := mul_one _
  have hfin1 : ENNReal.ofReal 2 * sqMomentLE P (fun ω ↦ X ω - m) (2 * x) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (sqMomentLE_lt_top P _ _).ne
  have hfin : ENNReal.ofReal 2 * sqMomentLE P (fun ω ↦ X ω - m) (2 * x) +
      ENNReal.ofReal (2 * m ^ 2) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hfin1, ENNReal.ofReal_ne_top⟩
  have h := ENNReal.toReal_mono hfin hle
  rwa [ENNReal.toReal_add hfin1 ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * m ^ 2)] at h

/-- Real-arithmetic step of the shift argument in [kallenberg2021], Lemma 6.19. -/
theorem shift_ratio_aux {a1 a2 t T x y A Ly Lx M δ : ℝ} (h1 : a2 ≤ a1 + 4 * x ^ 2 * t)
    (h2 : t ≤ T) (ht : 0 ≤ t) (h3 : x ^ 2 ≤ 4 * y ^ 2) (h4 : y ^ 2 * T = A * Ly)
    (h5 : Ly ≤ Lx) (h6 : Lx ≤ 2 * a2 + M) (hδ : 0 < δ) (h7 : δ ≤ a2) (hA : 0 ≤ A)
    (hM : 0 ≤ M) : 1 - 16 * (2 + M / δ) * A ≤ a1 / a2 := by
  have ha2 : 0 < a2 := hδ.trans_le h7
  have hT : 0 ≤ T := ht.trans h2
  have s1 : 4 * x ^ 2 * t ≤ 16 * (y ^ 2 * T) := by
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h2), mul_nonneg (sub_nonneg.mpr h3) hT]
  have s2 : A * Ly ≤ A * (2 * a2 + M) := mul_le_mul_of_nonneg_left (h5.trans h6) hA
  have s3 : M ≤ M / δ * a2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    exact mul_le_mul_of_nonneg_left h7 hM
  have s4 : A * (2 * a2 + M) ≤ (2 + M / δ) * A * a2 := by
    nlinarith [mul_le_mul_of_nonneg_left s3 hA]
  rw [le_div_iff₀ ha2]
  nlinarith

/-- [kallenberg2021], Lemma 6.19, first claim: slow variation of the truncated second moment
survives every shift of a nondegenerate variable. -/
theorem isMonotoneSlowlyVarying_shift {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) (hnd : ¬ ∃ c : ℝ, X =ᵐ[P] fun _ ↦ c)
    (hL : IsMonotoneSlowlyVarying (fun r ↦ (sqMomentLE P X r).toReal)) (m : ℝ) :
    IsMonotoneSlowlyVarying (fun r ↦ (sqMomentLE P (fun ω ↦ X ω - m) r).toReal) := by
  have hY : Measurable (fun ω ↦ X ω - m) := hX.sub_const m
  have hYnz : ¬ (fun ω ↦ X ω - m) =ᵐ[P] 0 := by
    intro h
    apply hnd
    refine ⟨m, ?_⟩
    filter_upwards [h] with ω hω
    have h' : X ω - m = 0 := hω
    linarith
  have hposY := eventually_pos_sqMomentLE hY hYnz
  have hA := tendsto_sq_mul_tail_div hX hL
  apply isMonotoneSlowlyVarying_of_tendsto_two
  · intro r s hrs
    exact ENNReal.toReal_mono (sqMomentLE_lt_top P _ s).ne (sqMomentLE_mono P _ hrs)
  · exact fun r ↦ ENNReal.toReal_nonneg
  · exact hposY
  · have hshift : Tendsto (fun x : ℝ ↦ x - |m|) atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ ⟨b + |m|, fun x hx ↦ by linarith⟩
    have hAy : Tendsto (fun x ↦ (x - |m|) ^ 2 * P.real {ω | x - |m| < |X ω|} /
        (sqMomentLE P X (x - |m|)).toReal) atTop (𝓝 0) := hA.comp hshift
    have hposXy : ∀ᶠ x in atTop, 0 < (sqMomentLE P X (x - |m|)).toReal :=
      hshift.eventually (hL.2.2.1 : ∀ᶠ x in atTop, 0 < (sqMomentLE P X x).toReal)
    obtain ⟨x0, hx0⟩ := eventually_atTop.mp hposY
    have hδ : 0 < (sqMomentLE P (fun ω ↦ X ω - m) x0).toReal := hx0 x0 le_rfl
    have hlow : Tendsto (fun x ↦ 1 - 16 * (2 + 2 * m ^ 2 /
        (sqMomentLE P (fun ω ↦ X ω - m) x0).toReal) *
        ((x - |m|) ^ 2 * P.real {ω | x - |m| < |X ω|} / (sqMomentLE P X (x - |m|)).toReal))
        atTop (𝓝 1) := by
      have h := (hAy.const_mul (16 * (2 + 2 * m ^ 2 /
        (sqMomentLE P (fun ω ↦ X ω - m) x0).toReal))).const_sub 1
      rw [mul_zero, sub_zero] at h
      exact h
    have hinv : Tendsto (fun x ↦ (sqMomentLE P (fun ω ↦ X ω - m) x).toReal /
        (sqMomentLE P (fun ω ↦ X ω - m) (2 * x)).toReal) atTop (𝓝 1) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      · filter_upwards [hposXy, eventually_ge_atTop x0, eventually_ge_atTop (2 * |m|),
          eventually_ge_atTop 0] with x hxpos hxx0 hxm hx0'
        have hm0 := abs_nonneg m
        apply shift_ratio_aux (toReal_sqMomentLE_two_mul_le P hY hx0')
          (measureReal_mono fun ω hω ↦ ?_) measureReal_nonneg (by nlinarith)
          (div_mul_cancel₀ _ hxpos.ne').symm (hL.1 (by linarith))
          (toReal_sqMomentLE_le_shift P hX m (by linarith)) hδ
          (ENNReal.toReal_mono (sqMomentLE_lt_top P _ _).ne (sqMomentLE_mono P _ (by linarith)))
          (div_nonneg (mul_nonneg (sq_nonneg _) measureReal_nonneg) ENNReal.toReal_nonneg)
          (by positivity)
        have h1 : x < |X ω - m| := hω
        show x - |m| < |X ω|
        have h2 : |X ω - m| ≤ |X ω| + |m| := abs_le.mpr
          ⟨by linarith [neg_abs_le (X ω), le_abs_self m],
            by linarith [le_abs_self (X ω), neg_abs_le m]⟩
        linarith
      · filter_upwards [eventually_ge_atTop x0, eventually_ge_atTop 0] with x hxx0 hx0'
        have h2pos : 0 < (sqMomentLE P (fun ω ↦ X ω - m) (2 * x)).toReal := hx0 _ (by linarith)
        rw [div_le_one h2pos]
        exact ENNReal.toReal_mono (sqMomentLE_lt_top P _ _).ne (sqMomentLE_mono P _ (by linarith))
    have h := hinv.inv₀ one_ne_zero
    rw [inv_one] at h
    apply h.congr'
    filter_upwards with x
    rw [inv_div]

/-! ### Real-analysis lemmas on powers -/

/-- If `qₙⁿ → γ > 0` with `0 ≤ qₙ ≤ 1`, then `n (1 - qₙ) → -log γ`. -/
theorem tendsto_mul_one_sub_of_tendsto_pow {q : ℕ → ℝ} {γ : ℝ} (hq0 : ∀ n, 0 ≤ q n)
    (hγ : 0 < γ) (h : Tendsto (fun n ↦ q n ^ n) atTop (𝓝 γ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - q n)) atTop (𝓝 (-Real.log γ)) := by
  have hpos : ∀ᶠ n in atTop, 0 < q n := by
    filter_upwards [h.eventually (lt_mem_nhds (half_lt_self hγ)), eventually_ge_atTop 1]
      with n hn hn1
    rcases (hq0 n).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_pow (by omega)] at hn
      linarith
  have hlog : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (q n)) atTop (𝓝 (Real.log γ)) := by
    have h1 := (Real.continuousAt_log hγ.ne').tendsto.comp h
    apply h1.congr'
    filter_upwards with n
    simp [Real.log_pow]
  have hq : Tendsto q atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log (q n)) atTop (𝓝 0) := by
      have h2 := hlog.div_atTop tendsto_natCast_atTop_atTop
      apply h2.congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_div_cancel_left₀ _ hn0]
    have h2 := (Real.continuous_exp.tendsto 0).comp h1
    rw [Real.exp_zero] at h2
    apply h2.congr'
    filter_upwards [hpos] with n hn
    simp [Real.exp_log hn]
  have hup : Tendsto (fun n : ℕ ↦ -((n : ℝ) * Real.log (q n))) atTop (𝓝 (-Real.log γ)) := hlog.neg
  have hlow : Tendsto (fun n : ℕ ↦ q n * -((n : ℝ) * Real.log (q n))) atTop
      (𝓝 (1 * -Real.log γ)) := hq.mul hup
  rw [one_mul] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup
  · filter_upwards [hpos] with n hn
    have hl : -Real.log (q n) ≤ 1 / q n - 1 := by
      have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hn)
      rw [one_div, Real.log_inv] at h1
      rw [one_div]
      exact h1
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h2 : q n * (-Real.log (q n)) ≤ 1 - q n := by
      have h3 := mul_le_mul_of_nonneg_left hl hn.le
      rw [mul_sub, mul_one_div_cancel hn.ne', mul_one] at h3
      exact h3
    nlinarith [mul_le_mul_of_nonneg_left h2 hn0]
  · filter_upwards [hpos] with n hn
    have hl : Real.log (q n) ≤ q n - 1 := Real.log_le_sub_one_of_pos hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_le_mul_of_nonneg_left (show 1 - q n ≤ -Real.log (q n) by linarith) hn0]

/-- If `β ≤ qⁿ` with `0 ≤ q` and `β > 0`, then `n (1 - q) ≤ -log β`. -/
theorem nat_mul_one_sub_le_neg_log {q β : ℝ} {n : ℕ} (hq0 : 0 ≤ q) (hβ : 0 < β)
    (h : β ≤ q ^ n) : (n : ℝ) * (1 - q) ≤ -Real.log β := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero] at h
    simp only [Nat.cast_zero, zero_mul]
    linarith [Real.log_nonpos hβ.le h]
  have hq : 0 < q := by
    rcases hq0.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_pow hn.ne'] at h
      linarith
  have h1 : Real.log β ≤ n * Real.log q := by
    rw [← Real.log_pow]
    exact Real.log_le_log hβ h
  have h2 : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos hq
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_le_mul_of_nonneg_left h2 hn0]

/-- `n (1 - cos (y / √n)) → y² / 2`. -/
theorem tendsto_nat_mul_one_sub_cos (y : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - Real.cos ((Real.sqrt n)⁻¹ * y))) atTop
      (𝓝 (y ^ 2 / 2)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hg : Tendsto (fun n : ℕ ↦ 5 / 96 * y ^ 4 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ hg
  have hx : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ * y) atTop (𝓝 0) := by
    rw [← zero_mul y]
    exact (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const y
  filter_upwards [hx.eventually (Metric.closedBall_mem_nhds 0 one_pos), eventually_ge_atTop 1]
    with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have habs : |(Real.sqrt n)⁻¹ * y| ≤ 1 := by
    have h1 := Metric.mem_closedBall.mp hn
    rwa [Real.dist_eq, sub_zero] at h1
  have hb := Real.cos_bound habs
  have hsq : ((Real.sqrt n)⁻¹ * y) ^ 2 = y ^ 2 / n := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hn0.le]
    ring
  have h4 : |(Real.sqrt n)⁻¹ * y| ^ 4 = y ^ 4 / n ^ 2 := by
    rw [show |(Real.sqrt n)⁻¹ * y| ^ 4 = (|(Real.sqrt n)⁻¹ * y| ^ 2) ^ 2 by ring, sq_abs, hsq]
    ring
  have hkey : (n : ℝ) * (1 - Real.cos ((Real.sqrt n)⁻¹ * y)) - y ^ 2 / 2 =
      -(n * (Real.cos ((Real.sqrt n)⁻¹ * y) - (1 - ((Real.sqrt n)⁻¹ * y) ^ 2 / 2))) := by
    have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
    have h5 : (n : ℝ) * (((Real.sqrt n)⁻¹ * y) ^ 2 / 2) = y ^ 2 / 2 := by
      rw [hsq]
      field_simp
    linear_combination h5
  rw [Real.norm_eq_abs, hkey, abs_neg, abs_mul, abs_of_pos hn0]
  calc (n : ℝ) * |Real.cos ((Real.sqrt n)⁻¹ * y) - (1 - ((Real.sqrt n)⁻¹ * y) ^ 2 / 2)|
      ≤ n * (|(Real.sqrt n)⁻¹ * y| ^ 4 * (5 / 96)) := mul_le_mul_of_nonneg_left hb hn0.le
    _ = 5 / 96 * y ^ 4 / n := by
      rw [h4]
      field_simp

/-! ### Characteristic functions of normalized sums -/

section CharFun

variable {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}

/-- Characteristic function of a scaled centered sum of i.i.d. variables. -/
theorem charFun_map_mul_sum_sub [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (a m t : ℝ) (n : ℕ) :
    charFun (P.map (fun ω ↦ a * ∑ k ∈ Finset.range n, (X k ω - m))) t =
      (charFun (P.map (fun ω ↦ X 0 ω - m)) (a * t)) ^ n := by
  have mY : ∀ k, AEMeasurable (fun ω ↦ X k ω - m) P := fun k ↦ ((hX k).sub_const m).aemeasurable
  have hindY : iIndepFun (fun k ω ↦ X k ω - m) P :=
    hind.comp (fun _ x ↦ x - m) (fun _ ↦ by fun_prop)
  have hidY : ∀ k, IdentDistrib (fun ω ↦ X k ω - m) (fun ω ↦ X 0 ω - m) P P :=
    fun k ↦ (hid k).comp (u := fun x ↦ x - m) (by fun_prop)
  rw [charFun_map_mul_comp, (hindY.restrict _).charFun_map_fun_finsetSum_eq_prod (fun _ _ ↦ mY _)]
  · simp [fun k ↦ (hidY k).map_eq]
  · exact Finset.aemeasurable_fun_sum _ fun _ _ ↦ mY _

/-- A translation does not change the modulus of a characteristic function. -/
theorem norm_charFun_map_sub_const (μ : Measure ℝ) (m s : ℝ) :
    ‖charFun (μ.map (fun x ↦ x - m)) s‖ = ‖charFun μ s‖ := by
  have h : (fun x : ℝ ↦ x - m) = (· + (-m)) := by
    funext x
    ring
  rw [h, charFun_map_add_const, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Modulus of the characteristic function of a scaled centered sum of i.i.d. variables. -/
theorem norm_charFun_map_mul_sum_sub [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (a m t : ℝ) (n : ℕ) :
    ‖charFun (P.map (fun ω ↦ a * ∑ k ∈ Finset.range n, (X k ω - m))) t‖ =
      ‖charFun (P.map (X 0)) (a * t)‖ ^ n := by
  rw [charFun_map_mul_sum_sub hX hind hid, norm_pow]
  congr 1
  have hmap : P.map (fun ω ↦ X 0 ω - m) = (P.map (X 0)).map (fun x ↦ x - m) := by
    rw [Measure.map_map (by fun_prop : Measurable fun x : ℝ ↦ x - m) (hX 0)]
    rfl
  rw [hmap, norm_charFun_map_sub_const]

/-- Modulus of the standard Gaussian characteristic function. -/
theorem norm_charFun_gaussianReal_zero_one (t : ℝ) :
    ‖charFun (gaussianReal 0 1) t‖ = Real.exp (-t ^ 2 / 2) := by
  rw [charFun_gaussianReal, Complex.norm_exp]
  congr 1
  convert Complex.ofReal_re (-t ^ 2 / 2) using 2
  push_cast
  ring

/-- Under a Gaussian limit of normalized centered sums, the moduli of the characteristic
functions converge. -/
theorem tendsto_norm_charFun_pow [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hZlaw : HasLaw Z (gaussianReal 0 1) Q)
    {a m : ℕ → ℝ}
    (hlim : TendstoInDistribution (fun (n : ℕ) ω ↦ a n * ∑ k ∈ Finset.range n, (X k ω - m n))
      atTop Z (fun _ ↦ P) Q) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ ‖charFun (P.map (X 0)) (a n * t)‖ ^ n) atTop
      (𝓝 (Real.exp (-t ^ 2 / 2))) := by
  have h := (hlim.tendsto_charFun t).norm
  rw [hZlaw.map_eq, norm_charFun_gaussianReal_zero_one] at h
  refine h.congr fun n ↦ ?_
  exact norm_charFun_map_mul_sum_sub hX hind hid (a n) (m n) t n

/-- The characteristic function of a symmetrized variable is the squared modulus. -/
theorem charFun_map_sub_of_indep [IsProbabilityMeasure P] {X0 X1 : Ω → ℝ}
    (h0 : Measurable X0) (h1 : Measurable X1) (hind : IndepFun X0 X1 P)
    (hid : IdentDistrib X1 X0 P P) (s : ℝ) :
    charFun (P.map (fun ω ↦ X0 ω - X1 ω)) s = ((‖charFun (P.map X0) s‖ ^ 2 : ℝ) : ℂ) := by
  have hneg : charFun (P.map (fun ω ↦ -X1 ω)) s = (starRingEnd ℂ) (charFun (P.map X0) s) := by
    have e : (fun ω ↦ -X1 ω) = fun ω ↦ (-1 : ℝ) * X1 ω := by
      funext ω
      ring
    rw [e, charFun_map_mul_comp h1.aemeasurable, hid.map_eq, neg_one_mul, charFun_neg]
  have e2 : (fun ω ↦ X0 ω - X1 ω) = fun ω ↦ X0 ω + -X1 ω := by
    funext ω
    ring
  rw [e2, IndepFun.charFun_map_fun_add_eq_mul h0.aemeasurable
    (show AEMeasurable (fun ω ↦ -X1 ω) P from h1.neg.aemeasurable)
    (hind.comp measurable_id measurable_neg), Pi.mul_apply, hneg, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

/-- The real part of the symmetrized characteristic function. -/
theorem integral_cos_mul_sub [IsProbabilityMeasure P] {X0 X1 : Ω → ℝ}
    (h0 : Measurable X0) (h1 : Measurable X1) (hind : IndepFun X0 X1 P)
    (hid : IdentDistrib X1 X0 P P) (s : ℝ) :
    ∫ ω, Real.cos (s * (X0 ω - X1 ω)) ∂P = ‖charFun (P.map X0) s‖ ^ 2 := by
  have h := congrArg Complex.re (charFun_map_sub_of_indep h0 h1 hind hid s)
  rw [Complex.ofReal_re, charFun_apply_real,
    integral_map (show AEMeasurable (fun ω ↦ X0 ω - X1 ω) P from (h0.sub h1).aemeasurable)
      (by fun_prop)] at h
  rw [← h]
  have hint : Integrable (fun ω ↦ Complex.exp (↑s * ↑(X0 ω - X1 ω) * Complex.I)) P := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω ↦ ?_)
    · exact (by fun_prop : Measurable fun ω ↦
        Complex.exp (↑s * ↑(X0 ω - X1 ω) * Complex.I)).aestronglyMeasurable
    · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
  congr 1
  funext ω
  rw [Complex.reCLM_apply, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Fatou's lemma for the symmetrized variable: a bounded normalized cosine deficit forces a
finite second moment. -/
theorem lintegral_sq_lt_top_of_tendsto [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : Measurable Y)
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - ∫ ω, Real.cos ((Real.sqrt n)⁻¹ * Y ω) ∂P))
      atTop (𝓝 1)) :
    ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P < ∞ := by
  have hpt : ∀ ω, Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((n : ℝ) * (1 - Real.cos ((Real.sqrt n)⁻¹ * Y ω)))) atTop
      (𝓝 (ENNReal.ofReal (Y ω ^ 2 / 2))) :=
    fun ω ↦ (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_nat_mul_one_sub_cos (Y ω))
  have hmeas : ∀ n : ℕ, Measurable (fun ω ↦
      ENNReal.ofReal ((n : ℝ) * (1 - Real.cos ((Real.sqrt n)⁻¹ * Y ω)))) :=
    fun n ↦ by fun_prop
  have hfatou : ∫⁻ ω, liminf (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) * (1 - Real.cos ((Real.sqrt n)⁻¹ * Y ω)))) atTop ∂P ≤
      liminf (fun n : ℕ ↦ ∫⁻ ω,
        ENNReal.ofReal ((n : ℝ) * (1 - Real.cos ((Real.sqrt n)⁻¹ * Y ω))) ∂P) atTop :=
    lintegral_liminf_le hmeas
  have hint : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal ((n : ℝ) * (1 - Real.cos ((Real.sqrt n)⁻¹ * Y ω))) ∂P
      = ENNReal.ofReal ((n : ℝ) * (1 - ∫ ω, Real.cos ((Real.sqrt n)⁻¹ * Y ω) ∂P)) := by
    intro n
    have hI : Integrable (fun ω ↦ Real.cos ((Real.sqrt n)⁻¹ * Y ω)) P :=
      Integrable.of_bound (by fun_prop : Measurable fun ω ↦
        Real.cos ((Real.sqrt n)⁻¹ * Y ω)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by simpa using Real.abs_cos_le_one ((Real.sqrt n)⁻¹ * Y ω))
    rw [← ofReal_integral_eq_lintegral_ofReal
      (show Integrable (fun ω ↦ (n : ℝ) * (1 - Real.cos ((Real.sqrt n)⁻¹ * Y ω))) P from
        ((integrable_const 1).sub hI).const_mul _)
      (ae_of_all _ fun ω ↦ mul_nonneg (Nat.cast_nonneg n)
        (sub_nonneg.mpr (Real.cos_le_one _)))]
    congr 1
    rw [integral_const_mul, integral_sub (integrable_const 1) hI]
    simp
  have hle : ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2 / 2) ∂P ≤ ENNReal.ofReal 1 := by
    calc ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2 / 2) ∂P
        = ∫⁻ ω, liminf (fun n : ℕ ↦
            ENNReal.ofReal ((n : ℝ) * (1 - Real.cos ((Real.sqrt n)⁻¹ * Y ω)))) atTop ∂P :=
          lintegral_congr fun ω ↦ (hpt ω).liminf_eq.symm
      _ ≤ _ := hfatou
      _ = liminf (fun n : ℕ ↦
            ENNReal.ofReal ((n : ℝ) * (1 - ∫ ω, Real.cos ((Real.sqrt n)⁻¹ * Y ω) ∂P))) atTop := by
          simp_rw [hint]
      _ = ENNReal.ofReal 1 := (ENNReal.tendsto_ofReal h).liminf_eq
  calc ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P
      = ∫⁻ ω, ENNReal.ofReal 2 * ENNReal.ofReal (Y ω ^ 2 / 2) ∂P := by
        congr 1
        funext ω
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
    _ = ENNReal.ofReal 2 * ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2 / 2) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal 1 := by gcongr
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- A finite second moment of the symmetrized variable gives a finite second moment. -/
theorem lintegral_sq_lt_top_of_sub [IsProbabilityMeasure P] {X0 X1 : Ω → ℝ}
    (h0 : Measurable X0) (h1 : Measurable X1) (hind : IndepFun X0 X1 P)
    (h : ∫⁻ ω, ENNReal.ofReal ((X0 ω - X1 ω) ^ 2) ∂P < ∞) :
    ∫⁻ ω, ENNReal.ofReal (X0 ω ^ 2) ∂P < ∞ := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, P {ω | |X1 ω| ≤ K} ≠ 0 := by
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    have hU : (⋃ K : ℕ, {ω | |X1 ω| ≤ K}) = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact exists_nat_ge _
    have h2 : P (⋃ K : ℕ, {ω | |X1 ω| ≤ K}) = 0 := measure_iUnion_null hcon
    rw [hU, measure_univ] at h2
    exact one_ne_zero h2
  have hf : Measurable fun x : ℝ ↦ ENNReal.ofReal (max (|x| - K) 0 ^ 2) :=
    (((continuous_abs.sub continuous_const).max continuous_const).pow 2).measurable.ennreal_ofReal
  have hS : MeasurableSet {y : ℝ | |y| ≤ K} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hg : Measurable fun y : ℝ ↦ Set.indicator {y : ℝ | |y| ≤ K} (fun _ ↦ (1 : ℝ≥0∞)) y :=
    measurable_const.indicator hS
  have hindfg := hind.comp hf hg
  have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hf.comp h0) (hg.comp h1)
    hindfg
  have hle : ∫⁻ ω, ((fun x : ℝ ↦ ENNReal.ofReal (max (|x| - K) 0 ^ 2)) ∘ X0 *
      (fun y : ℝ ↦ Set.indicator {y : ℝ | |y| ≤ K} (fun _ ↦ (1 : ℝ≥0∞)) y) ∘ X1) ω ∂P ≤
      ∫⁻ ω, ENNReal.ofReal ((X0 ω - X1 ω) ^ 2) ∂P := by
    apply lintegral_mono
    intro ω
    simp only [Pi.mul_apply, Function.comp_apply]
    by_cases hω : |X1 ω| ≤ K
    · simp only [Set.indicator_of_mem (show X1 ω ∈ {y : ℝ | |y| ≤ K} from hω), mul_one]
      apply ENNReal.ofReal_le_ofReal
      have hm : 0 ≤ max (|X0 ω| - K) 0 := le_max_right _ _
      have hm2 : max (|X0 ω| - K) 0 ≤ |X0 ω - X1 ω| :=
        max_le (by linarith [abs_sub_abs_le_abs_sub (X0 ω) (X1 ω)]) (abs_nonneg _)
      calc max (|X0 ω| - K) 0 ^ 2 ≤ |X0 ω - X1 ω| ^ 2 := pow_le_pow_left₀ hm hm2 2
        _ = (X0 ω - X1 ω) ^ 2 := sq_abs _
    · simp only [Set.indicator_of_notMem (show X1 ω ∉ {y : ℝ | |y| ≤ K} from hω), mul_zero]
      exact zero_le
  have hgint : ∫⁻ ω, ((fun y : ℝ ↦ Set.indicator {y : ℝ | |y| ≤ K} (fun _ ↦ (1 : ℝ≥0∞)) y) ∘
      X1) ω ∂P = P {ω | |X1 ω| ≤ K} := by
    have e : ((fun y : ℝ ↦ Set.indicator {y : ℝ | |y| ≤ K} (fun _ ↦ (1 : ℝ≥0∞)) y) ∘ X1) =
        Set.indicator {ω | |X1 ω| ≤ K} (fun _ ↦ 1) := by
      funext ω
      simp only [Function.comp_apply, Set.indicator, Set.mem_ofPred_eq]
    rw [e, lintegral_indicator (measurableSet_abs_le h1 _), setLIntegral_const, one_mul]
  rw [hmul, hgint] at hle
  have hfin : ∫⁻ ω, ((fun x : ℝ ↦ ENNReal.ofReal (max (|x| - K) 0 ^ 2)) ∘ X0) ω ∂P < ∞ :=
    ENNReal.lt_top_of_mul_ne_top_left (hle.trans_lt h).ne hK
  calc ∫⁻ ω, ENNReal.ofReal (X0 ω ^ 2) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal 2 * ((fun x : ℝ ↦ ENNReal.ofReal (max (|x| - K) 0 ^ 2)) ∘ X0) ω +
          ENNReal.ofReal (2 * (K : ℝ) ^ 2)) ∂P := by
        apply lintegral_mono
        intro ω
        simp only [Function.comp_apply]
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ 2 * max (|X0 ω| - K) 0 ^ 2)
            (by positivity : (0 : ℝ) ≤ 2 * (K : ℝ) ^ 2)]
        apply ENNReal.ofReal_le_ofReal
        have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        rcases le_total (|X0 ω| - K) 0 with h' | h'
        · rw [max_eq_right h']
          nlinarith [sq_abs (X0 ω), abs_nonneg (X0 ω)]
        · rw [max_eq_left h']
          nlinarith [sq_abs (X0 ω), sq_nonneg (|X0 ω| - K - K)]
    _ = ENNReal.ofReal 2 * ∫⁻ ω, ((fun x : ℝ ↦ ENNReal.ofReal (max (|x| - K) 0 ^ 2)) ∘ X0) ω ∂P +
          ENNReal.ofReal (2 * (K : ℝ) ^ 2) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (hf.comp h0),
          lintegral_const, measure_univ, mul_one]
    _ < ∞ := ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin, ENNReal.ofReal_lt_top⟩

/-- [kallenberg2021], Theorem 6.18, final necessity: an uncentered square-root Gaussian limit
forces mean zero and unit second moment. -/
theorem sqrt_necessity_aux [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hZlaw : HasLaw Z (gaussianReal 0 1) Q)
    (hlim : TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ *
      ∑ k ∈ Finset.range n, X k ω) atTop Z (fun _ ↦ P) Q) :
    Integrable (X 0) P ∧ Integrable (fun ω ↦ (X 0 ω) ^ 2) P ∧
      (∫ ω, X 0 ω ∂P = 0) ∧ (∫ ω, (X 0 ω) ^ 2 ∂P = 1) := by
  have hind01 : IndepFun (X 0) (X 1) P := hind.indepFun (by decide)
  -- step 1: characteristic functions
  have hlim' : TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ *
      ∑ k ∈ Finset.range n, (X k ω - (fun _ ↦ (0 : ℝ)) n)) atTop Z (fun _ ↦ P) Q := by
    simpa using hlim
  have hcf := tendsto_norm_charFun_pow hX hind hid hZlaw hlim' 1
  simp only [mul_one, one_pow] at hcf
  have hsq : Tendsto (fun n : ℕ ↦ (‖charFun (P.map (X 0)) (Real.sqrt n)⁻¹‖ ^ 2) ^ n) atTop
      (𝓝 (Real.exp (-1))) := by
    have h2 := hcf.pow 2
    rw [← Real.exp_nat_mul] at h2
    convert h2 using 2 with n
    · ring
    · ring_nf
  have hdef := tendsto_mul_one_sub_of_tendsto_pow (fun n ↦ by positivity) (Real.exp_pos _) hsq
  rw [Real.log_exp, neg_neg] at hdef
  have hcos : Tendsto (fun n : ℕ ↦ (n : ℝ) *
      (1 - ∫ ω, Real.cos ((Real.sqrt n)⁻¹ * (X 0 ω - X 1 ω)) ∂P)) atTop (𝓝 1) := by
    refine hdef.congr fun n ↦ ?_
    rw [integral_cos_mul_sub (hX 0) (hX 1) hind01 (hid 1)]
  -- step 2: finite second moment
  have hfin := lintegral_sq_lt_top_of_sub (hX 0) (hX 1) hind01
    (lintegral_sq_lt_top_of_tendsto (Y := fun ω ↦ X 0 ω - X 1 ω) ((hX 0).sub (hX 1)) hcos)
  have hInt2 : Integrable (fun ω ↦ X 0 ω ^ 2) P :=
    ⟨((hX 0).pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ sq_nonneg _)).mpr hfin⟩
  have hmem : MemLp (X 0) 2 P :=
    (memLp_two_iff_integrable_sq (hX 0).aestronglyMeasurable).mpr hInt2
  have hInt1 : Integrable (X 0) P := memLp_one_iff_integrable.1 (hmem.mono_exponent (by norm_num))
  -- step 3: mean zero, by the strong law and Slutsky's theorem
  have hslln := ProbabilityTheory.strong_law_ae_real X hInt1 (fun i j hij ↦ hind.indepFun hij) hid
  have hd1 : TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop
      (fun _ ↦ ∫ ω, X 0 ω ∂P) (fun _ ↦ P) P :=
    tendstoInDistribution_of_ae_tendsto
      (fun n ↦ (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hX i).aemeasurable).div_const _)
      aemeasurable_const hslln
  have hsqrt0 : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hYm : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) ↦ (Real.sqrt n)⁻¹) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (ae_of_all _ fun _ ↦ hsqrt0)
  have hd2 := hlim.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ ↦ p.2 * p.1) (by fun_prop) hYm (fun _ ↦ aemeasurable_const)
  have hd2' : TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop
      (fun _ ↦ (0 : ℝ)) (fun _ ↦ P) Q := by
    refine TendstoInDistribution.congr (fun n ↦ ae_of_all _ fun ω ↦ ?_)
      (ae_of_all _ fun ω ↦ ?_) hd2
    · dsimp only
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), div_eq_inv_mul]
    · simp
  have huniq := tendstoInDistribution_unique _ hd2' hd1
  have hmean : ∫ ω, X 0 ω ∂P = 0 := by
    have hm := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) huniq
    simp only [Measure.map_const, measure_univ, one_smul, integral_dirac] at hm
    exact hm.symm
  -- step 4: unit second moment, by the central limit theorem and uniqueness
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (P' := gaussianReal 0 (Var[X 0; P]).toNNReal) (Y := id) HasLaw.id hmem hind hid
  rw [hmean] at hclt
  simp only [mul_zero, sub_zero] at hclt
  have huniq2 := tendstoInDistribution_unique _ hlim hclt
  rw [hZlaw.map_eq, Measure.map_id] at huniq2
  have hv := congrArg (fun μ : Measure ℝ ↦ Var[id; μ]) huniq2
  simp only [variance_id_gaussianReal, NNReal.coe_one] at hv
  have hvar : Var[X 0; P] = 1 := by
    rw [Real.coe_toNNReal', max_eq_left (variance_nonneg _ _)] at hv
    exact hv.symm
  refine ⟨hInt1, hInt2, hmean, ?_⟩
  have h := variance_eq_sub hmem
  rw [hvar, hmean] at h
  have h' : ∫ ω, (X 0 ^ 2) ω ∂P = 1 := by linarith
  simpa using h'

end CharFun

/-! ### Sufficiency: slow variation gives a Gaussian limit -/

/-- Taylor bound of order two for the imaginary exponential. -/
theorem norm_exp_sub_one_sub_add_le (u : ℝ) :
    ‖Complex.exp (↑u * Complex.I) - 1 - ↑u * Complex.I + ((u ^ 2 / 2 : ℝ) : ℂ)‖ ≤
      |u| ^ 3 / 6 := by
  have h := Kallenberg.exp_mul_I_taylor_bound u 2
  have hsum : ∑ k ∈ Finset.range (2 + 1), ((u : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ) =
      1 + ↑u * Complex.I + ((u : ℂ) * Complex.I) ^ 2 / 2 := by
    simp [Finset.sum_range_succ]
  have hI : ((u : ℂ) * Complex.I) ^ 2 / 2 = -((u ^ 2 / 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  rw [hsum, hI] at h
  have e : Complex.exp (↑u * Complex.I) - 1 - ↑u * Complex.I + ((u ^ 2 / 2 : ℝ) : ℂ) =
      Complex.exp (↑u * Complex.I) - (1 + ↑u * Complex.I + -((u ^ 2 / 2 : ℝ) : ℂ)) := by ring
  have hf : (Nat.factorial (2 + 1) : ℝ) = 6 := by
    rw [show Nat.factorial (2 + 1) = 6 by decide]
    norm_num
  rw [e]
  refine h.trans ((min_le_right _ _).trans_eq ?_)
  rw [hf]

/-- Taylor bound of order one for the imaginary exponential. -/
theorem norm_exp_sub_one_sub_le (u : ℝ) :
    ‖Complex.exp (↑u * Complex.I) - 1 - ↑u * Complex.I‖ ≤ 2 * |u| := by
  have h := Kallenberg.exp_mul_I_taylor_bound u 1
  have hsum : ∑ k ∈ Finset.range (1 + 1), ((u : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ) =
      1 + ↑u * Complex.I := by
    simp [Finset.sum_range_succ]
  rw [hsum, sub_add_eq_sub_sub] at h
  refine h.trans ((min_le_left _ _).trans_eq ?_)
  simp

/-- The truncated second moment as a Bochner integral. -/
theorem toReal_sqMomentLE_eq_integral (P : Measure Ω) {Y : Ω → ℝ} (hY : Measurable Y) (c : ℝ) :
    (sqMomentLE P Y c).toReal = ∫ ω in {ω | |Y ω| ≤ c}, Y ω ^ 2 ∂P :=
  (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    (hY.pow_const 2).aestronglyMeasurable).symm

/-- Splitting a set integral over `{|Y| ≤ s}` at a lower level `r`. -/
theorem setLIntegral_abs_le_split {P : Measure Ω} {Y : Ω → ℝ} (hY : Measurable Y) {r s : ℝ}
    (hrs : r ≤ s) (f : Ω → ℝ≥0∞) :
    ∫⁻ ω in {ω | |Y ω| ≤ s}, f ω ∂P =
      ∫⁻ ω in {ω | |Y ω| ≤ r}, f ω ∂P + ∫⁻ ω in {ω | r < |Y ω| ∧ |Y ω| ≤ s}, f ω ∂P := by
  have hB : MeasurableSet {ω | r < |Y ω| ∧ |Y ω| ≤ s} :=
    (measurableSet_lt_abs hY r).inter (measurableSet_abs_le hY s)
  rw [← lintegral_union hB]
  · congr 2
    ext ω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro h
      rcases le_or_gt (|Y ω|) r with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h', h⟩
    · rintro (h | h)
      · exact h.trans hrs
      · exact h.2
  · rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    exact absurd h2.1 (not_lt.mpr h1)

/-- The main characteristic-function estimate of the sufficiency proof. -/
theorem norm_charFun_sub_one_add_le {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : Measurable Y) (hint : Integrable Y P) (hmean : ∫ ω, Y ω ∂P = 0) (c s : ℝ) :
    ‖charFun (P.map Y) s - 1 + ((s ^ 2 / 2 * (sqMomentLE P Y c).toReal : ℝ) : ℂ)‖ ≤
      |s| ^ 3 / 6 * ∫ ω in {ω | |Y ω| ≤ c}, |Y ω| ^ 3 ∂P +
        2 * |s| * ∫ ω in {ω | c < |Y ω|}, |Y ω| ∂P := by
  have hS : MeasurableSet {ω | |Y ω| ≤ c} := measurableSet_abs_le hY c
  have hS' : MeasurableSet {ω | c < |Y ω|} := measurableSet_lt_abs hY c
  have hcf : charFun (P.map Y) s = ∫ ω, Complex.exp (↑(s * Y ω) * Complex.I) ∂P := by
    rw [charFun_apply_real, integral_map hY.aemeasurable (by fun_prop)]
    simp only [Complex.ofReal_mul]
  have hint1 : Integrable (fun ω ↦ Complex.exp (↑(s * Y ω) * Complex.I)) P := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω ↦ ?_)
    · exact (by fun_prop : Measurable fun ω ↦
        Complex.exp (↑(s * Y ω) * Complex.I)).aestronglyMeasurable
    · rw [Complex.norm_exp_ofReal_mul_I]
  have hint3 : Integrable (fun ω ↦ (↑(s * Y ω) : ℂ) * Complex.I) P :=
    (hint.const_mul s).ofReal.mul_const _
  have hf4 : Integrable (fun ω ↦ {ω | |Y ω| ≤ c}.indicator (fun ω ↦ s ^ 2 / 2 * Y ω ^ 2) ω) P := by
    refine Integrable.of_bound ?_ (s ^ 2 / 2 * c ^ 2) (ae_of_all _ fun ω ↦ ?_)
    · exact ((measurable_const.mul (hY.pow_const 2)).indicator hS).aestronglyMeasurable
    · by_cases hω : |Y ω| ≤ c
      · rw [Set.indicator_of_mem (show ω ∈ {ω | |Y ω| ≤ c} from hω)]
        have h0 : 0 ≤ s ^ 2 / 2 * Y ω ^ 2 := by positivity
        have h1 : Y ω ^ 2 ≤ c ^ 2 := by nlinarith [sq_abs (Y ω), abs_nonneg (Y ω)]
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | |Y ω| ≤ c} from hω), norm_zero]
        positivity
  have hint4 : Integrable (fun ω ↦
      (({ω | |Y ω| ≤ c}.indicator (fun ω ↦ s ^ 2 / 2 * Y ω ^ 2) ω : ℝ) : ℂ)) P := hf4.ofReal
  have hA : Integrable (fun ω ↦ Complex.exp (↑(s * Y ω) * Complex.I) - 1) P :=
    hint1.sub (integrable_const 1)
  have hB : Integrable (fun ω ↦ Complex.exp (↑(s * Y ω) * Complex.I) - 1 -
      ↑(s * Y ω) * Complex.I) P := hA.sub hint3
  have h3 : ∫ ω, (↑(s * Y ω) : ℂ) * Complex.I ∂P = 0 := by
    rw [integral_mul_const, integral_complex_ofReal, integral_const_mul, hmean]
    simp
  have h4 : ∫ ω, (({ω | |Y ω| ≤ c}.indicator (fun ω ↦ s ^ 2 / 2 * Y ω ^ 2) ω : ℝ) : ℂ) ∂P =
      ((s ^ 2 / 2 * (sqMomentLE P Y c).toReal : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, integral_indicator hS, integral_const_mul,
      toReal_sqMomentLE_eq_integral P hY c]
  have hgeq : charFun (P.map Y) s - 1 + ((s ^ 2 / 2 * (sqMomentLE P Y c).toReal : ℝ) : ℂ) =
      ∫ ω, (Complex.exp (↑(s * Y ω) * Complex.I) - 1 - ↑(s * Y ω) * Complex.I +
        (({ω | |Y ω| ≤ c}.indicator (fun ω ↦ s ^ 2 / 2 * Y ω ^ 2) ω : ℝ) : ℂ)) ∂P := by
    rw [integral_add hB hint4, integral_sub hA hint3, integral_sub hint1 (integrable_const 1),
      h3, h4, ← hcf]
    simp
  have hptw : ∀ ω, ‖Complex.exp (↑(s * Y ω) * Complex.I) - 1 - ↑(s * Y ω) * Complex.I +
      (({ω | |Y ω| ≤ c}.indicator (fun ω ↦ s ^ 2 / 2 * Y ω ^ 2) ω : ℝ) : ℂ)‖ ≤
      {ω | |Y ω| ≤ c}.indicator (fun ω ↦ |s| ^ 3 / 6 * |Y ω| ^ 3) ω +
        {ω | c < |Y ω|}.indicator (fun ω ↦ 2 * |s| * |Y ω|) ω := by
    intro ω
    by_cases hω : |Y ω| ≤ c
    · have hmem : ω ∈ {ω | |Y ω| ≤ c} := hω
      have hnmem : ω ∉ {ω | c < |Y ω|} := fun h ↦ (not_lt.mpr hω) h
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Set.indicator_of_notMem hnmem,
        add_zero]
      have h1 := norm_exp_sub_one_sub_add_le (s * Y ω)
      have e1 : (s * Y ω) ^ 2 / 2 = s ^ 2 / 2 * Y ω ^ 2 := by ring
      have e2 : |s * Y ω| ^ 3 / 6 = |s| ^ 3 / 6 * |Y ω| ^ 3 := by
        rw [abs_mul]
        ring
      rw [e1, e2] at h1
      exact h1
    · have hnmem : ω ∉ {ω | |Y ω| ≤ c} := hω
      have hmem : ω ∈ {ω | c < |Y ω|} := (not_le.mp hω : c < |Y ω|)
      rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hnmem,
        Set.indicator_of_mem hmem, Complex.ofReal_zero, add_zero, zero_add]
      have h2 := norm_exp_sub_one_sub_le (s * Y ω)
      rw [abs_mul] at h2
      calc _ ≤ 2 * (|s| * |Y ω|) := h2
        _ = 2 * |s| * |Y ω| := by ring
  have hb1 : Integrable (fun ω ↦
      {ω | |Y ω| ≤ c}.indicator (fun ω ↦ |s| ^ 3 / 6 * |Y ω| ^ 3) ω) P := by
    refine Integrable.of_bound ?_ (|s| ^ 3 / 6 * |c| ^ 3) (ae_of_all _ fun ω ↦ ?_)
    · exact ((measurable_const.mul ((continuous_abs.measurable.comp hY).pow_const 3)).indicator
        hS).aestronglyMeasurable
    · by_cases hω : |Y ω| ≤ c
      · rw [Set.indicator_of_mem (show ω ∈ {ω | |Y ω| ≤ c} from hω)]
        have h0 : 0 ≤ |s| ^ 3 / 6 * |Y ω| ^ 3 := by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        have h1 : |Y ω| ^ 3 ≤ |c| ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) (hω.trans (le_abs_self c)) 3
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | |Y ω| ≤ c} from hω), norm_zero]
        positivity
  have hb2 : Integrable (fun ω ↦
      {ω | c < |Y ω|}.indicator (fun ω ↦ 2 * |s| * |Y ω|) ω) P :=
    (hint.abs.const_mul (2 * |s|)).indicator hS'
  rw [hgeq]
  calc _ ≤ ∫ ω, ({ω | |Y ω| ≤ c}.indicator (fun ω ↦ |s| ^ 3 / 6 * |Y ω| ^ 3) ω +
        {ω | c < |Y ω|}.indicator (fun ω ↦ 2 * |s| * |Y ω|) ω) ∂P :=
        norm_integral_le_of_norm_le (hb1.add hb2) (ae_of_all _ hptw)
    _ = _ := by
        rw [integral_add hb1 hb2, integral_indicator hS, integral_indicator hS',
          integral_const_mul, integral_const_mul]

/-- The truncated second moment grows at most linearly for an integrable variable. -/
theorem toReal_sqMomentLE_le_mul {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hY : Measurable Y) (hint : Integrable Y P) {x : ℝ} (hx : 0 ≤ x) :
    (sqMomentLE P Y x).toReal ≤ x * ∫ ω, |Y ω| ∂P := by
  rw [toReal_sqMomentLE_eq_integral P hY x]
  calc ∫ ω in {ω | |Y ω| ≤ x}, Y ω ^ 2 ∂P ≤ ∫ ω in {ω | |Y ω| ≤ x}, x * |Y ω| ∂P := by
        refine setIntegral_mono_on ?_ (hint.abs.const_mul x).integrableOn
          (measurableSet_abs_le hY x) fun ω hω ↦ ?_
        · refine Integrable.of_bound (hY.pow_const 2).aestronglyMeasurable (x ^ 2) ?_
          filter_upwards [ae_restrict_mem (measurableSet_abs_le hY x)] with ω hω
          have h1 : |Y ω| ≤ x := hω
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [sq_abs (Y ω), abs_nonneg (Y ω)]
        · have h1 : |Y ω| ≤ x := hω
          nlinarith [sq_abs (Y ω), abs_nonneg (Y ω)]
    _ ≤ ∫ ω, x * |Y ω| ∂P :=
        setIntegral_le_integral (hint.abs.const_mul x)
          (ae_of_all _ fun ω ↦ mul_nonneg hx (abs_nonneg _))
    _ = x * ∫ ω, |Y ω| ∂P := integral_const_mul _ _

/-- A slowly varying truncated second moment forces integrability ([kallenberg2021],
Lemma 6.19, (6) with `p = 1`). -/
theorem integrable_of_isMonotoneSlowlyVarying {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) (hL : IsMonotoneSlowlyVarying (fun r ↦ (sqMomentLE P X r).toReal)) :
    Integrable X P := by
  have h := tendsto_tail_moment_ratio hX hL (p := 1) (by norm_num)
  obtain ⟨r, h1, h2, h3⟩ := ((h.eventually (gt_mem_nhds (zero_lt_one' ℝ≥0∞))).and
    ((hL.2.2.1 : ∀ᶠ x in atTop, 0 < (sqMomentLE P X x).toReal).and
      (eventually_ge_atTop (1 : ℝ)))).exists
  have h2' : 0 < (sqMomentLE P X r).toReal := h2
  have hLne : sqMomentLE P X r ≠ 0 := fun h0 ↦ by
    rw [h0, ENNReal.toReal_zero] at h2'
    exact lt_irrefl _ h2'
  have h4 := (ENNReal.div_lt_iff (Or.inl hLne) (Or.inl (sqMomentLE_lt_top P X r).ne)).mp h1
  rw [one_mul] at h4
  have hI : ∫⁻ ω in {ω | r < |X ω|}, ENNReal.ofReal (|X ω| ^ (1 : ℝ)) ∂P < ∞ :=
    ENNReal.lt_top_of_mul_ne_top_right (h4.trans (sqMomentLE_lt_top P X r)).ne
      (by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact Real.rpow_pos_of_pos (by linarith) _)
  simp only [Real.rpow_one] at hI
  refine (integrable_norm_iff hX.aestronglyMeasurable).mp ⟨hX.norm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ norm_nonneg _)]
  simp only [Real.norm_eq_abs]
  rw [← lintegral_add_compl _ (measurableSet_lt_abs hX r)]
  refine ENNReal.add_lt_top.mpr ⟨hI, ?_⟩
  calc ∫⁻ ω in {ω | r < |X ω|}ᶜ, ENNReal.ofReal |X ω| ∂P
      ≤ ∫⁻ _ in {ω | r < |X ω|}ᶜ, ENNReal.ofReal r ∂P := by
        apply setLIntegral_mono measurable_const
        intro ω hω
        apply ENNReal.ofReal_le_ofReal
        simpa [not_lt] using hω
    _ < ∞ := setLIntegral_const_lt_top _ ENNReal.ofReal_ne_top

/-- [kallenberg2021], Lemma 6.19, (6) with `p = 1`, in real form. -/
theorem tendsto_mul_integral_tail_div {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hY : Measurable Y) (hL : IsMonotoneSlowlyVarying (fun r ↦ (sqMomentLE P Y r).toReal)) :
    Tendsto (fun c ↦ c * (∫ ω in {ω | c < |Y ω|}, |Y ω| ∂P) / (sqMomentLE P Y c).toReal)
      atTop (𝓝 0) := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_tail_moment_ratio hY hL (p := 1) (by norm_num))
  rw [ENNReal.toReal_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 0] with c hc
  have hI : (∫⁻ ω in {ω | c < |Y ω|}, ENNReal.ofReal (|Y ω| ^ (1 : ℝ)) ∂P).toReal =
      ∫ ω in {ω | c < |Y ω|}, |Y ω| ∂P := by
    simp only [Real.rpow_one]
    exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
      (continuous_abs.measurable.comp hY).aestronglyMeasurable).symm
  simp only [Function.comp_apply]
  rw [ENNReal.toReal_div, ENNReal.toReal_mul, hI,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hc _)]
  norm_num

/-- Under slow variation, `E[|Y|³; |Y| ≤ c] = o(c · E[Y²; |Y| ≤ c])`. -/
theorem tendsto_cube_moment_div {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hY : Measurable Y) (hL : IsMonotoneSlowlyVarying (fun r ↦ (sqMomentLE P Y r).toReal)) :
    Tendsto (fun c ↦ (∫ ω in {ω | |Y ω| ≤ c}, |Y ω| ^ 3 ∂P) / (c * (sqMomentLE P Y c).toReal))
      atTop (𝓝 0) := by
  have key : ∀ ε c : ℝ, 0 < ε → ε ≤ 1 → 0 < c →
      ∫ ω in {ω | |Y ω| ≤ c}, |Y ω| ^ 3 ∂P ≤
        ε * c * (sqMomentLE P Y (ε * c)).toReal +
          c * ((sqMomentLE P Y c).toReal - (sqMomentLE P Y (ε * c)).toReal) := by
    intro ε c hε hε1 hc
    have hεc : ε * c ≤ c := by nlinarith
    have hsplit := sqMomentLE_add (P := P) hY hεc
    have hS1 := measurableSet_abs_le hY (ε * c)
    have hB : MeasurableSet {ω | ε * c < |Y ω| ∧ |Y ω| ≤ c} :=
      (measurableSet_lt_abs hY _).inter (measurableSet_abs_le hY c)
    have hle : ∫⁻ ω in {ω | |Y ω| ≤ c}, ENNReal.ofReal (|Y ω| ^ 3) ∂P ≤
        ENNReal.ofReal (ε * c) * sqMomentLE P Y (ε * c) +
          ENNReal.ofReal c * sqMomentBlock P Y (ε * c) c := by
      rw [setLIntegral_abs_le_split hY hεc]
      unfold sqMomentLE sqMomentBlock
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply add_le_add
      · apply setLIntegral_mono' hS1
        intro ω hω
        rw [← ENNReal.ofReal_mul (mul_pos hε hc).le]
        apply ENNReal.ofReal_le_ofReal
        have h1 : |Y ω| ≤ ε * c := hω
        have e : |Y ω| ^ 3 = |Y ω| * Y ω ^ 2 := by
          rw [← sq_abs]
          ring
        rw [e]
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (Y ω))]
      · apply setLIntegral_mono' hB
        intro ω hω
        rw [← ENNReal.ofReal_mul hc.le]
        apply ENNReal.ofReal_le_ofReal
        have h1 : |Y ω| ≤ c := (show ε * c < |Y ω| ∧ |Y ω| ≤ c from hω).2
        have e : |Y ω| ^ 3 = |Y ω| * Y ω ^ 2 := by
          rw [← sq_abs]
          ring
        rw [e]
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (Y ω))]
    have hBfin : sqMomentBlock P Y (ε * c) c ≠ ∞ := by
      have h1 := sqMomentLE_lt_top P Y c
      rw [← hsplit] at h1
      exact (ENNReal.add_lt_top.mp h1).2.ne
    have hBreal : (sqMomentBlock P Y (ε * c) c).toReal =
        (sqMomentLE P Y c).toReal - (sqMomentLE P Y (ε * c)).toReal := by
      rw [← hsplit, ENNReal.toReal_add (sqMomentLE_lt_top P Y _).ne hBfin]
      ring
    have hfin1 : ENNReal.ofReal (ε * c) * sqMomentLE P Y (ε * c) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (sqMomentLE_lt_top P Y _).ne
    have hfin2 : ENNReal.ofReal c * sqMomentBlock P Y (ε * c) c ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin
    have hM : ∫ ω in {ω | |Y ω| ≤ c}, |Y ω| ^ 3 ∂P =
        (∫⁻ ω in {ω | |Y ω| ≤ c}, ENNReal.ofReal (|Y ω| ^ 3) ∂P).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ pow_nonneg (abs_nonneg _) 3)
        ((continuous_abs.measurable.comp hY).pow_const 3).aestronglyMeasurable
    rw [hM]
    calc _ ≤ (ENNReal.ofReal (ε * c) * sqMomentLE P Y (ε * c) +
          ENNReal.ofReal c * sqMomentBlock P Y (ε * c) c).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hle
      _ = _ := by
          rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (mul_pos hε hc).le, ENNReal.toReal_ofReal hc.le, hBreal]
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨ε, hε0, hε1, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ δ / 2 :=
    ⟨min (δ / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _, min_le_left _ _⟩
  have hrat := hL.tendsto_ratio hε0
  filter_upwards [hrat.eventually (lt_mem_nhds (by linarith : 1 - δ / 2 < 1)),
    (hL.2.2.1 : ∀ᶠ x in atTop, 0 < (sqMomentLE P Y x).toReal), eventually_gt_atTop 0]
    with c hc1 hc2 hc3
  have hk := key ε c hε0 hε1 hc3
  have hM0 : 0 ≤ ∫ ω in {ω | |Y ω| ≤ c}, |Y ω| ^ 3 ∂P :=
    setIntegral_nonneg (measurableSet_abs_le hY c) (fun ω _ ↦ pow_nonneg (abs_nonneg _) 3)
  have hLe : (sqMomentLE P Y (ε * c)).toReal ≤ (sqMomentLE P Y c).toReal :=
    hL.1 (by nlinarith)
  have hc1' : (1 - δ / 2) * (sqMomentLE P Y c).toReal < (sqMomentLE P Y (ε * c)).toReal :=
    (lt_div_iff₀ hc2).mp hc1
  have f1 : ε * c * (sqMomentLE P Y (ε * c)).toReal ≤ δ / 2 * c * (sqMomentLE P Y c).toReal :=
    mul_le_mul (mul_le_mul_of_nonneg_right hεδ hc3.le) hLe ENNReal.toReal_nonneg
      (mul_pos (half_pos hδ) hc3).le
  have f2 : c * ((sqMomentLE P Y c).toReal - (sqMomentLE P Y (ε * c)).toReal) <
      c * (δ / 2 * (sqMomentLE P Y c).toReal) :=
    mul_lt_mul_of_pos_left (by linarith) hc3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hM0 (mul_pos hc3 hc2).le),
    div_lt_iff₀ (mul_pos hc3 hc2)]
  nlinarith

/-- Algebra used in the sufficiency proof. -/
theorem shift_algebra {n c L t : ℝ} (hc : 0 < c) (hn : n * L = c ^ 2) :
    n * ((c⁻¹ * t) ^ 2 / 2 * L) = t ^ 2 / 2 := by
  have hc2 : c ^ 2 * (c⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hc.ne', one_pow]
  calc n * ((c⁻¹ * t) ^ 2 / 2 * L) = (n * L) * (c⁻¹) ^ 2 * (t ^ 2 / 2) := by ring
    _ = c ^ 2 * (c⁻¹) ^ 2 * (t ^ 2 / 2) := by rw [hn]
    _ = t ^ 2 / 2 := by rw [hc2, one_mul]

/-- Algebra used in the sufficiency proof. -/
theorem bound_algebra {n c L t M T : ℝ} (hc : 0 < c) (hL : 0 < L) (hn : n * L = c ^ 2) :
    n * (|c⁻¹ * t| ^ 3 / 6 * M + 2 * |c⁻¹ * t| * T) =
      |t| ^ 3 / 6 * (M / (c * L)) + 2 * |t| * (c * T / L) := by
  have hn' : n = c ^ 2 * L⁻¹ := by
    rw [← hn, mul_assoc, mul_inv_cancel₀ hL.ne', mul_one]
  have hc1 : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
  rw [hn', abs_mul, abs_inv, abs_of_pos hc, div_eq_mul_inv M, div_eq_mul_inv (c * T)]
  linear_combination (|t| ^ 3 * M * L⁻¹ * c⁻¹ / 6 * (c * c⁻¹ + 1) + 2 * |t| * T * L⁻¹ * c) * hc1

/-- A normalizing sequence with `n L(cₙ) = cₙ²`. -/
theorem exists_seq_mul_eq_sq {L : ℝ → ℝ} (hmono : Monotone L) {x0 : ℝ} (hx0 : 0 < x0)
    (hLx0 : 0 < L x0) {A : ℝ} (hA : ∀ x, 0 < x → L x ≤ A * x) :
    ∃ c : ℕ → ℝ, (∀ᶠ n in atTop, x0 ≤ c n ∧ (n : ℝ) * L (c n) = c n ^ 2) ∧
      Tendsto c atTop atTop := by
  let S : ℕ → Set ℝ := fun n ↦ {x | x0 ≤ x ∧ x ^ 2 ≤ n * L x}
  have hbdd : ∀ n, BddAbove (S n) := by
    intro n
    refine ⟨n * A, fun x hx ↦ ?_⟩
    have hx' : x0 ≤ x ∧ x ^ 2 ≤ n * L x := hx
    have hxpos : 0 < x := hx0.trans_le hx'.1
    have h1 : x ^ 2 ≤ n * (A * x) :=
      hx'.2.trans (mul_le_mul_of_nonneg_left (hA x hxpos) (Nat.cast_nonneg n))
    nlinarith
  have hev : ∀ᶠ n : ℕ in atTop, x0 ∈ S n := by
    obtain ⟨N, hN⟩ := exists_nat_ge (x0 ^ 2 / L x0)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : x0 ^ 2 / L x0 ≤ n := hN.trans (by exact_mod_cast hn)
    rw [div_le_iff₀ hLx0] at h1
    exact (⟨le_rfl, h1⟩ : x0 ≤ x0 ∧ x0 ^ 2 ≤ n * L x0)
  have hprop : ∀ᶠ n : ℕ in atTop, x0 ≤ sSup (S n) ∧ (n : ℝ) * L (sSup (S n)) = sSup (S n) ^ 2 := by
    filter_upwards [hev] with n hn
    have hne : (S n).Nonempty := ⟨x0, hn⟩
    have hc0 : x0 ≤ sSup (S n) := le_csSup (hbdd n) hn
    have hcpos : 0 < sSup (S n) := hx0.trans_le hc0
    have hLc : 0 ≤ (n : ℝ) * L (sSup (S n)) :=
      mul_nonneg (Nat.cast_nonneg n) (hLx0.le.trans (hmono hc0))
    refine ⟨hc0, le_antisymm ?_ ?_⟩
    · by_contra hcon
      rw [not_le] at hcon
      have hy : sSup (S n) < Real.sqrt (n * L (sSup (S n))) := (Real.lt_sqrt hcpos.le).mpr hcon
      have hmem : x0 ≤ Real.sqrt (n * L (sSup (S n))) ∧
          Real.sqrt (n * L (sSup (S n))) ^ 2 ≤ n * L (Real.sqrt (n * L (sSup (S n)))) := by
        refine ⟨hc0.trans hy.le, ?_⟩
        rw [Real.sq_sqrt hLc]
        exact mul_le_mul_of_nonneg_left (hmono hy.le) (Nat.cast_nonneg n)
      exact absurd (le_csSup (hbdd n) (hmem : Real.sqrt (n * L (sSup (S n))) ∈ S n))
        (not_le.mpr hy)
    · by_contra hcon
      rw [not_le] at hcon
      have hy : Real.sqrt (n * L (sSup (S n))) < sSup (S n) := (Real.sqrt_lt' hcpos).mpr hcon
      obtain ⟨a, ha, hya⟩ := exists_lt_of_lt_csSup hne hy
      have ha_le : a ≤ sSup (S n) := le_csSup (hbdd n) ha
      have h1 : a ^ 2 ≤ n * L (sSup (S n)) :=
        (show x0 ≤ a ∧ a ^ 2 ≤ n * L a from ha).2.trans
          (mul_le_mul_of_nonneg_left (hmono ha_le) (Nat.cast_nonneg n))
      have h2 : Real.sqrt (n * L (sSup (S n))) ^ 2 < a ^ 2 :=
        pow_lt_pow_left₀ hya (Real.sqrt_nonneg _) two_ne_zero
      rw [Real.sq_sqrt hLc] at h2
      linarith
  refine ⟨fun n ↦ sSup (S n), hprop, ?_⟩
  rw [tendsto_atTop]
  intro b
  filter_upwards [hprop, eventually_ge_atTop ⌈b ^ 2 / L x0⌉₊] with n hn hnb
  obtain ⟨hc0, hcn⟩ := hn
  have hcpos : 0 < sSup (S n) := hx0.trans_le hc0
  have h1 : b ^ 2 / L x0 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hnb)
  rw [div_le_iff₀ hLx0] at h1
  have h2 : (n : ℝ) * L x0 ≤ n * L (sSup (S n)) :=
    mul_le_mul_of_nonneg_left (hmono hc0) (Nat.cast_nonneg n)
  show b ≤ sSup (S n)
  nlinarith

section Suff

variable {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}

/-- [kallenberg2021], Theorem 6.18, sufficiency for centered variables: a slowly varying
truncated second moment gives a Gaussian limit of suitably normalized sums. -/
theorem tendstoInDistribution_of_isMonotoneSlowlyVarying [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ} (hY : ∀ n, Measurable (Y n))
    (hind : iIndepFun Y P) (hid : ∀ n, IdentDistrib (Y n) (Y 0) P P) (hZ : Measurable Z)
    (hZlaw : HasLaw Z (gaussianReal 0 1) Q) (hint : Integrable (Y 0) P)
    (hmean : ∫ ω, Y 0 ω ∂P = 0) (hL : IsMonotoneSlowlyVarying (fun r ↦ (sqMomentLE P (Y 0) r).toReal)) :
    ∃ a : ℕ → ℝ, TendstoInDistribution
      (fun (n : ℕ) ω ↦ a n * ∑ k ∈ Finset.range n, Y k ω) atTop Z (fun _ ↦ P) Q := by
  obtain ⟨x0, hx0L, hx0⟩ := ((hL.2.2.1 : ∀ᶠ x in atTop, 0 < (sqMomentLE P (Y 0) x).toReal).and
    (eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨c, hc, hctop⟩ := exists_seq_mul_eq_sq hL.1 hx0 hx0L (A := ∫ ω, |Y 0 ω| ∂P)
    (fun x hx ↦ by
      rw [mul_comm]
      exact toReal_sqMomentLE_le_mul (hY 0) hint hx.le)
  refine ⟨fun n ↦ (c n)⁻¹, ?_⟩
  apply TendstoInDistribution.of_tendsto_charFun
  · intro n
    exact (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hY k).aemeasurable).const_mul _
  · exact hZ.aemeasurable
  intro t
  have htarget : charFun (Q.map Z) t = Complex.exp (((-t ^ 2 / 2 : ℝ)) : ℂ) := by
    rw [hZlaw.map_eq, charFun_gaussianReal]
    congr 1
    push_cast
    ring
  rw [htarget]
  have hcf : ∀ n : ℕ, charFun (P.map (fun ω ↦ (c n)⁻¹ * ∑ k ∈ Finset.range n, Y k ω)) t =
      (1 + (charFun (P.map (Y 0)) ((c n)⁻¹ * t) - 1)) ^ n := by
    intro n
    have h := charFun_map_mul_sum_sub hY hind hid (c n)⁻¹ 0 t n
    simp only [sub_zero] at h
    rw [h]
    ring
  refine (Complex.tendsto_one_add_pow_exp_of_tendsto ?_).congr (fun n ↦ (hcf n).symm)
  -- the key limit
  have hR3 := (tendsto_cube_moment_div (hY 0) hL).comp hctop
  have hR1 := (tendsto_mul_integral_tail_div (hY 0) hL).comp hctop
  have hB := (hR3.const_mul (|t| ^ 3 / 6)).add (hR1.const_mul (2 * |t|))
  rw [mul_zero, mul_zero, add_zero] at hB
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hB
  filter_upwards [hc] with n hn
  obtain ⟨hcx0, hcn⟩ := hn
  have hcpos : 0 < c n := hx0.trans_le hcx0
  have hLpos : 0 < (sqMomentLE P (Y 0) (c n)).toReal := hx0L.trans_le (hL.1 hcx0)
  have hS2 := norm_charFun_sub_one_add_le (hY 0) hint hmean (c n) ((c n)⁻¹ * t)
  have hsh := shift_algebra (t := t) hcpos hcn
  have e : (n : ℂ) * (charFun (P.map (Y 0)) ((c n)⁻¹ * t) - 1) - ((-t ^ 2 / 2 : ℝ) : ℂ) =
      (n : ℂ) * (charFun (P.map (Y 0)) ((c n)⁻¹ * t) - 1 +
        ((((c n)⁻¹ * t) ^ 2 / 2 * (sqMomentLE P (Y 0) (c n)).toReal : ℝ) : ℂ)) := by
    rw [mul_add, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, hsh]
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_natCast]
  calc (n : ℝ) * ‖charFun (P.map (Y 0)) ((c n)⁻¹ * t) - 1 +
        ((((c n)⁻¹ * t) ^ 2 / 2 * (sqMomentLE P (Y 0) (c n)).toReal : ℝ) : ℂ)‖
      ≤ n * (|(c n)⁻¹ * t| ^ 3 / 6 * ∫ ω in {ω | |Y 0 ω| ≤ c n}, |Y 0 ω| ^ 3 ∂P +
          2 * |(c n)⁻¹ * t| * ∫ ω in {ω | c n < |Y 0 ω|}, |Y 0 ω| ∂P) :=
        mul_le_mul_of_nonneg_left hS2 (Nat.cast_nonneg n)
    _ = _ := bound_algebra hcpos hLpos hcn

end Suff

/-- [kallenberg2021], Theorem 6.18, centering: under slow variation the mean exists and
can be used as the centering. -/
theorem center_by_mean_aux {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hnd : ¬ ∃ c : ℝ, X 0 =ᵐ[P] fun _ ↦ c)
    (hZ : Measurable Z) (hZlaw : HasLaw Z (gaussianReal 0 1) Q)
    (hL : IsMonotoneSlowlyVarying (fun r ↦ (sqMomentLE P (X 0) r).toReal)) :
    Integrable (X 0) P ∧ ∃ a : ℕ → ℝ, TendstoInDistribution
      (fun (n : ℕ) ω ↦ a n * ∑ k ∈ Finset.range n, (X k ω - ∫ ω, X 0 ω ∂P))
      atTop Z (fun _ ↦ P) Q := by
  have hint := integrable_of_isMonotoneSlowlyVarying (hX 0) hL
  refine ⟨hint, ?_⟩
  have hLY := isMonotoneSlowlyVarying_shift (hX 0) hnd hL (∫ ω, X 0 ω ∂P)
  have hYm : ∀ n, Measurable (fun ω ↦ X n ω - ∫ ω, X 0 ω ∂P) := fun n ↦ (hX n).sub_const _
  have hindY : iIndepFun (fun k ω ↦ X k ω - ∫ ω, X 0 ω ∂P) P :=
    hind.comp (fun _ x ↦ x - ∫ ω, X 0 ω ∂P) (fun _ ↦ by fun_prop)
  have hidY : ∀ n, IdentDistrib (fun ω ↦ X n ω - ∫ ω, X 0 ω ∂P)
      (fun ω ↦ X 0 ω - ∫ ω, X 0 ω ∂P) P P :=
    fun n ↦ (hid n).comp (u := fun x ↦ x - ∫ ω, X 0 ω ∂P) (by fun_prop)
  have hintY : Integrable (fun ω ↦ X 0 ω - ∫ ω, X 0 ω ∂P) P := hint.sub (integrable_const _)
  have hmeanY : ∫ ω, (X 0 ω - ∫ ω, X 0 ω ∂P) ∂P = 0 := by
    rw [integral_sub hint (integrable_const _)]
    simp
  exact tendstoInDistribution_of_isMonotoneSlowlyVarying (Y := fun k ω ↦ X k ω - ∫ ω, X 0 ω ∂P)
    hYm hindY hidY hZ hZlaw hintY hmeanY hLY

/-! ### Necessity: a Gaussian limit forces slow variation -/

/-- `∫₀¹ cos (t u) dt = sinc u`. -/
theorem integral_cos_mul_eq_sinc (u : ℝ) : ∫ t in (0 : ℝ)..1, Real.cos (t * u) = Real.sinc u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · rw [intervalIntegral.integral_comp_mul_right (fun x ↦ Real.cos x) hu, integral_cos,
      Real.sinc_of_ne_zero hu]
    simp only [zero_mul, one_mul, Real.sin_zero, sub_zero, smul_eq_mul]
    ring

/-- The averaged squared cosine deficit. -/
theorem integral_two_mul_one_sub_cos_sq (u : ℝ) :
    ∫ t in (0 : ℝ)..1, 2 * (1 - Real.cos (t * u)) ^ 2 =
      3 - 4 * Real.sinc u + Real.sinc (2 * u) := by
  have e : ∀ t : ℝ, 2 * (1 - Real.cos (t * u)) ^ 2 =
      3 - 4 * Real.cos (t * u) + Real.cos (t * (2 * u)) := by
    intro t
    rw [show t * (2 * u) = 2 * (t * u) by ring, Real.cos_two_mul]
    ring
  simp_rw [e]
  have hc1 : IntervalIntegrable (fun t : ℝ ↦ Real.cos (t * u)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
  have hc2 : IntervalIntegrable (fun t : ℝ ↦ Real.cos (t * (2 * u))) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
  have hA : IntervalIntegrable (fun t : ℝ ↦ 3 - 4 * Real.cos (t * u)) volume 0 1 :=
    intervalIntegrable_const.sub (hc1.const_mul 4)
  rw [intervalIntegral.integral_add hA hc2,
    intervalIntegral.integral_sub intervalIntegrable_const (hc1.const_mul 4),
    intervalIntegral.integral_const_mul, integral_cos_mul_eq_sinc, integral_cos_mul_eq_sinc,
    intervalIntegral.integral_const]
  norm_num

/-- Lower bound of the averaged squared cosine deficit away from the origin. -/
theorem three_quarters_le_of_two_le_abs {u : ℝ} (hu : 2 ≤ |u|) :
    3 / 4 ≤ 3 - 4 * Real.sinc u + Real.sinc (2 * u) := by
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, abs_zero] at hu; linarith
  have h1 : Real.sinc u ≤ 1 / 2 := by
    refine (Real.sinc_le_inv_abs hu0).trans ?_
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have h2 : -(1 / 4) ≤ Real.sinc (2 * u) := by
    have h2u : (2 * u) ≠ 0 := mul_ne_zero two_ne_zero hu0
    rw [Real.sinc_of_ne_zero h2u]
    have habs : |Real.sin (2 * u) / (2 * u)| ≤ 1 / 4 := by
      rw [abs_div, div_le_iff₀ (abs_pos.mpr h2u)]
      have := Real.abs_sin_le_one (2 * u)
      rw [abs_mul, abs_two]
      linarith
    linarith [neg_abs_le (Real.sin (2 * u) / (2 * u))]
  linarith

/-- The averaged squared cosine deficit is nonnegative. -/
theorem sinc_combo_nonneg (u : ℝ) : 0 ≤ 3 - 4 * Real.sinc u + Real.sinc (2 * u) := by
  rw [← integral_two_mul_one_sub_cos_sq]
  exact intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ by positivity

/-- Independent identically distributed copies that agree almost surely are almost surely
constant. -/
theorem exists_ae_eq_const_of_indep {P : Measure Ω} [IsProbabilityMeasure P] {X0 X1 : Ω → ℝ}
    (h0 : Measurable X0) (hind : IndepFun X0 X1 P)
    (hid : IdentDistrib X1 X0 P P) (h : ∀ᵐ ω ∂P, X0 ω = X1 ω) :
    ∃ c : ℝ, X0 =ᵐ[P] fun _ ↦ c := by
  have h01 : ∀ q : ℝ, P {ω | X0 ω ≤ q} = 0 ∨ P {ω | X0 ω ≤ q} = 1 := by
    intro q
    have heq : P {ω | X0 ω ≤ q} = P ({ω | X0 ω ≤ q} ∩ {ω | X1 ω ≤ q}) := by
      apply measure_congr
      filter_upwards [h] with ω hω
      show (X0 ω ≤ q) = (X0 ω ≤ q ∧ X1 ω ≤ q)
      rw [← hω, and_self]
    have hprod : P ({ω | X0 ω ≤ q} ∩ {ω | X1 ω ≤ q}) =
        P {ω | X0 ω ≤ q} * P {ω | X1 ω ≤ q} :=
      hind.measure_inter_preimage_eq_mul _ _ measurableSet_Iic measurableSet_Iic
    have hsame : P {ω | X1 ω ≤ q} = P {ω | X0 ω ≤ q} := hid.measure_mem_eq measurableSet_Iic
    rw [hprod, hsame] at heq
    have hr := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_mul] at hr
    have hr' : (P {ω | X0 ω ≤ q}).toReal * ((P {ω | X0 ω ≤ q}).toReal - 1) = 0 := by
      linear_combination -hr
    rcases mul_eq_zero.mp hr' with h' | h'
    · left
      exact (ENNReal.toReal_eq_zero_iff _).mp h' |>.resolve_right (measure_ne_top _ _)
    · right
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), show (P {ω | X0 ω ≤ q}).toReal = 1 by
        linarith, ENNReal.ofReal_one]
  have hae : ∀ q : ℚ, ∀ᵐ ω ∂P, (X0 ω ≤ q ↔ P {ω | X0 ω ≤ (q : ℝ)} = 1) := by
    intro q
    rcases h01 q with h' | h'
    · have h2 : ∀ᵐ ω ∂P, ¬ X0 ω ≤ q := by
        rw [ae_iff]
        simpa using h'
      filter_upwards [h2] with ω hω
      simp only [hω, h', zero_ne_one]
    · have h2 : ∀ᵐ ω ∂P, X0 ω ≤ q := by
        rw [ae_iff]
        have hc : P {ω | X0 ω ≤ (q : ℝ)}ᶜ = 0 := by
          rw [prob_compl_eq_one_sub (measurableSet_le h0 measurable_const), h', tsub_self]
        simpa [Set.compl_def] using hc
      filter_upwards [h2] with ω hω
      simp only [hω, h']
  have hall := ae_all_iff.mpr hae
  obtain ⟨ω₀, hω₀⟩ := hall.exists
  refine ⟨X0 ω₀, ?_⟩
  filter_upwards [hall] with ω hω
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have := (hω₀ q).mpr ((hω q).mp hq1.le)
    linarith
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have := (hω q).mpr ((hω₀ q).mp hq1.le)
    linarith

section Necessity

variable {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}

/-- Uniform lower bound for the moduli of the characteristic functions on `[-1, 1]`. -/
theorem eventually_norm_charFun_pow_ge [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hZlaw : HasLaw Z (gaussianReal 0 1) Q)
    {a m : ℕ → ℝ}
    (hlim : TendstoInDistribution (fun (n : ℕ) ω ↦ a n * ∑ k ∈ Finset.range n, (X k ω - m n))
      atTop Z (fun _ ↦ P) Q) :
    ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      Real.exp (-1 / 2) / 2 ≤ ‖charFun (P.map (X 0)) (a n * t)‖ ^ n := by
  let μ : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨P.map (fun ω ↦ a n * ∑ k ∈ Finset.range n, (X k ω - m n)),
      inferInstance⟩
  let ν : ProbabilityMeasure ℝ := ⟨Q.map Z, inferInstance⟩
  have htend : Tendsto μ atTop (𝓝 ν) := hlim.tendsto
  have hpoint := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp htend
  have htight : IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure ℝ)) :=
    isTightMeasureSet_of_tendsto_charFun continuous_charFun.continuousAt hpoint
  have hequi := MeasureTheory.uniformEquicontinuous_charFun_of_isTightMeasureSet μ htight
  have hunif : TendstoUniformlyOn (fun n ↦ charFun (μ n : Measure ℝ)) (charFun (ν : Measure ℝ))
      atTop (Set.Icc (-1) 1) :=
    tendstoUniformlyOn_of_equicontinuousOn_of_isBounded (Metric.isBounded_Icc _ _) isClosed_univ
      (Set.subset_univ _) (hequi.equicontinuous.equicontinuousOn _) (fun x _ ↦ hpoint x)
  have hε : 0 < Real.exp (-1 / 2) / 2 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif _ hε] with n hn t ht
  have h1 := hn t ht
  have hν : ‖charFun (ν : Measure ℝ) t‖ = Real.exp (-t ^ 2 / 2) := by
    show ‖charFun (Q.map Z) t‖ = _
    rw [hZlaw.map_eq, norm_charFun_gaussianReal_zero_one]
  have hμ : ‖charFun (μ n : Measure ℝ) t‖ = ‖charFun (P.map (X 0)) (a n * t)‖ ^ n :=
    norm_charFun_map_mul_sum_sub hX hind hid (a n) (m n) t n
  have h2 : Real.exp (-1 / 2) ≤ Real.exp (-t ^ 2 / 2) := by
    apply Real.exp_le_exp.mpr
    have : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    linarith
  have h3 := norm_sub_norm_le (charFun (ν : Measure ℝ) t) (charFun (μ n : Measure ℝ) t)
  rw [dist_eq_norm] at h1
  rw [← hμ]
  linarith

/-- Uniform bound for the normalized cosine deficits on `[-1, 1]`. -/
theorem eventually_H_le [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hZlaw : HasLaw Z (gaussianReal 0 1) Q)
    {a m : ℕ → ℝ}
    (hlim : TendstoInDistribution (fun (n : ℕ) ω ↦ a n * ∑ k ∈ Finset.range n, (X k ω - m n))
      atTop Z (fun _ ↦ P) Q) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      (n : ℝ) * (1 - ‖charFun (P.map (X 0)) (a n * t)‖ ^ 2) ≤
        -Real.log ((Real.exp (-1 / 2) / 2) ^ 2) := by
  filter_upwards [eventually_norm_charFun_pow_ge hX hind hid hZlaw hlim] with n hn t ht
  apply nat_mul_one_sub_le_neg_log (by positivity) (by positivity)
  rw [← pow_mul, show 2 * n = n * 2 from mul_comm 2 n, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (hn t ht) 2

/-- The normalized cosine deficits converge to `t²`. -/
theorem tendsto_H [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hZlaw : HasLaw Z (gaussianReal 0 1) Q)
    {a m : ℕ → ℝ}
    (hlim : TendstoInDistribution (fun (n : ℕ) ω ↦ a n * ∑ k ∈ Finset.range n, (X k ω - m n))
      atTop Z (fun _ ↦ P) Q) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - ‖charFun (P.map (X 0)) (a n * t)‖ ^ 2)) atTop
      (𝓝 (t ^ 2)) := by
  have hcf := tendsto_norm_charFun_pow hX hind hid hZlaw hlim t
  have hsq : Tendsto (fun n : ℕ ↦ (‖charFun (P.map (X 0)) (a n * t)‖ ^ 2) ^ n) atTop
      (𝓝 (Real.exp (-t ^ 2))) := by
    have h2 := hcf.pow 2
    rw [← Real.exp_nat_mul] at h2
    convert h2 using 2 with n
    · ring
    · ring_nf
  have h := tendsto_mul_one_sub_of_tendsto_pow (fun n ↦ by positivity) (Real.exp_pos _) hsq
  rwa [Real.log_exp, neg_neg] at h

/-- Under a Gaussian limit, the scaling constants tend to zero (nondegeneracy). -/
theorem tendsto_zero_of_H_le [IsProbabilityMeasure P] {X0 X1 : Ω → ℝ}
    (h0 : Measurable X0) (h1 : Measurable X1) (hind : IndepFun X0 X1 P)
    (hid : IdentDistrib X1 X0 P P) (hnd : ¬ ∃ c : ℝ, X0 =ᵐ[P] fun _ ↦ c)
    {a : ℕ → ℝ} {B : ℝ}
    (hH : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      (n : ℝ) * (1 - ‖charFun (P.map X0) (a n * t)‖ ^ 2) ≤ B) :
    Tendsto a atTop (𝓝 0) := by
  by_contra hcon
  obtain ⟨δ, hδ, hfreq⟩ : ∃ δ > 0, ∃ᶠ n in atTop, δ ≤ |a n| := by
    rw [Metric.tendsto_atTop] at hcon
    simp only [not_forall, not_exists, not_lt, exists_prop] at hcon
    obtain ⟨δ, hδ, h⟩ := hcon
    refine ⟨δ, hδ, Filter.frequently_atTop.mpr fun N ↦ ?_⟩
    obtain ⟨n, hn, hn'⟩ := h N
    refine ⟨n, hn, ?_⟩
    rwa [Real.dist_eq, sub_zero] at hn'
  have hG : ∀ s ∈ Set.Icc (-δ) δ, ‖charFun (P.map X0) s‖ ^ 2 = 1 := by
    intro s hs
    have hle1 : ‖charFun (P.map X0) s‖ ≤ 1 := norm_charFun_le_one s
    apply le_antisymm
    · nlinarith [norm_nonneg (charFun (P.map X0) s)]
    · by_contra hlt
      rw [not_le] at hlt
      have hgpos : 0 < 1 - ‖charFun (P.map X0) s‖ ^ 2 := by linarith
      have hev : ∀ᶠ n : ℕ in atTop, B < n * (1 - ‖charFun (P.map X0) s‖ ^ 2) :=
        (tendsto_natCast_atTop_atTop.atTop_mul_const hgpos).eventually_gt_atTop B
      obtain ⟨n, hn1, hn2, hn3⟩ := (hfreq.and_eventually (hH.and hev)).exists
      have han : a n ≠ 0 := by
        intro h
        rw [h, abs_zero] at hn1
        linarith
      have ht : s / a n ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [Set.mem_Icc, ← abs_le, abs_div, div_le_one (abs_pos.mpr han)]
        exact (abs_le.mpr ⟨hs.1, hs.2⟩).trans hn1
      have h4 := hn2 (s / a n) ht
      have e : a n * (s / a n) = s := by field_simp
      rw [e] at h4
      linarith
  have hcos : ∀ k : ℕ, ∀ᵐ ω ∂P, Real.cos (δ / (k + 1) * (X0 ω - X1 ω)) = 1 := by
    intro k
    have hs : δ / (k + 1) ∈ Set.Icc (-δ) δ := by
      have hk : (1 : ℝ) ≤ k + 1 := by
        have := Nat.cast_nonneg (α := ℝ) k
        linarith
      constructor
      · have : 0 ≤ δ / (k + 1) := by positivity
        linarith
      · exact div_le_self hδ.le hk
    have hint : ∫ ω, Real.cos (δ / (k + 1) * (X0 ω - X1 ω)) ∂P = 1 := by
      rw [integral_cos_mul_sub h0 h1 hind hid, hG _ hs]
    have hI : Integrable (fun ω ↦ Real.cos (δ / (k + 1) * (X0 ω - X1 ω))) P :=
      Integrable.of_bound (by fun_prop : Measurable fun ω ↦
        Real.cos (δ / (k + 1) * (X0 ω - X1 ω))).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by simpa using Real.abs_cos_le_one _)
    have hzero : ∫ ω, (1 - Real.cos (δ / (k + 1) * (X0 ω - X1 ω))) ∂P = 0 := by
      rw [integral_sub (integrable_const 1) hI, hint]
      simp
    have hae := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sub_nonneg.mpr (Real.cos_le_one _))
      ((integrable_const 1).sub hI)).mp hzero
    filter_upwards [hae] with ω hω
    have h' : 1 - Real.cos (δ / (k + 1) * (X0 ω - X1 ω)) = 0 := hω
    linarith
  have heq : ∀ᵐ ω ∂P, X0 ω = X1 ω := by
    filter_upwards [ae_all_iff.mpr hcos] with ω hω
    by_contra hne
    have hd : X0 ω - X1 ω ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨k, hk⟩ := exists_nat_gt (δ * |X0 ω - X1 ω| / (2 * Real.pi))
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    have hsmall : |δ / (k + 1) * (X0 ω - X1 ω)| < 2 * Real.pi := by
      rw [abs_mul, abs_div, abs_of_pos hδ, abs_of_pos hk1, div_mul_eq_mul_div,
        div_lt_iff₀ hk1]
      rw [div_lt_iff₀ (by positivity)] at hk
      nlinarith [Real.pi_pos]
    have hna := neg_abs_le (δ / (k + 1) * (X0 ω - X1 ω))
    have h2 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith)
      (lt_of_le_of_lt (le_abs_self _) hsmall)).mp (hω k)
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact (div_ne_zero hδ.ne' hk1.ne') h3
    · exact hd h3
  exact hnd (exists_ae_eq_const_of_indep h0 hind hid heq)

/-- The symmetrized squared cosine deficit in terms of characteristic functions. -/
theorem integral_two_mul_one_sub_cos_sq_eq [IsProbabilityMeasure P] {X0 X1 : Ω → ℝ}
    (h0 : Measurable X0) (h1 : Measurable X1) (hind : IndepFun X0 X1 P)
    (hid : IdentDistrib X1 X0 P P) (s : ℝ) :
    ∫ ω, 2 * (1 - Real.cos (s * (X0 ω - X1 ω))) ^ 2 ∂P =
      4 * (1 - ‖charFun (P.map X0) s‖ ^ 2) - (1 - ‖charFun (P.map X0) (2 * s)‖ ^ 2) := by
  have hI : ∀ r : ℝ, Integrable (fun ω ↦ Real.cos (r * (X0 ω - X1 ω))) P := fun r ↦
    Integrable.of_bound (by fun_prop : Measurable fun ω ↦
      Real.cos (r * (X0 ω - X1 ω))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by simpa using Real.abs_cos_le_one _)
  have e : ∀ ω, 2 * (1 - Real.cos (s * (X0 ω - X1 ω))) ^ 2 =
      3 - 4 * Real.cos (s * (X0 ω - X1 ω)) + Real.cos (2 * s * (X0 ω - X1 ω)) := by
    intro ω
    rw [show 2 * s * (X0 ω - X1 ω) = 2 * (s * (X0 ω - X1 ω)) by ring, Real.cos_two_mul]
    ring
  simp_rw [e]
  have hA : Integrable (fun ω ↦ 3 - 4 * Real.cos (s * (X0 ω - X1 ω))) P :=
    (integrable_const 3).sub ((hI s).const_mul 4)
  rw [integral_add hA (hI (2 * s)), integral_sub (integrable_const 3) ((hI s).const_mul 4),
    integral_const_mul, integral_cos_mul_sub h0 h1 hind hid s,
    integral_cos_mul_sub h0 h1 hind hid (2 * s)]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- [kallenberg2021], Theorem 6.18, necessity, tail step: under a Gaussian limit the
symmetrized tails are negligible at the scales `2 / |aₙ|`. -/
theorem tendsto_nat_mul_tail_sym [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hZlaw : HasLaw Z (gaussianReal 0 1) Q)
    {a m : ℕ → ℝ}
    (hlim : TendstoInDistribution (fun (n : ℕ) ω ↦ a n * ∑ k ∈ Finset.range n, (X k ω - m n))
      atTop Z (fun _ ↦ P) Q) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | 2 ≤ |a n * (X 0 ω - X 1 ω)|}) atTop
      (𝓝 0) := by
  have hind01 : IndepFun (X 0) (X 1) P := hind.indepFun (by decide)
  have h0 := hX 0
  have h1 := hX 1
  let F : ℕ → ℝ → ℝ := fun n t ↦
    (n : ℝ) * ∫ ω, 2 * (1 - Real.cos (a n * t * (X 0 ω - X 1 ω))) ^ 2 ∂P
  have hFeq : ∀ n t, F n t = (n : ℝ) * (4 * (1 - ‖charFun (P.map (X 0)) (a n * t)‖ ^ 2) -
      (1 - ‖charFun (P.map (X 0)) (a n * (2 * t))‖ ^ 2)) := by
    intro n t
    simp only [F]
    rw [integral_two_mul_one_sub_cos_sq_eq h0 h1 hind01 (hid 1),
      show 2 * (a n * t) = a n * (2 * t) by ring]
  have hHle := eventually_H_le hX hind hid hZlaw hlim
  have hc : Continuous (charFun (P.map (X 0))) := continuous_charFun
  have hDCT : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..1, F n t) atTop
      (𝓝 (∫ _ in (0 : ℝ)..1, (0 : ℝ))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ 4 * -Real.log ((Real.exp (-1 / 2) / 2) ^ 2))
    · refine Eventually.of_forall fun n ↦ ?_
      have hcont : Continuous (F n) := by
        rw [show F n = fun t ↦ (n : ℝ) * (4 * (1 - ‖charFun (P.map (X 0)) (a n * t)‖ ^ 2) -
          (1 - ‖charFun (P.map (X 0)) (a n * (2 * t))‖ ^ 2)) from funext (hFeq n)]
        fun_prop
      exact hcont.aestronglyMeasurable
    · filter_upwards [hHle] with n hn
      refine Eventually.of_forall fun t ht ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
      have hF0 : 0 ≤ F n t :=
        mul_nonneg (Nat.cast_nonneg n) (integral_nonneg fun ω ↦ by positivity)
      have hq2 : ‖charFun (P.map (X 0)) (a n * (2 * t))‖ ^ 2 ≤ 1 := by
        have := norm_charFun_le_one (μ := P.map (X 0)) (a n * (2 * t))
        nlinarith [norm_nonneg (charFun (P.map (X 0)) (a n * (2 * t)))]
      rw [Real.norm_eq_abs, abs_of_nonneg hF0, hFeq]
      have h5 := hn t ht'
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun t _ ↦ ?_
      have h1' := tendsto_H hX hind hid hZlaw hlim t
      have h2' := tendsto_H hX hind hid hZlaw hlim (2 * t)
      have h3 := (h1'.const_mul 4).sub h2'
      rw [show 4 * t ^ 2 - (2 * t) ^ 2 = 0 by ring] at h3
      refine h3.congr fun n ↦ ?_
      rw [hFeq]
      ring
  rw [intervalIntegral.integral_zero] at hDCT
  have hFub : ∀ n : ℕ, ∫ t in (0 : ℝ)..1, F n t = (n : ℝ) *
      ∫ ω, (3 - 4 * Real.sinc (a n * (X 0 ω - X 1 ω)) +
        Real.sinc (2 * (a n * (X 0 ω - X 1 ω)))) ∂P := by
    intro n
    simp only [F]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_integral_swap]
    · congr 1
      congr 1
      funext ω
      rw [← integral_two_mul_one_sub_cos_sq]
      congr 1
      funext t
      rw [show a n * t * (X 0 ω - X 1 ω) = t * (a n * (X 0 ω - X 1 ω)) by ring]
    · rw [Set.uIoc_of_le zero_le_one]
      refine Integrable.of_bound ?_ 8 (ae_of_all _ fun p ↦ ?_)
      · exact (by fun_prop : Measurable fun p : ℝ × Ω ↦
          2 * (1 - Real.cos (a n * p.1 * (X 0 p.2 - X 1 p.2))) ^ 2).aestronglyMeasurable
      · show ‖2 * (1 - Real.cos (a n * p.1 * (X 0 p.2 - X 1 p.2))) ^ 2‖ ≤ 8
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        nlinarith [Real.neg_one_le_cos (a n * p.1 * (X 0 p.2 - X 1 p.2)),
          Real.cos_le_one (a n * p.1 * (X 0 p.2 - X 1 p.2))]
  have htail : ∀ n : ℕ, (n : ℝ) * P.real {ω | 2 ≤ |a n * (X 0 ω - X 1 ω)|} ≤
      4 / 3 * ∫ t in (0 : ℝ)..1, F n t := by
    intro n
    rw [hFub]
    have hmeas : MeasurableSet {ω | 2 ≤ |a n * (X 0 ω - X 1 ω)|} :=
      measurableSet_le measurable_const (by fun_prop)
    have hAint : Integrable (fun ω ↦ 3 - 4 * Real.sinc (a n * (X 0 ω - X 1 ω)) +
        Real.sinc (2 * (a n * (X 0 ω - X 1 ω)))) P := by
      refine Integrable.of_bound (by fun_prop : Measurable fun ω ↦
        3 - 4 * Real.sinc (a n * (X 0 ω - X 1 ω)) +
          Real.sinc (2 * (a n * (X 0 ω - X 1 ω)))).aestronglyMeasurable 8
          (ae_of_all _ fun ω ↦ ?_)
      have k1 := Real.abs_sinc_le_one (a n * (X 0 ω - X 1 ω))
      have k2 := Real.abs_sinc_le_one (2 * (a n * (X 0 ω - X 1 ω)))
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [abs_le.mp k1, abs_le.mp k2]
    have hmono : 3 / 4 * P.real {ω | 2 ≤ |a n * (X 0 ω - X 1 ω)|} ≤
        ∫ ω, (3 - 4 * Real.sinc (a n * (X 0 ω - X 1 ω)) +
          Real.sinc (2 * (a n * (X 0 ω - X 1 ω)))) ∂P := by
      rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ hmeas]
      refine integral_mono ((integrable_const _).indicator hmeas) hAint fun ω ↦ ?_
      by_cases hω : 2 ≤ |a n * (X 0 ω - X 1 ω)|
      · rw [Set.indicator_of_mem (show ω ∈ {ω | 2 ≤ |a n * (X 0 ω - X 1 ω)|} from hω)]
        exact three_quarters_le_of_two_le_abs hω
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | 2 ≤ |a n * (X 0 ω - X 1 ω)|} from hω)]
        exact sinc_combo_nonneg _
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine squeeze_zero (fun n ↦ mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg) htail ?_
  have h := hDCT.const_mul (4 / 3)
  rwa [mul_zero] at h

/-- `1 - cos x ≤ 2 min 1 (x² / 4)`. -/
theorem one_sub_cos_le_two_mul_min (x : ℝ) : 1 - Real.cos x ≤ 2 * min 1 (x ^ 2 / 4) := by
  have h1 : (1 - Real.cos x) / 2 ≤ min 1 (x ^ 2 / 4) := by
    refine le_min ?_ ?_
    · linarith [Real.neg_one_le_cos x]
    · linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  linarith

/-- Lower bound on the truncated symmetrized second moments at the scales `2 / |aₙ|`. -/
theorem eventually_quarter_le [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hZlaw : HasLaw Z (gaussianReal 0 1) Q)
    {a m : ℕ → ℝ}
    (hlim : TendstoInDistribution (fun (n : ℕ) ω ↦ a n * ∑ k ∈ Finset.range n, (X k ω - m n))
      atTop Z (fun _ ↦ P) Q) :
    ∀ᶠ n : ℕ in atTop, a n ≠ 0 ∧ 1 / 4 ≤ (n : ℝ) *
      ∫ ω, min 1 (((X 0 ω - X 1 ω) / (2 / |a n|)) ^ 2) ∂P := by
  have hind01 : IndepFun (X 0) (X 1) P := hind.indepFun (by decide)
  have h0 := hX 0
  have h1 := hX 1
  have hH := tendsto_H hX hind hid hZlaw hlim 1
  rw [one_pow] at hH
  filter_upwards [hH.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))] with n hn
  rw [mul_one] at hn
  have han : a n ≠ 0 := by
    intro h
    rw [h, charFun_zero] at hn
    simp at hn
    linarith
  refine ⟨han, ?_⟩
  have hcos := integral_cos_mul_sub h0 h1 hind01 (hid 1) (a n)
  have hI : Integrable (fun ω ↦ Real.cos (a n * (X 0 ω - X 1 ω))) P :=
    Integrable.of_bound (by fun_prop : Measurable fun ω ↦
      Real.cos (a n * (X 0 ω - X 1 ω))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by simpa using Real.abs_cos_le_one _)
  have hW : Integrable (fun ω ↦ min 1 (((X 0 ω - X 1 ω) / (2 / |a n|)) ^ 2)) P := by
    refine Integrable.of_bound (by fun_prop : Measurable fun ω ↦
      min 1 (((X 0 ω - X 1 ω) / (2 / |a n|)) ^ 2)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]
    exact min_le_left _ _
  have hle : 1 - ‖charFun (P.map (X 0)) (a n)‖ ^ 2 ≤
      2 * ∫ ω, min 1 (((X 0 ω - X 1 ω) / (2 / |a n|)) ^ 2) ∂P := by
    have e1 : 1 - ‖charFun (P.map (X 0)) (a n)‖ ^ 2 =
        ∫ ω, (1 - Real.cos (a n * (X 0 ω - X 1 ω))) ∂P := by
      rw [integral_sub (integrable_const 1) hI, hcos]
      simp
    rw [e1, ← integral_const_mul]
    refine integral_mono ((integrable_const 1).sub hI) (hW.const_mul 2) fun ω ↦ ?_
    have e2 : ((X 0 ω - X 1 ω) / (2 / |a n|)) ^ 2 = (a n * (X 0 ω - X 1 ω)) ^ 2 / 4 := by
      rw [div_div_eq_mul_div, div_pow, mul_pow, mul_pow, sq_abs]
      ring
    show 1 - Real.cos (a n * (X 0 ω - X 1 ω)) ≤
      2 * min 1 (((X 0 ω - X 1 ω) / (2 / |a n|)) ^ 2)
    rw [e2]
    exact one_sub_cos_le_two_mul_min _
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Interpolation between the scales of a sequence tending to infinity. -/
theorem tendsto_div_of_seq {T T' W : ℝ → ℝ} {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hTT' : ∀ x y, y ≤ x → T x ≤ T' y) (hW : ∀ x y, 0 < x → x ≤ y → W y ≤ W x)
    (hT0 : ∀ x, 0 ≤ T x)
    (h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * T' (c n)) atTop (𝓝 0))
    (h2 : ∀ᶠ n : ℕ in atTop, 1 / 4 ≤ (n : ℝ) * W (c n)) :
    Tendsto (fun x ↦ T x / W x) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev := (h1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 8))).and
    (h2.and (eventually_ge_atTop 1))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  filter_upwards [eventually_ge_atTop (c N), eventually_gt_atTop (0 : ℝ)] with x hxN hx0
  obtain ⟨n, hnN, hcn, hcn1⟩ : ∃ n, N ≤ n ∧ c n ≤ x ∧ x < c (n + 1) := by
    by_contra hcon
    have hstep : ∀ n, N ≤ n → c n ≤ x → c (n + 1) ≤ x :=
      fun n hn h ↦ not_lt.mp fun h' ↦ hcon ⟨n, hn, h, h'⟩
    have hall : ∀ n, N ≤ n → c n ≤ x := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hxN
      | succ k hk ih => exact hstep k hk ih
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hc.eventually_gt_atTop x)
    have k1 := hall (max M N) (le_max_right _ _)
    have k2 := hM (max M N) (le_max_left _ _)
    linarith
  obtain ⟨h1n, _, h3n⟩ := hN n hnN
  obtain ⟨_, h2n', _⟩ := hN (n + 1) (by omega)
  have hTx : T x ≤ T' (c n) := hTT' x (c n) hcn
  have hWx : W (c (n + 1)) ≤ W x := hW x (c (n + 1)) hx0 hcn1.le
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h3n
  have k2 : 1 / 4 ≤ ((n : ℝ) + 1) * W (c (n + 1)) := by
    have := h2n'
    push_cast at this
    exact this
  have hW1 : 0 < W (c (n + 1)) := by
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith
  have hWxpos : 0 < W x := hW1.trans_le hWx
  have k3 : ε / 4 ≤ ε * (((n : ℝ) + 1) * W (c (n + 1))) := by nlinarith
  have k4 : ε * (((n : ℝ) + 1) * W (c (n + 1))) ≤ ε * (2 * n * W (c (n + 1))) := by
    have : 0 ≤ ε * W (c (n + 1)) := mul_nonneg hε.le hW1.le
    nlinarith
  have k5 : T' (c n) < ε * W (c (n + 1)) := by
    by_contra hcon
    rw [not_lt] at hcon
    have : (n : ℝ) * (ε * W (c (n + 1))) ≤ n * T' (c n) :=
      mul_le_mul_of_nonneg_left hcon (by positivity)
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hT0 x) hWxpos.le),
    div_lt_iff₀ hWxpos]
  nlinarith [mul_le_mul_of_nonneg_left hWx hε.le]

/-- Pointwise inequality for truncated squares under symmetrization. -/
theorem min_one_le_add_min_one {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : C ≤ (A + B) / 2) :
    min 1 C ≤ min 1 A + min 1 B := by
  rcases le_total 1 A with h | h
  · rw [min_eq_left h]
    have := le_min zero_le_one hB
    linarith [min_le_left 1 C]
  · rcases le_total 1 B with h' | h'
    · rw [min_eq_left h']
      have := le_min zero_le_one hA
      linarith [min_le_left 1 C]
    · rw [min_eq_right h, min_eq_right h']
      linarith [min_le_right 1 C]

/-- Desymmetrization: a negligible symmetrized tail ratio gives a negligible tail ratio. -/
theorem tendsto_tail_div_of_sym [IsProbabilityMeasure P] {X0 X1 : Ω → ℝ}
    (h0 : Measurable X0) (h1 : Measurable X1) (hind : IndepFun X0 X1 P)
    (hid : IdentDistrib X1 X0 P P)
    (hsym : Tendsto (fun x ↦ P.real {ω | x < |X0 ω - X1 ω|} /
      ∫ ω, min 1 (((X0 ω - X1 ω) / x) ^ 2) ∂P) atTop (𝓝 0)) :
    Tendsto (fun x ↦ P.real {ω | x < |X0 ω|} / ∫ ω, min 1 ((X0 ω / x) ^ 2) ∂P) atTop (𝓝 0) := by
  -- integrability of truncated squares
  have hWint : ∀ (Y : Ω → ℝ), Measurable Y → ∀ x : ℝ,
      Integrable (fun ω ↦ min 1 ((Y ω / x) ^ 2)) P := by
    intro Y hY x
    refine Integrable.of_bound (by fun_prop : Measurable fun ω ↦
      min 1 ((Y ω / x) ^ 2)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]
    exact min_le_left _ _
  -- the tail is dominated by the truncated square
  have hTW : ∀ (Y : Ω → ℝ), Measurable Y → ∀ x : ℝ, 0 < x →
      P.real {ω | x < |Y ω|} ≤ ∫ ω, min 1 ((Y ω / x) ^ 2) ∂P := by
    intro Y hY x hx
    have hmeas : MeasurableSet {ω | x < |Y ω|} := measurableSet_lt_abs hY x
    rw [show P.real {ω | x < |Y ω|} = P.real {ω | x < |Y ω|} • (1 : ℝ) by
      rw [smul_eq_mul, mul_one], ← integral_indicator_const _ hmeas]
    refine integral_mono ((integrable_const _).indicator hmeas) (hWint Y hY x) fun ω ↦ ?_
    by_cases hω : x < |Y ω|
    · rw [Set.indicator_of_mem (show ω ∈ {ω | x < |Y ω|} from hω)]
      refine le_min le_rfl ?_
      rw [div_pow, le_div_iff₀ (by positivity), one_mul, ← sq_abs (Y ω)]
      exact pow_le_pow_left₀ hx.le hω.le 2
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | x < |Y ω|} from hω)]
      exact le_min zero_le_one (sq_nonneg _)
  -- a quantile of `|X1|`
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (1 : ℝ) / 2 < P.real {ω | |X1 ω| ≤ a} := by
    have hmono : Monotone (fun n : ℕ ↦ {ω | |X1 ω| ≤ n}) := fun i j hij ω hω ↦
      (show |X1 ω| ≤ i from hω).trans (by exact_mod_cast hij)
    have hU : (⋃ n : ℕ, {ω | |X1 ω| ≤ n}) = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact exists_nat_ge _
    have ht := tendsto_measure_iUnion_atTop (μ := P) hmono
    rw [hU, measure_univ] at ht
    obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1))).exists
    refine ⟨n, ?_⟩
    have hn' : (1 / 2 : ℝ≥0∞) < P {ω | |X1 ω| ≤ n} := hn
    rw [measureReal_def]
    have h2 := (ENNReal.toReal_lt_toReal (by simp) (measure_ne_top _ _)).mpr hn'
    simpa using h2
  -- the two comparison inequalities
  have hTcomp : ∀ y : ℝ, P.real {ω | y + a < |X0 ω|} ≤ 2 * P.real {ω | y < |X0 ω - X1 ω|} := by
    intro y
    have hsub : {ω | y + a < |X0 ω|} ∩ {ω | |X1 ω| ≤ a} ⊆ {ω | y < |X0 ω - X1 ω|} := by
      intro ω ⟨hω1, hω2⟩
      have k1 : y + a < |X0 ω| := hω1
      have k2 : |X1 ω| ≤ a := hω2
      show y < |X0 ω - X1 ω|
      linarith [abs_sub_abs_le_abs_sub (X0 ω) (X1 ω)]
    have hprod : P.real ({ω | y + a < |X0 ω|} ∩ {ω | |X1 ω| ≤ a}) =
        P.real {ω | y + a < |X0 ω|} * P.real {ω | |X1 ω| ≤ a} := by
      rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
      congr 1
      exact hind.measure_inter_preimage_eq_mul _ _
        (measurableSet_lt measurable_const continuous_abs.measurable)
        (measurableSet_le continuous_abs.measurable measurable_const)
    have h2 := measureReal_mono (μ := P) hsub
    rw [hprod] at h2
    have h3 : P.real {ω | y + a < |X0 ω|} * (1 / 2) ≤
        P.real {ω | y + a < |X0 ω|} * P.real {ω | |X1 ω| ≤ a} :=
      mul_le_mul_of_nonneg_left ha.le measureReal_nonneg
    linarith
  have hWcomp : ∀ x : ℝ, 0 < x → ∫ ω, min 1 (((X0 ω - X1 ω) / x) ^ 2) ∂P ≤
      2 * ∫ ω, min 1 ((X0 ω / (x / 2)) ^ 2) ∂P := by
    intro x hx
    have hsame : ∫ ω, min 1 ((X1 ω / (x / 2)) ^ 2) ∂P = ∫ ω, min 1 ((X0 ω / (x / 2)) ^ 2) ∂P :=
      (hid.comp (u := fun v ↦ min 1 ((v / (x / 2)) ^ 2)) (by fun_prop)).integral_eq
    calc ∫ ω, min 1 (((X0 ω - X1 ω) / x) ^ 2) ∂P
        ≤ ∫ ω, (min 1 ((X0 ω / (x / 2)) ^ 2) + min 1 ((X1 ω / (x / 2)) ^ 2)) ∂P := by
          refine integral_mono (hWint _ (h0.sub h1) x)
            ((hWint X0 h0 _).add (hWint X1 h1 _)) fun ω ↦ ?_
          apply min_one_le_add_min_one (sq_nonneg _) (sq_nonneg _)
          rw [show X0 ω / (x / 2) = 2 * (X0 ω / x) by rw [div_div_eq_mul_div]; ring,
            show X1 ω / (x / 2) = 2 * (X1 ω / x) by rw [div_div_eq_mul_div]; ring, sub_div]
          nlinarith [sq_nonneg (X0 ω / x + X1 ω / x)]
      _ = 2 * ∫ ω, min 1 ((X0 ω / (x / 2)) ^ 2) ∂P := by
          rw [integral_add (hWint X0 h0 _) (hWint X1 h1 _), hsame]
          ring
  have hmonoW : ∀ x y : ℝ, 0 < x → x ≤ y →
      x ^ 2 * ∫ ω, min 1 (((X0 ω - X1 ω) / x) ^ 2) ∂P ≤
        y ^ 2 * ∫ ω, min 1 (((X0 ω - X1 ω) / y) ^ 2) ∂P := by
    intro x y hx hxy
    have hy : 0 < y := hx.trans_le hxy
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono ((hWint _ (h0.sub h1) x).const_mul _)
      ((hWint _ (h0.sub h1) y).const_mul _) fun ω ↦ ?_
    show x ^ 2 * min 1 (((X0 ω - X1 ω) / x) ^ 2) ≤ y ^ 2 * min 1 (((X0 ω - X1 ω) / y) ^ 2)
    rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity),
      div_pow, div_pow, mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity),
      mul_one, mul_one]
    exact min_le_min (pow_le_pow_left₀ hx.le hxy 2) le_rfl
  -- conclude
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsym' : ∀ᶠ y in atTop, P.real {ω | y < |X0 ω - X1 ω|} ≤
      ε / 128 * ∫ ω, min 1 (((X0 ω - X1 ω) / y) ^ 2) ∂P := by
    filter_upwards [hsym.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 128)),
      eventually_gt_atTop 0] with y hy hy0
    have hW0 : 0 ≤ ∫ ω, min 1 (((X0 ω - X1 ω) / y) ^ 2) ∂P :=
      integral_nonneg fun ω ↦ le_min zero_le_one (sq_nonneg _)
    rcases hW0.lt_or_eq with hpos | hzero
    · rw [div_lt_iff₀ hpos] at hy
      linarith
    · have := hTW (fun ω ↦ X0 ω - X1 ω) (h0.sub h1) y hy0
      rw [← hzero] at this ⊢
      linarith
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp hsym'
  filter_upwards [eventually_ge_atTop (Y0 + a), eventually_ge_atTop (2 * (a : ℝ) + 1)]
    with z hz1 hz2
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  set y := z - a with hy
  have hy0 : 0 < y := by linarith
  have hyz : z / 2 ≤ y := by linarith
  have hzpos : 0 < z := by linarith
  have k1 : P.real {ω | z < |X0 ω|} ≤ 2 * P.real {ω | y < |X0 ω - X1 ω|} := by
    have := hTcomp y
    rwa [show y + a = z by rw [hy]; ring] at this
  have k2 := hY0 y (by linarith)
  have k3 : ∫ ω, min 1 (((X0 ω - X1 ω) / (2 * z)) ^ 2) ∂P ≤
      2 * ∫ ω, min 1 ((X0 ω / z) ^ 2) ∂P := by
    have := hWcomp (2 * z) (by positivity)
    rwa [show 2 * z / 2 = z by ring] at this
  have k4 := hmonoW y (2 * z) hy0 (by linarith)
  have hWy0 : 0 ≤ ∫ ω, min 1 (((X0 ω - X1 ω) / y) ^ 2) ∂P :=
    integral_nonneg fun ω ↦ le_min zero_le_one (sq_nonneg _)
  have hW2z0 : 0 ≤ ∫ ω, min 1 (((X0 ω - X1 ω) / (2 * z)) ^ 2) ∂P :=
    integral_nonneg fun ω ↦ le_min zero_le_one (sq_nonneg _)
  have hWz0 : 0 ≤ ∫ ω, min 1 ((X0 ω / z) ^ 2) ∂P :=
    integral_nonneg fun ω ↦ le_min zero_le_one (sq_nonneg _)
  -- `W₀(z) ≥ Wₛ(y) / 32`
  have k5 : ∫ ω, min 1 (((X0 ω - X1 ω) / y) ^ 2) ∂P ≤
      32 * ∫ ω, min 1 ((X0 ω / z) ^ 2) ∂P := by
    have hz2 : z ^ 2 ≤ 4 * y ^ 2 := by nlinarith
    have : y ^ 2 * ∫ ω, min 1 (((X0 ω - X1 ω) / y) ^ 2) ∂P ≤
        y ^ 2 * (32 * ∫ ω, min 1 ((X0 ω / z) ^ 2) ∂P) := by
      nlinarith [mul_le_mul_of_nonneg_right hz2 hW2z0]
    exact le_of_mul_le_mul_left this (by positivity)
  have hT0 : 0 ≤ P.real {ω | z < |X0 ω|} := measureReal_nonneg
  have hfinal : P.real {ω | z < |X0 ω|} ≤ ε / 2 * ∫ ω, min 1 ((X0 ω / z) ^ 2) ∂P := by
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hT0 hWz0)]
  rcases hWz0.lt_or_eq with hpos | hzero
  · rw [div_lt_iff₀ hpos]
    nlinarith
  · rw [← hzero, div_zero]
    exact hε

/-- The final step of the necessity: a negligible tail ratio gives slow variation. -/
theorem isMonotoneSlowlyVarying_of_tendsto_tail_div [IsProbabilityMeasure P] {X0 : Ω → ℝ}
    (h0 : Measurable X0) (hnd : ¬ ∃ c : ℝ, X0 =ᵐ[P] fun _ ↦ c)
    (h : Tendsto (fun x ↦ P.real {ω | x < |X0 ω|} / ∫ ω, min 1 ((X0 ω / x) ^ 2) ∂P) atTop
      (𝓝 0)) :
    IsMonotoneSlowlyVarying (fun r ↦ (sqMomentLE P X0 r).toReal) := by
  have hnz : ¬ X0 =ᵐ[P] 0 := fun h' ↦ hnd ⟨0, h'⟩
  have hpos := eventually_pos_sqMomentLE h0 hnz
  have hWint : ∀ x : ℝ, Integrable (fun ω ↦ min 1 ((X0 ω / x) ^ 2)) P := by
    intro x
    refine Integrable.of_bound (by fun_prop : Measurable fun ω ↦
      min 1 ((X0 ω / x) ^ 2)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]
    exact min_le_left _ _
  -- `x² W(x) ≤ L(x) + x² T(x)`
  have hWL : ∀ x : ℝ, 0 < x → x ^ 2 * ∫ ω, min 1 ((X0 ω / x) ^ 2) ∂P ≤
      (sqMomentLE P X0 x).toReal + x ^ 2 * P.real {ω | x < |X0 ω|} := by
    intro x hx
    have hS := measurableSet_abs_le h0 x
    have hS' := measurableSet_lt_abs h0 x
    have hint1 : Integrable (fun ω ↦ {ω | |X0 ω| ≤ x}.indicator (fun ω ↦ X0 ω ^ 2) ω) P := by
      refine Integrable.of_bound (((h0.pow_const 2).indicator hS).aestronglyMeasurable)
        (x ^ 2) (ae_of_all _ fun ω ↦ ?_)
      by_cases hω : |X0 ω| ≤ x
      · rw [Set.indicator_of_mem (show ω ∈ {ω | |X0 ω| ≤ x} from hω), Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_abs (X0 ω), abs_nonneg (X0 ω)]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | |X0 ω| ≤ x} from hω), norm_zero]
        positivity
    have hint2 : Integrable (fun ω ↦ {ω | x < |X0 ω|}.indicator (fun _ ↦ x ^ 2) ω) P :=
      (integrable_const _).indicator hS'
    rw [← integral_const_mul, toReal_sqMomentLE_eq_integral P h0 x, ← integral_indicator hS,
      show x ^ 2 * P.real {ω | x < |X0 ω|} = P.real {ω | x < |X0 ω|} • x ^ 2 by
        rw [smul_eq_mul, mul_comm],
      ← integral_indicator_const _ hS', ← integral_add hint1 hint2]
    refine integral_mono ((hWint x).const_mul _) (hint1.add hint2) fun ω ↦ ?_
    show x ^ 2 * min 1 ((X0 ω / x) ^ 2) ≤
      {ω | |X0 ω| ≤ x}.indicator (fun ω ↦ X0 ω ^ 2) ω +
        {ω | x < |X0 ω|}.indicator (fun _ ↦ x ^ 2) ω
    have hx2 : x ^ 2 * (X0 ω / x) ^ 2 = X0 ω ^ 2 := by
      rw [div_pow, mul_div_cancel₀ _ (by positivity)]
    by_cases hω : |X0 ω| ≤ x
    · rw [Set.indicator_of_mem (show ω ∈ {ω | |X0 ω| ≤ x} from hω),
        Set.indicator_of_notMem (show ω ∉ {ω | x < |X0 ω|} from not_lt.mpr hω), add_zero]
      calc x ^ 2 * min 1 ((X0 ω / x) ^ 2) ≤ x ^ 2 * (X0 ω / x) ^ 2 :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = X0 ω ^ 2 := hx2
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | |X0 ω| ≤ x} from hω),
        Set.indicator_of_mem (show ω ∈ {ω | x < |X0 ω|} from not_le.mp hω), zero_add]
      calc x ^ 2 * min 1 ((X0 ω / x) ^ 2) ≤ x ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ = x ^ 2 := mul_one _
  -- `T(x) ≤ W(x)`
  have hTW : ∀ x : ℝ, 0 < x → P.real {ω | x < |X0 ω|} ≤ ∫ ω, min 1 ((X0 ω / x) ^ 2) ∂P := by
    intro x hx
    have hmeas : MeasurableSet {ω | x < |X0 ω|} := measurableSet_lt_abs h0 x
    rw [show P.real {ω | x < |X0 ω|} = P.real {ω | x < |X0 ω|} • (1 : ℝ) by
      rw [smul_eq_mul, mul_one], ← integral_indicator_const _ hmeas]
    refine integral_mono ((integrable_const _).indicator hmeas) (hWint x) fun ω ↦ ?_
    by_cases hω : x < |X0 ω|
    · rw [Set.indicator_of_mem (show ω ∈ {ω | x < |X0 ω|} from hω)]
      refine le_min le_rfl ?_
      rw [div_pow, le_div_iff₀ (by positivity), one_mul, ← sq_abs (X0 ω)]
      exact pow_le_pow_left₀ hx.le hω.le 2
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | x < |X0 ω|} from hω)]
      exact le_min zero_le_one (sq_nonneg _)
  apply isMonotoneSlowlyVarying_of_tendsto_two
  · intro r s hrs
    exact ENNReal.toReal_mono (sqMomentLE_lt_top P _ s).ne (sqMomentLE_mono P _ hrs)
  · exact fun r ↦ ENNReal.toReal_nonneg
  · exact hpos
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ ≤ ε / 16 :=
    ⟨min (1 / 2) (ε / 16), lt_min (by norm_num) (by positivity), min_le_left _ _,
      min_le_right _ _⟩
  filter_upwards [h.eventually (gt_mem_nhds hδ0), hpos, eventually_gt_atTop 0]
    with x hx hLx hx0
  have hW0 : 0 ≤ ∫ ω, min 1 ((X0 ω / x) ^ 2) ∂P :=
    integral_nonneg fun ω ↦ le_min zero_le_one (sq_nonneg _)
  have hTδ : P.real {ω | x < |X0 ω|} ≤ δ * ∫ ω, min 1 ((X0 ω / x) ^ 2) ∂P := by
    rcases hW0.lt_or_eq with hpos' | hzero
    · rw [div_lt_iff₀ hpos'] at hx
      linarith
    · have := hTW x hx0
      rw [← hzero] at this ⊢
      linarith
  have hL1 := hWL x hx0
  have hL2 := toReal_sqMomentLE_two_mul_le P h0 hx0.le
  have hT0 : 0 ≤ P.real {ω | x < |X0 ω|} := measureReal_nonneg
  -- `4 x² T(x) ≤ 8 δ L(x)`
  have hx2 : 0 < x ^ 2 := by positivity
  have key : 4 * x ^ 2 * P.real {ω | x < |X0 ω|} ≤ 8 * δ * (sqMomentLE P X0 x).toReal := by
    have k1 : x ^ 2 * P.real {ω | x < |X0 ω|} ≤ δ * (x ^ 2 * ∫ ω, min 1 ((X0 ω / x) ^ 2) ∂P) := by
      nlinarith [mul_le_mul_of_nonneg_left hTδ hx2.le]
    have k2 : x ^ 2 * ∫ ω, min 1 ((X0 ω / x) ^ 2) ∂P ≤ 2 * (sqMomentLE P X0 x).toReal := by
      nlinarith
    nlinarith
  have hmono : (sqMomentLE P X0 x).toReal ≤ (sqMomentLE P X0 (2 * x)).toReal :=
    ENNReal.toReal_mono (sqMomentLE_lt_top P _ _).ne (sqMomentLE_mono P _ (by linarith))
  have hr1 : 1 ≤ (sqMomentLE P X0 (2 * x)).toReal / (sqMomentLE P X0 x).toReal := by
    rw [le_div_iff₀ hLx, one_mul]
    exact hmono
  have hr2 : (sqMomentLE P X0 (2 * x)).toReal / (sqMomentLE P X0 x).toReal < 1 + ε := by
    rw [div_lt_iff₀ hLx]
    nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- [kallenberg2021], Theorem 6.18, (i) ⇒ (ii): a Gaussian limit of affinely normalized sums
forces slow variation of the truncated second moment. -/
theorem isMonotoneSlowlyVarying_of_tendstoInDistribution [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hnd : ¬ ∃ c : ℝ, X 0 =ᵐ[P] fun _ ↦ c)
    (hZlaw : HasLaw Z (gaussianReal 0 1) Q) {a m : ℕ → ℝ}
    (hlim : TendstoInDistribution (fun (n : ℕ) ω ↦ a n * ∑ k ∈ Finset.range n, (X k ω - m n))
      atTop Z (fun _ ↦ P) Q) :
    IsMonotoneSlowlyVarying (fun r ↦ (sqMomentLE P (X 0) r).toReal) := by
  have hind01 : IndepFun (X 0) (X 1) P := hind.indepFun (by decide)
  have h0 := hX 0
  have h1 := hX 1
  have ha0 := tendsto_zero_of_H_le h0 h1 hind01 (hid 1) hnd (eventually_H_le hX hind hid hZlaw hlim)
  have hq := eventually_quarter_le hX hind hid hZlaw hlim
  have htail := tendsto_nat_mul_tail_sym hX hind hid hZlaw hlim
  -- the scales
  have habs : Tendsto (fun n ↦ |a n|) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := ha0.abs
      rwa [abs_zero] at this
    · filter_upwards [hq] with n hn
      exact abs_pos.mpr hn.1
  have hc : Tendsto (fun n ↦ 2 / |a n|) atTop atTop := by
    have := (tendsto_inv_nhdsGT_zero.comp habs).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    refine this.congr fun n ↦ ?_
    simp [div_eq_mul_inv]
  have hT' : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | 2 / |a n| ≤ |X 0 ω - X 1 ω|}) atTop
      (𝓝 0) := by
    refine htail.congr' ?_
    filter_upwards [hq] with n hn
    have hpos : 0 < |a n| := abs_pos.mpr hn.1
    congr 2
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [div_le_iff₀ hpos, abs_mul, mul_comm]
  have hsym := tendsto_div_of_seq hc
    (T := fun x ↦ P.real {ω | x < |X 0 ω - X 1 ω|})
    (T' := fun x ↦ P.real {ω | x ≤ |X 0 ω - X 1 ω|})
    (W := fun x ↦ ∫ ω, min 1 (((X 0 ω - X 1 ω) / x) ^ 2) ∂P)
    (fun x y hyx ↦ measureReal_mono fun ω (hω : x < |X 0 ω - X 1 ω|) ↦
      (show y ≤ |X 0 ω - X 1 ω| from hyx.trans hω.le)) ?_ (fun x ↦ measureReal_nonneg) hT'
    (hq.mono fun n hn ↦ hn.2)
  · exact isMonotoneSlowlyVarying_of_tendsto_tail_div h0 hnd
      (tendsto_tail_div_of_sym h0 h1 hind01 (hid 1) hsym)
  · intro x y hx hxy
    refine integral_mono ?_ ?_ fun ω ↦ ?_
    · refine Integrable.of_bound (by fun_prop : Measurable fun ω ↦
        min 1 (((X 0 ω - X 1 ω) / y) ^ 2)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]
      exact min_le_left _ _
    · refine Integrable.of_bound (by fun_prop : Measurable fun ω ↦
        min 1 (((X 0 ω - X 1 ω) / x) ^ 2)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]
      exact min_le_left _ _
    · refine min_le_min le_rfl ?_
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (pow_le_pow_left₀ hx.le hxy 2)

end Necessity

end Kallenberg.Internal.LimitTheorems
